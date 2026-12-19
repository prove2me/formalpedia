-- Prove2me | solution 1 for CVQKD.Discrete.matching_extraction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:16:14.308045+00:00
-- url     : https://prove2.me/submissions/a9600856-a108-4d6a-8c91-14a713efe445

import Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_ff.hex_c5.Thm_CVQKD_Discrete_correct_contraction
import Theorems.hex_a8.hex_11.Thm_CVQKD_Discrete_mismatch_once
import Theorems.hex_ba.hex_6b.Thm_CVQKD_Discrete_raw_mismatch
import Theorems.hex_6d.hex_21.Thm_CVQKD_Discrete_smoothed_extraction
import Theorems.hex_19.hex_86.Thm_CVQKD_Parallel_Extraction_approximation_cost
import Theorems.hex_eb.hex_41.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_indicator_eq

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : FiniteClassicalKernel X ((Z × Z) × J))

theorem solution {f g : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂μ) ≤ 1)
    (S : Set X) (hS : ∀ z j x, x ∉ S → R.weight ((z,z),j) x = 0)
    (hi : Integrable (S.indicator f) μ) (hg : Integrable g μ) (hq : ∀ᵐ x ∂μ, Positive (g x))
    {d δ a : ℝ} (hd : (∫ x, ‖S.indicator f x - g x‖ ∂μ) ≤ d)
    (hδ : 0 ≤ δ) (he : ∀ x, ∑ i, errorWeight i * R.weight i x ≤ δ)
    (p : F → ℝ) (hw : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks J E)) (ha : 0 ≤ a) :
    jointError p h (rawPair R μ f) abort ≤
      δ + d + smoothingCost (correctRaw R μ g) a +
        (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by
  have heq : correctRaw R μ f = correctRaw R μ (S.indicator f) := by
    unfold correctRaw
    rw [(correctR R).mapDensity_indicator_eq S (fun i => hS i.1 i.2) f]
  have hi' : ∀ᵐ x ∂μ, Positive (S.indicator f x) := by
    filter_upwards [hp] with x hx
    by_cases h : x ∈ S
    · simpa only [Set.indicator_of_mem h] using hx
    · rw [Set.indicator_of_notMem h]
      exact positive_zero
  have hx := mismatch_once p hw h _ (rawPair_positive R hf hp)
  rw [correctRaw_eq,heq] at hx
  have hc := raw_mismatch R hf hp hm hδ he
  have hext := approximation_cost p hw h _ _ d ((correct_contraction R hi hg hi' hq).trans hd)
  have hs := smoothed_extraction p hw h hh (correctRaw R μ g) ha
  rw [jointError,withAbort_distance]
  exact hx.trans (by linarith)
