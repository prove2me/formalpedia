-- Prove2me | solution 1 for CVQKD.Discrete.Tests.extract_from_cells
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:22.769034+00:00
-- url     : https://prove2.me/submissions/4cb23e75-d0aa-4cba-a0d3-749565824611

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_9e.hex_0e.Def_CVQKD_Discrete_Matching_Cost
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_44.hex_41.Def_CVQKD_Discrete_Projection_Physical
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_33.hex_ba.Thm_CVQKD_Discrete_Code_cell_smoothing
import Theorems.hex_ee.hex_77.Thm_CVQKD_Discrete_Tests_actual_integrable
import Theorems.hex_6f.hex_f4.Thm_CVQKD_Discrete_cellCost_witness
import Theorems.hex_76.hex_66.Thm_CVQKD_Discrete_fullData_mass
import Theorems.hex_12.hex_5b.Thm_CVQKD_Discrete_integrable_fullData
import Theorems.hex_a2.hex_7b.Thm_CVQKD_Discrete_matching_extraction
import Theorems.hex_2c.hex_a4.Thm_CVQKD_Discrete_restrict_fullData
import Theorems.hex_83.hex_5c.Thm_CVQKD_Discrete_verified_errors
import Theorems.hex_93.hex_11.Thm_CVQKD_Parallel_Extraction_key_length_pa_bound

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]
variable {V Tag Key F A : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F] [Fintype A]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key] {q : Quantization} {t : ℕ}
open CVQKD.Discrete.Tests

theorem solution (D : Code n m t q) {B d : ℝ} (hB : 0 < B)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hq : ∀ z, Positive (f z)) (hm : totalTrace (sampleMeasure n m) f ≤ 1)
    (hc : CellBound D.blocks q f B)
    (hd : (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ d)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (Public n t q V Tag) E))
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - Real.logb 2 B - (t : ℝ) -
      (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let R := D.checked P.score w hw tag
    jointError p h (rawPair R (sampleMeasure n m) (fullData C N)) abort ≤
      ((2 : ℝ)^r)⁻¹ + d + ε/2 := by
  let R := D.checked P.score w hw tag
  have hs : ∀ z j x, x ∉ scoreEvent P.score → R.weight ((z,z),j) x = 0 := by
    intro z j x hx
    simp only [R,Code.checked,verified,D.match_pass P.score z j.1 x hx,zero_mul]
  have hi := P.actual_integrable N
  rw [← restrict_fullData C M N P.score] at hi hd
  let a := B * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n)
  have he := matching_extraction R (integrable_fullData C N)
    (Eventually.of_forall (fullData_positive C N)) (fullData_mass C N).le
    (scoreEvent P.score) hs hi hf (Eventually.of_forall hq) hd
    (by positivity) (verified_errors (D.kernel P.score) w hw tag hv) p hp h hh abort
    (by unfold a; positivity : 0 ≤ a)
  have hz : cellCost D.blocks q f B ≤ 0 := by
    simpa using cellCost_witness D.blocks q f hf (Eventually.of_forall hq) hm hc
  have ha := (D.cell_smoothing P.score w hw tag hB.le r htag hf (Eventually.of_forall hq)).trans hz
  have hl : (1/2 : ℝ) * Real.sqrt ((2:ℝ)^ell * a) ≤ ε/2 := by
    apply key_length_pa_bound ell t r B ((2:ℝ)^(2*n)) ε hB (by positivity) hε
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    push_cast
    simpa only [mul_one] using hlen
  rw [hkey,htag,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at he
  refine he.trans (add_le_add ?_ hl)
  exact add_le_of_nonpos_right ha
