-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Inhab.exists_host_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:08:12.625503+00:00
-- url     : https://prove2.me/submissions/9d4aeb8b-2108-4324-a29d-cf6aeb7f8d36

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Theorems.hex_d9.hex_3b.Thm_GlobalTheory_Diag_PG_Inhab_exists_host_level_gen
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.Diag.PG.Inhab
theorem _root_.solution (eps : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R → 2 ≤ R.e →
      R.toFrame = Formalism.HC.cyclicFrame R.e →
      ∃ (H : Host R) (T : ℕ) (π : 𝓞 H.E), T.Prime ∧ T ∈ H.levelPrimes ∧ (T ≠ H.pde ∧ T ≠ H.pde') ∧ (π : H.E) ∈ H.K ∧
        (π : H.E) * H.conj (π : H.E) = (T : H.E) ∧
        (π - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)} ∧
        (∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) ∧ THyp H ∧ H.TT.Nonempty ∧ H.T2.Nonempty ∧
        H.Lw = Lwv s ∧ (⌊s.x ^ (eps / 5)⌋₊ ≤ H.splitBound ∧ SplitLab H s.x eps) ∧ Real.log H.rdE ≤ s.x ^ (eps / 2) ∧
        (∀ i, ((R.k : ℝ) * bx s.x eps) ^ 8 ≤ (H.g i : ℝ) ∧ (H.g i : ℝ) ≤ bx s.x eps ^ (9 : ℝ)) ∧
        bx s.x eps ^ ((1 / 2 : ℝ) * (R.m : ℝ)) ≤ (T : ℝ) ∧ (T : ℝ) ≤ bx s.x eps ^ ((1 : ℝ) * (R.m : ℝ)) := by
  obtain ⟨x0, h⟩ := exists_host_level_gen eps (1 / 2) 1 h0 h1 le_rfl (by norm_num)
  refine ⟨x0, fun s R hs hx hR he hφ => ?_⟩
  obtain ⟨H, T, π, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, -⟩ := h s R hs hx hR he hφ
  exact ⟨H, T, π, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
end GlobalTheory.Diag.PG.Inhab
