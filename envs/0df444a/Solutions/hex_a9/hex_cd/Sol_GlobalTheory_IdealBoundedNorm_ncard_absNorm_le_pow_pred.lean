-- Prove2me | solution 1 for GlobalTheory.IdealBoundedNorm.ncard_absNorm_le_pow_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:27.411805+00:00
-- url     : https://prove2.me/submissions/53a9d63e-a47b-4c13-94fc-ac39913d64f3

import Mathlib
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_62.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardAbsNormLePowPred
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_IdealBoundedNorm_finite_setOf_absNorm_le
import Theorems.hex_4a.hex_e0.Thm_GlobalTheory_ncard_ideal_absNorm_eq_le
import Theorems.hex_e6.hex_bf.Thm_GlobalTheory_sum_zeta_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset
open GlobalTheory GlobalTheory.IdealBoundedNorm
namespace GlobalTheory.IdealBoundedNorm
theorem _root_.solution (K : Type) [Field K] [NumberField K] (Y : ℝ) (hY : 1 ≤ Y) :
    ((({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y}).ncard : ℕ) : ℝ)
      ≤ Y * (1 + Real.log Y) ^ (Module.finrank ℚ K - 1) := by
  classical
  have hS := finite_setOf_absNorm_le K Y

  have key : ({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y}).ncard
      ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊, (ArithmeticFunction.zeta ^ Module.finrank ℚ K : ArithmeticFunction ℕ) n := by
    rw [← hS.coe_toFinset, Set.ncard_coe_finset]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun I => Ideal.absNorm I) (t := Ioc 0 ⌊Y⌋₊) ?_]
    · refine Finset.sum_le_sum fun n hn => ?_
      refine le_trans ?_ (GlobalTheory.ncard_ideal_absNorm_eq_le K (Finset.mem_Ioc.1 hn).1.ne')
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Ideal.finite_setOfPred_absNorm_eq n)
      intro I hI
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hI ⊢
      exact hI.2
    · intro I hI
      simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq] at hI
      simp only [Finset.coe_Ioc, Set.mem_Ioc]
      exact ⟨Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI.1), Nat.le_floor hI.2⟩
  have hm : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  calc ((({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y}).ncard : ℕ) : ℝ)
      ≤ ((∑ n ∈ Ioc 0 ⌊Y⌋₊,
          (ArithmeticFunction.zeta ^ Module.finrank ℚ K : ArithmeticFunction ℕ) n : ℕ) : ℝ) := by
        exact_mod_cast key
    _ ≤ Y * (1 + Real.log Y) ^ (Module.finrank ℚ K - 1) := GlobalTheory.sum_zeta_pow_le hm hY
end GlobalTheory.IdealBoundedNorm
