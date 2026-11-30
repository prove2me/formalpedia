-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.phiPi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:29.145371+00:00
-- url     : https://prove2.me/submissions/16a98ce3-a645-4632-b94e-3e417ffa36b8

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_e2.hex_83.Thm_GlobalTheory_PsiLemmaCompare_substHom_coe
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_PsiLemmaCompare_substL_eq
import Theorems.hex_16.hex_f0.Thm_GlobalTheory_PsiLemmaCompare_hom_ext
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_mul
import Theorems.hex_09.hex_1f.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_not
import Theorems.hex_99.hex_07.Thm_GlobalTheory_PsiLemmaCompare_coeff_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (x : k⸨X⸩) : OnePlusPowerCharacters.phiPi k l x = FrobeniusBinomialReduction.frobπ k l x := by
  have hp := hl.out.ne_zero
  have h0 : PowerSeries.constantCoeff ((PowerSeries.X : k⟦X⟧) ^ l) = 0 := by simp [hp]
  have h1 : ((PowerSeries.X : k⟦X⟧) ^ l) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  rw [FrobeniusBinomialReduction.frobπ, substL_eq _ h0 h1]
  congr 1
  refine hom_ext fun a => ?_
  rw [substHom_coe]
  ext n
  have hpos : (0 : ℤ) < l := by exact_mod_cast hl.out.pos
  by_cases hd : (l : ℤ) ∣ n
  · obtain ⟨q, rfl⟩ := hd
    rw [phiPi_coeff_mul]
    rcases lt_or_ge q 0 with hq | hq
    · rw [coeff_neg k a hq, coeff_neg k _ (mul_neg_of_pos_of_neg hpos hq)]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      rw [← Nat.cast_mul, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_subst_X_pow hp, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hl.out.pos]
      simp
  · rw [phiPi_coeff_not k l _ _ hd]
    rcases lt_or_ge n 0 with hq | hq
    · rw [coeff_neg k _ hq]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_subst_X_pow hp, if_neg]
      exact fun h => hd (Int.natCast_dvd_natCast.2 h)
end GlobalTheory.PsiLemmaCompare
