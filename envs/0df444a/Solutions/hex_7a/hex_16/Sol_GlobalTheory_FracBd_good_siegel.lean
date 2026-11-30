-- Prove2me | solution 1 for GlobalTheory.FracBd.good_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:07.405156+00:00
-- url     : https://prove2.me/submissions/e27defd0-abb8-492a-9237-81e47f73cb98

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
import Theorems.hex_17.hex_26.Thm_GlobalTheory_FracBd_eps_zeta
import Theorems.hex_7e.hex_c8.Thm_GlobalTheory_FracBd_admissible_of_integral_conj_le
import Theorems.hex_70.hex_17.Thm_GlobalTheory_FracBd_siegel_coeff
import Theorems.hex_b7.hex_9c.Thm_GlobalTheory_FracBd_good_closure
import Theorems.hex_10.hex_be.Thm_GlobalTheory_T_siegelUnitInTower_sl_action_rowVector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) {M c : ℕ} (hM : 0 < M) (hc1 : 1 < c)
    (hc6 : Nat.Coprime c 6) (hcM : c ≡ 1 [MOD M]) (a b : ℤ) (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b))
    (γ : SL(2, ℤ)) : Good (X.exp (X.sl (ofSL γ) (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]))) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [GlobalTheory.T.siegelUnitInTower_sl_action_rowVector Ω ε X c _ γ (admissible_of_integral_conj_le hM hc1 hc6 hcM hab)]
  have hdet : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at this
    exact this
  set a' : ℤ := a * γ 0 0 + b * γ 1 0 with ha'
  set b' : ℤ := a * γ 0 1 + b * γ 1 1 with hb'
  have hact : act ![(a : ℚ) / M, (b : ℚ) / M] γ = ![(a' : ℚ) / M, (b' : ℚ) / M] := by
    funext i
    fin_cases i
    · simp [act, Fin.sum_univ_two, a']
      field_simp
    · simp [act, Fin.sum_univ_two, b']
      field_simp
  have hab' : ¬ ((M : ℤ) ∣ a' ∧ (M : ℤ) ∣ b') := by
    rintro ⟨h1, h2⟩
    apply hab
    have ea : a = a' * γ 1 1 - b' * γ 1 0 := by simp only [a', b']; linear_combination (-a) * hdet
    have eb : b = b' * γ 0 0 - a' * γ 0 1 := by simp only [a', b']; linear_combination (-b) * hdet
    exact ⟨ea ▸ dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _),
      eb ▸ dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)⟩
  rw [hact]
  have hζ : eOm ε (1 / (M : ℚ)) ^ M = 1 := by
    apply ε.injective
    rw [map_pow, eps_zeta ε hM, map_one]
    unfold ee
    rw [← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * Complex.I * (1 / M)) = 2 * Real.pi * Complex.I := by
      have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  exact good_closure hM hζ (siegel_coeff ε X hM hc1 hc6 hcM a' b' hab')
end GlobalTheory.FracBd
