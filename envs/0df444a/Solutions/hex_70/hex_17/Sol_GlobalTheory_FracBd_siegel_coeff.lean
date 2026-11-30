-- Prove2me | solution 1 for GlobalTheory.FracBd.siegel_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:44:58.753591+00:00
-- url     : https://prove2.me/submissions/ca277ac0-e821-4ffa-9649-5209f1cb412a

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
import Theorems.hex_0d.hex_e6.Thm_GlobalTheory_FracBd_coeff_cmp
import Theorems.hex_17.hex_26.Thm_GlobalTheory_FracBd_eps_zeta
import Theorems.hex_f9.hex_74.Thm_GlobalTheory_FracBd_mem_closure_of_eps
import Theorems.hex_7e.hex_c8.Thm_GlobalTheory_FracBd_admissible_of_integral_conj_le
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_T_siegel_unit_q_expansion_coefficients
import Theorems.hex_79.hex_43.Thm_GlobalTheory_T_smoothedSiegelUnit_index_add_intVector
import Theorems.hex_5c.hex_0a.Thm_GlobalTheory_T_smoothedSiegelUnit_qExpansion_coeffs_integral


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
open GlobalTheory.QFam
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) {M c : ℕ} (hM : 0 < M) (hc1 : 1 < c)
    (hc6 : Nat.Coprime c 6) (hcM : c ≡ 1 [MOD M]) (a b : ℤ) (hab : ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b)) (r : ℚ) :
    (X.exp (siegel X c ![(a : ℚ) / M, (b : ℚ) / M])).coeff r ∈ Subring.closure {eOm ε (1 / (M : ℚ))} := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcop : Nat.Coprime c M := by
    have := hcM.gcd_eq
    rwa [Nat.gcd_one_left] at this
  set a0 : ℕ := (a % (M : ℤ)).toNat with ha0
  set b0 : ℕ := (b % (M : ℤ)).toNat with hb0
  have ha0' : (a0 : ℤ) = a % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)
  have hb0' : (b0 : ℤ) = b % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)
  have hlt : a0 < M := by
    have := Int.emod_lt_of_pos a (by exact_mod_cast hM : (0 : ℤ) < M)
    omega
  have hqa : (a : ℚ) = (M : ℚ) * ((a / (M : ℤ) : ℤ) : ℚ) + (a0 : ℚ) := by
    have h : a = (M : ℤ) * (a / (M : ℤ)) + (a0 : ℤ) := by linarith [Int.emod_def a (M : ℤ), ha0']
    exact_mod_cast h
  have hqb : (b : ℚ) = (M : ℚ) * ((b / (M : ℤ) : ℤ) : ℚ) + (b0 : ℚ) := by
    have h : b = (M : ℤ) * (b / (M : ℤ)) + (b0 : ℤ) := by linarith [Int.emod_def b (M : ℤ), hb0']
    exact_mod_cast h
  have hab0 : ¬ ((M : ℤ) ∣ (a0 : ℤ) ∧ (M : ℤ) ∣ (b0 : ℤ)) := by
    rintro ⟨h1, h2⟩
    apply hab
    rw [ha0'] at h1
    rw [hb0'] at h2
    exact ⟨(Int.dvd_iff_emod_eq_zero).2 (by have := Int.emod_emod_of_dvd a (dvd_refl (M : ℤ)); omega),
      (Int.dvd_iff_emod_eq_zero).2 (by have := Int.emod_emod_of_dvd b (dvd_refl (M : ℤ)); omega)⟩
  have hadm : admitted c ![(a0 : ℚ) / M, (b0 : ℚ) / M] := by
    have := admissible_of_integral_conj_le hM hc1 hc6 hcM hab0
    simpa using this
  set n : Fin 2 → ℤ := ![a / (M : ℤ), b / (M : ℤ)] with hn
  have hx : (![(a : ℚ) / M, (b : ℚ) / M] : Fin 2 → ℚ) = fun i => (![(a0 : ℚ) / M, (b0 : ℚ) / M] : Fin 2 → ℚ) i + n i := by
    funext i
    fin_cases i
    · simp only [n, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hqa]; field_simp; ring
    · simp only [n, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hqb]; field_simp; ring
  have hsg : sgC c ![(a : ℚ) / M, (b : ℚ) / M] = sgC c ![(a0 : ℚ) / M, (b0 : ℚ) / M] := by
    funext z
    unfold sgC
    rw [hx]
    exact GlobalTheory.T.smoothedSiegelUnit_index_add_intVector c _ n _ hadm
  have hsie : siegel X c ![(a : ℚ) / M, (b : ℚ) / M] = siegel X c ![(a0 : ℚ) / M, (b0 : ℚ) / M] := by
    unfold siegel
    rw [hsg]
  rw [hsie]
  obtain ⟨k, A, hQ, hc, hz⟩ := GlobalTheory.T.siegel_unit_q_expansion_coefficients Ω ε X c M a0 b0 hM hlt hadm
  obtain ⟨k', hk'⟩ := GlobalTheory.T.smoothedSiegelUnit_qExpansion_coeffs_integral c M a0 hM hlt
  obtain ⟨A', hQ', -, -, hA', -⟩ := hk' b0 hadm
  have hAn : ∀ m, A m ∈ Subring.closure {eOm ε (1 / (M : ℚ))} := by
    intro m
    apply mem_closure_of_eps ε
    rw [eps_zeta ε hM]
    rcases coeff_cmp hM hQ' hQ m with h | ⟨m', h⟩
    · rw [show ε (A m) = 0 from h]; exact zero_mem _
    · rw [show ε (A m) = A' m' from h]; exact hA' hcop m'
  by_cases hr : ∃ m : ℕ, r = ((k : ℚ) + m) / M
  · obtain ⟨m, rfl⟩ := hr
    rw [hc m]
    exact hAn m
  · push_neg at hr
    rw [hz r hr]
    exact zero_mem _
end GlobalTheory.FracBd
