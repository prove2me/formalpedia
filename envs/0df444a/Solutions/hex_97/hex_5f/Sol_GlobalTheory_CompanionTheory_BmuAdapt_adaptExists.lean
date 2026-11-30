-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuAdapt.adaptExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:57.122057+00:00
-- url     : https://prove2.me/submissions/82beedeb-2e00-4f48-9630-a3475cc821a3

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Theorems.hex_74.hex_13.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_left
import Theorems.hex_2e.hex_25.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_smul_right
import Theorems.hex_1a.hex_6c.Thm_GlobalTheory_CompanionTheory_BmuAdapt_star_herm
import Theorems.hex_7c.hex_59.Thm_GlobalTheory_CompanionTheory_BmuAdapt_exists_move
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_CompanionTheory_BmuAdapt_star_inv_sqrt_two_bis
import Theorems.hex_63.hex_46.Thm_GlobalTheory_CompanionTheory_BmuAdapt_inv_sqrt_two_mul_self_bis
import Theorems.hex_ef.hex_c3.Thm_GlobalTheory_CompanionTheory_BmuAdapt_unitary_adapted_basis_apply_basis
import Theorems.hex_59.hex_1e.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_bvec
import Theorems.hex_90.hex_ca.Thm_GlobalTheory_CompanionTheory_BmuAdapt_unitary_adapted_basis_is_unitary
import Theorems.hex_e9.hex_f7.Thm_GlobalTheory_CompanionTheory_BmuAdapt_A_qq
import Theorems.hex_80.hex_79.Thm_GlobalTheory_CompanionTheory_BmuAdapt_col_p
import Theorems.hex_96.hex_d2.Thm_GlobalTheory_CompanionTheory_BmuAdapt_col_q
import Theorems.hex_b6.hex_58.Thm_GlobalTheory_CompanionTheory_BmuAdapt_unitary_adapted_basis_transforms_form
import Theorems.hex_f8.hex_6e.Thm_GlobalTheory_CompanionTheory_BmuAdapt_Hpk_herm
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_outer
import Theorems.hex_a9.hex_eb.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuAdapt
namespace GlobalTheory.CompanionTheory.BmuAdapt
theorem _root_.solution : AdaptExists := by
  intro k r hk
  refine ⟨⟨G0 k r, unitary_adapted_basis_is_unitary k r hk, unitary_adapted_basis_transforms_form k r hk⟩, ?_⟩
  intro z hz hT
  set ρ : ℝ := Real.sqrt (Tz k r z / 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ2 : (ρ : ℂ) * ρ = (Tz k r z : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, hρ, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  set u : Fin (2 * r + k + 1) → ℂ := ((ρ : ℂ) * (2 * s2)) • bvec (wI k r (Fin.last k)) with hu
  have hzz : herm (Hpk k r) z z = -(Tz k r z : ℂ) := by
    have h := star_herm (Hpk_herm k r) z z
    have h' : ((herm (Hpk k r) z z).re : ℂ) = herm (Hpk k r) z z := Complex.conj_eq_iff_re.mp h
    rw [← h']; simp [Tz]
  have hww : Hpk k r (wI k r (Fin.last k)) (wI k r (Fin.last k)) = -1 :=
    A_qq hk (by simp [wI]) (by simp [wI])
  have huu : herm (Hpk k r) u u = -(Tz k r z : ℂ) := by
    have h2 : star (2 : ℂ) = 2 := by simp
    have h3 : star (ρ : ℂ) = ρ := by simp
    rw [hu, herm_smul_left, herm_smul_right, herm_bvec, hww, star_mul', star_mul', star_inv_sqrt_two_bis, h2, h3]
    linear_combination (-4 * (ρ : ℂ) * ρ) * inv_sqrt_two_mul_self_bis - 2 * hρ2
  have huW : inWb k r u := by
    intro i hi
    have : i ≠ wI k r (Fin.last k) := by
      intro h
      rw [h] at hi
      simp only [wI, Fin.val_last] at hi
      omega
    simp [hu, bvec, this]
  obtain ⟨γ, hγ, hγu, hfix⟩ := exists_move (Hpk_herm k r) u z (by rw [huu, hzz])
    (by rw [huu]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hT.ne'))
  have hout : ∀ i : Fin (2 * r + k + 1), (i.val < r ∨ r + k < i.val) → (γ * G0 k r) *ᵥ bvec i = bvec i := by
    intro i hi
    rw [← mulVec_mulVec, unitary_adapted_basis_apply_basis, col, if_neg (by omega), if_neg (by omega)]
    exact hfix _ (herm_outer k r i hi u huW) (herm_outer k r i hi z hz)
  refine ⟨γ * G0 k r, ?_, ?_, ρ, hρ0, ?_⟩
  · rw [conjTranspose_mul, ← unitary_adapted_basis_transforms_form k r hk]
    conv_rhs => rw [← hγ]
    simp only [Matrix.mul_assoc]
  · intro a
    have := a.isLt
    exact ⟨hout _ (by simp only [eI]; omega), hout _ (by simp only [esI]; omega)⟩
  · rw [← hγu, ← mulVec_mulVec, ← mulVec_smul]
    congr 1
    rw [mulVec_sub, unitary_adapted_basis_apply_basis, unitary_adapted_basis_apply_basis, col_p (by simp [wI]), col_q hk (by simp [wI]), hu]
    module
end GlobalTheory.CompanionTheory.BmuAdapt
