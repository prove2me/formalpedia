-- Prove2me | solution 1 for GlobalTheory.InvTranspose.exists_spherical_dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:43.457208+00:00
-- url     : https://prove2.me/submissions/f2d05467-0fe2-4d2c-aae4-12ec9a4cf19e

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_3d.hex_a4.Thm_Formalism_UG_P_spherical_chiDelta_int
import Theorems.hex_61.hex_d8.Thm_Formalism_UG_P_spherical_upper_iff
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_InvTranspose_chiDelta_theta
import Theorems.hex_96.hex_05.Thm_GlobalTheory_InvTranspose_divInd_mul_right
import Theorems.hex_ae.hex_1c.Thm_GlobalTheory_InvTranspose_divInd_theta
import Theorems.hex_0c.hex_e4.Thm_GlobalTheory_InvTranspose_finsum_out_involution
import Theorems.hex_30.hex_35.Thm_GlobalTheory_InvTranspose_theta_mem
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_InvTranspose_theta_theta
import Theorems.hex_fc.hex_2c.Thm_GlobalTheory_InvTranspose_theta_upper
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (α : Fin n → ℂ) (φ : GL (Fin n) (P.adicCompletion E) → ℂ), (∀ i, α i ≠ 0) → IsSpherical E P α φ → ∃ φ' : GL (Fin n) (P.adicCompletion E) → ℂ, IsSpherical E P (fun i => (α i.rev)⁻¹) φ' ∧ φ' 1 = φ 1 ∧ ∀ d : List ℤ, d.length = n → hAct (GLint (Fin n) (Ov E P)) (divInd (Ov E P) (dualLab d)) φ' 1 = hAct (GLint (Fin n) (Ov E P)) (divInd (Ov E P) d) φ 1 := by
  intro E _ _ P n α φ _ hφ
  refine ⟨fun g => φ (theta g), ?_, by simp, ?_⟩
  · intro b g k hb hk
    have hb' := (Formalism.UG.P.spherical_upper_iff b).1 hb
    simp only [map_mul]
    rw [hφ _ _ _ ((Formalism.UG.P.spherical_upper_iff _).2 (theta_upper hb')) (theta_mem hk), chiDelta_theta E P α hb']
  · intro d hd
    have h1 : ((1 : GL (Fin n) (P.adicCompletion E)) : Matrix (Fin n) (Fin n) (P.adicCompletion E)).BlockTriangular id :=
      Matrix.blockTriangular_one
    have hr : ∀ g, ∀ k ∈ GLint (Fin n) (Ov E P), φ (g * k) = φ g := fun g k hk => by
      have := hφ 1 g k ((Formalism.UG.P.spherical_upper_iff _).2 h1) hk
      rwa [one_mul, Formalism.UG.P.spherical_chiDelta_int E P α 1 h1 (one_mem _), one_mul] at this
    unfold hAct
    simp only [one_mul, divInd_theta _ hd]
    exact finsum_out_involution _ theta theta_theta (fun k => theta_mem)
      (fun g => divInd (Ov E P) d g • φ g) (fun g k hk => by rw [divInd_mul_right _ _ _ _ hk, hr g k hk])
