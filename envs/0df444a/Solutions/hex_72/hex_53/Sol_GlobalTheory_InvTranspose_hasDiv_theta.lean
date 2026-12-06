-- Prove2me | solution 1 for GlobalTheory.InvTranspose.hasDiv_theta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:47.240422+00:00
-- url     : https://prove2.me/submissions/193007db-e602-4c76-b7f4-8bb290308bf3

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_62.hex_59.Thm_GlobalTheory_InvTranspose_coe_theta
import Theorems.hex_20.hex_57.Thm_GlobalTheory_InvTranspose_flipM_diagonal
import Theorems.hex_30.hex_35.Thm_GlobalTheory_InvTranspose_theta_mem
import Theorems.hex_01.hex_7c.Thm_P2M_GlobalTheory_InvTranspose_getD_dualLab__1e6232591465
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
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {O : Subring L} {d : List ℤ} (hd : d.length = n) {g : GL (Fin n) L} (h : HasDiv O d g) :
    HasDiv O (dualLab d) (theta g) := by
  obtain ⟨ϖ, hϖ, a, ha, b, hb, e⟩ := h
  have h0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  let D : GL (Fin n) L := ⟨Matrix.diagonal (fun i : Fin n => ϖ ^ d.getD i 0),
    Matrix.diagonal (fun i : Fin n => ϖ ^ (-(d.getD i 0))),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]⟩
  have hg : g = a * D * b := Units.ext e
  refine ⟨ϖ, hϖ, theta a, theta_mem ha, theta b, theta_mem hb, ?_⟩
  rw [hg, map_mul, map_mul, Units.val_mul, Units.val_mul]
  congr 2
  rw [coe_theta]
  change flipM (Matrix.diagonal (fun i : Fin n => ϖ ^ (-(d.getD i 0)))) = _
  rw [flipM_diagonal]
  congr 1
  funext i
  rw [getD_dualLab' d hd]
