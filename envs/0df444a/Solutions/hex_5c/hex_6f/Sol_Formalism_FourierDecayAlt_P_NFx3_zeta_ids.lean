-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.zeta_ids
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T23:01:05.12151+00:00
-- url     : https://prove2.me/submissions/eb5a2bea-7dab-4c24-9e61-6edb74e023a8

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_e4.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx3_op_zeta
import Theorems.hex_a2.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_FF
import Theorems.hex_5b.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_open
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem solution (hZ : Q.ZetaComm) (hz : inWb k r z) (hz' : inWb k r z') (X : ActualOps k r z z' π π') (Y : ℂ) :
    X.t Y 1 0 * X.fn 0 = X.fn 0 * X.t Y 1 0 - X.t Y 1 1 ∧ X.t Y 1 1 * X.fn 0 = X.fn 0 * X.t Y 1 1 ∧
    X.t Y 0 1 * X.fn 0 = X.fn 0 * X.t Y 0 1 ∧ X.t Y 0 1 * X.fn 2 = X.fn 2 * X.t Y 0 1 + X.t Y 1 1 ∧
    X.t Y 1 0 * X.fn 2 = X.fn 2 * X.t Y 1 0 ∧ X.t Y 1 1 * X.fn 2 = X.fn 2 * X.t Y 1 1 := by
--EXTRA--
  have H := fun (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r) (hD : (c, g) ∈ DomR k r z z') =>
    hZ (Wq →L[ℂ] Wp) k r z z' _ ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) hz hz' (Formalism.FourierDecayAlt.P.Qx8.Dp_open k r z z')
      (Formalism.FourierDecayAlt.P.Qx8.slice_FF hz hz' Φ.2 hD.1).1 g ⟨hD.2.1, hD.2.2⟩ Y
  have OZ := Formalism.FourierDecayAlt.P.NFx3.op_zeta X Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OZ 1 0 0 (-1) (fun Φ c g hD => by have h := (H Φ c g hD).1; beta_reduce at h; simp only [fnVal]; rw [h, neg_one_smul, sub_eq_add_neg])]
    rw [neg_one_smul, sub_eq_add_neg]
  · rw [OZ 1 1 0 0 (fun Φ c g hD => by have h := (H Φ c g hD).2.1; beta_reduce at h; simp only [fnVal]; rw [h]; simp only [fnVal, zero_smul, add_zero]), zero_smul, add_zero]
  · rw [OZ 0 1 0 0 (fun Φ c g hD => by have h := (H Φ c g hD).2.2.1; beta_reduce at h; simp only [fnVal]; rw [h]; simp only [fnVal, zero_smul, add_zero]), zero_smul, add_zero]
  · rw [OZ 0 1 2 1 (fun Φ c g hD => by have h := (H Φ c g hD).2.2.2.1; beta_reduce at h; simp only [fnVal]; rw [h]; simp only [fnVal, one_smul]), one_smul]
  · rw [OZ 1 0 2 0 (fun Φ c g hD => by have h := (H Φ c g hD).2.2.2.2.1; beta_reduce at h; simp only [fnVal]; rw [h]; simp only [fnVal, zero_smul, add_zero]), zero_smul, add_zero]
  · rw [OZ 1 1 2 0 (fun Φ c g hD => by have h := (H Φ c g hD).2.2.2.2.2; beta_reduce at h; simp only [fnVal]; rw [h]; simp only [fnVal, zero_smul, add_zero]), zero_smul, add_zero]

