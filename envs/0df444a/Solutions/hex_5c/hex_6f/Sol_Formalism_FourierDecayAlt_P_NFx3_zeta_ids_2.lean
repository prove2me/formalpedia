-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.zeta_ids
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:55.79951+00:00
-- url     : https://prove2.me/submissions/0f2319bf-388a-4192-80fe-d0ce098911ad

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_e4.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx3_op_zeta
import Theorems.hex_28.hex_bf.Thm_Formalism_FourierDecayAlt_P_NFx3_fnVal_zero
import Theorems.hex_d7.hex_d1.Thm_Formalism_FourierDecayAlt_P_NFx3_fnVal_two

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
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (hZ : Q.ZetaComm) (hz : inWb k r z) (hz' : inWb k r z') (X : ActualOps k r z z' π π') (Y : ℂ) :
    X.t Y 1 0 * X.fn 0 = X.fn 0 * X.t Y 1 0 - X.t Y 1 1 ∧ X.t Y 1 1 * X.fn 0 = X.fn 0 * X.t Y 1 1 ∧
    X.t Y 0 1 * X.fn 0 = X.fn 0 * X.t Y 0 1 ∧ X.t Y 0 1 * X.fn 2 = X.fn 2 * X.t Y 0 1 + X.t Y 1 1 ∧
    X.t Y 1 0 * X.fn 2 = X.fn 2 * X.t Y 1 0 ∧ X.t Y 1 1 * X.fn 2 = X.fn 2 * X.t Y 1 1 := by
  have H : ∀ (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r), (c, g) ∈ DomR k r z z' →
      let f : Mx k r → (Wq →L[ℂ] Wp) := (Φ : Fn k r (Wq →L[ℂ] Wp)) c
      let ζ : Mx k r → ℂ := zetaL k r z z' (Fin.last r)
      tL k r z z' (Fin.last r) Y 1 0 (fun x => ζ x • f x) g =
          ζ g • tL k r z z' (Fin.last r) Y 1 0 f g - tL k r z z' (Fin.last r) Y 1 1 f g ∧
        tL k r z z' (Fin.last r) Y 1 1 (fun x => ζ x • f x) g = ζ g • tL k r z z' (Fin.last r) Y 1 1 f g ∧
        tL k r z z' (Fin.last r) Y 0 1 (fun x => ζ x • f x) g = ζ g • tL k r z z' (Fin.last r) Y 0 1 f g ∧
        tL k r z z' (Fin.last r) Y 0 1 (fun x => star (ζ x) • f x) g =
          star (ζ g) • tL k r z z' (Fin.last r) Y 0 1 f g + tL k r z z' (Fin.last r) Y 1 1 f g ∧
        tL k r z z' (Fin.last r) Y 1 0 (fun x => star (ζ x) • f x) g = star (ζ g) • tL k r z z' (Fin.last r) Y 1 0 f g ∧
        tL k r z z' (Fin.last r) Y 1 1 (fun x => star (ζ x) • f x) g = star (ζ g) • tL k r z z' (Fin.last r) Y 1 1 f g :=
    fun Φ c g hx => hZ (Wq →L[ℂ] Wp) k r z z' (Qx5.Dp k r z z') ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) hz hz'
      (Qx5.Dp_open k r z z') (Qx5.slice_smooth Φ.2 hx.1) g ⟨hx.2.1, hx.2.2⟩ Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := op_zeta X Y 1 0 0 (-1) fun Φ c g hx => by
      simp only [fnVal_zero]; rw [(H Φ c g hx).1, neg_one_smul]; abel
    rw [this, neg_one_smul, ← sub_eq_add_neg]
  · have := op_zeta X Y 1 1 0 0 fun Φ c g hx => by
      simp only [fnVal_zero]; rw [(H Φ c g hx).2.1, zero_smul, add_zero]
    rw [this, zero_smul, add_zero]
  · have := op_zeta X Y 0 1 0 0 fun Φ c g hx => by
      simp only [fnVal_zero]; rw [(H Φ c g hx).2.2.1, zero_smul, add_zero]
    rw [this, zero_smul, add_zero]
  · have := op_zeta X Y 0 1 2 1 fun Φ c g hx => by
      simp only [fnVal_two]; rw [(H Φ c g hx).2.2.2.1, one_smul]
    rw [this, one_smul]
  · have := op_zeta X Y 1 0 2 0 fun Φ c g hx => by
      simp only [fnVal_two]; rw [(H Φ c g hx).2.2.2.2.1, zero_smul, add_zero]
    rw [this, zero_smul, add_zero]
  · have := op_zeta X Y 1 1 2 0 fun Φ c g hx => by
      simp only [fnVal_two]; rw [(H Φ c g hx).2.2.2.2.2, zero_smul, add_zero]
    rw [this, zero_smul, add_zero]
end Formalism.FourierDecayAlt.P.NFx3
