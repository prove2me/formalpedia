-- Prove2me | solution 1 for GlobalTheory.TorsionForm.per_vecMul_den_inv_eq_per_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:53.909404+00:00
-- url     : https://prove2.me/submissions/ce323043-cdff-4521-954d-c1860ec1d5fc

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Theorems.hex_6f.hex_3f.Thm_GlobalTheory_TorsionForm_per_vecMul_symplectic_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ)
    (x : Fl g) (hu : IsUnit (den γ T)) :
    per T x ᵥ* (den γ T)⁻¹ = per (moeb γ T) (x ᵥ* (γ⁻¹).mat) := by
  have h1 : (γ⁻¹).mat * γ.mat = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hx : x = (x ᵥ* (γ⁻¹).mat) ᵥ* γ.mat := by
    rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  generalize x ᵥ* (γ⁻¹).mat = y at hx
  subst hx
  rw [per_vecMul_symplectic_mat, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.vecMul_one]
  rfl
end GlobalTheory.TorsionForm
