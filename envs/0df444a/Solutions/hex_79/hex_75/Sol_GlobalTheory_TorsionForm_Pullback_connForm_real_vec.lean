-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.connForm_real_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:34.555168+00:00
-- url     : https://prove2.me/submissions/478c9f1e-1026-4b7e-a4cc-3fbca2a3d777

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_e2.hex_8f.Thm_GlobalTheory_TorsionForm_Pullback_dbar_real_smul_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (b v : E) (r : ℝ) (w : Ext (n + n + g)) :
    connForm τ b (r • v) w = r • connForm τ b v w := by
  unfold connForm
  have e : (Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b (r • v)) =
      (r : ℂ) • Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v := by
    ext a e; simp [dbar_real_smul_scalar, Complex.real_smul]
  rw [e, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, Complex.coe_smul]
end GlobalTheory.TorsionForm.Pullback
