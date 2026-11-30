-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.connForm_I_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:35:01.54503+00:00
-- url     : https://prove2.me/submissions/c4f010cb-823c-498e-9b5e-d352645267b1

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_05.hex_07.Thm_GlobalTheory_TorsionForm_Pullback_dbar_smul_I_scalar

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
theorem _root_.solution (b v : E) (w : Ext (n + n + g)) :
    connForm τ b (Complex.I • v) w = -Complex.I • connForm τ b v w := by
  unfold connForm
  have e : (Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b (Complex.I • v)) =
      (-Complex.I) • Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v := by
    ext a e; simp [dbar_smul_I_scalar]
  rw [e, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
end GlobalTheory.TorsionForm.Pullback
