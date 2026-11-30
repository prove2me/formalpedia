-- Prove2me | solution 1 for GlobalTheory.T.tensorial_form_pullback_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:04.012754+00:00
-- url     : https://prove2.me/submissions/22bb7b14-fca7-4164-951e-c2325e8bb34d

import Mathlib
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_0b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplitStatement
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_superconn_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g n : ℕ} (τ' : E' → Matrix (Fin g) (Fin g) ℂ) (h' : Pt E' g → ℝ) (β : Fin n → E') (u : ℝ) (R : Pt E' g → Ext (n + n + g)) (P : Pt E' g) (A Ab : E → Ext (n + n + g)) (ψ : Fin n → E' →L[ℂ] E), (∀ v w, A (v + w) = A v + A w) → (∀ v, A (Complex.I • v) = Complex.I • A v) → (∀ v w, Ab (v + w) = Ab v + Ab w) → (∀ v, Ab (Complex.I • v) = -Complex.I • Ab v) → (∀ i k, ψ i (β k) = ψ k (β i)) → R P = 0 → (∀ w : Pt E' g, fderiv ℝ R P w = ∑ i, (wedge (dt g i) (A (ψ i w.1)) + wedge (dtb g i) (Ab (ψ i w.1)))) → superconn τ' h' β u R P = 0 := by
  first | exact @GlobalTheory.TorsionForm.Pullback.Tensorial.superconn_eq_zero | exact GlobalTheory.TorsionForm.Pullback.Tensorial.superconn_eq_zero | (intros; apply GlobalTheory.TorsionForm.Pullback.Tensorial.superconn_eq_zero <;> assumption)
end _root_.GlobalTheory.T
