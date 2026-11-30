-- Prove2me | solution 1 for GlobalTheory.T.connection_pullback_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:31.152135+00:00
-- url     : https://prove2.me/submissions/315ed95d-37cd-4bbc-ba37-0a3fa51f009d

import Mathlib
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiable
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiableStatement
import Theorems.hex_bd.hex_73.Thm_GlobalTheory_TorsionForm_SuperconnComp_superconn_comp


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
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g n : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (φ : E' → E) (β : Fin n → E') (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E' g), DifferentiableAt ℂ φ P.1 → (∀ i j, DifferentiableAt ℂ (fun b => τ b i j) (φ P.1)) → DifferentiableAt ℝ h (φ P.1, P.2) → h (φ P.1, P.2) ≠ 0 → DifferentiableAt ℝ s (φ P.1, P.2) → superconn (τ ∘ φ) (fun Q => h (φ Q.1, Q.2)) β u (fun Q => s (φ Q.1, Q.2)) P = superconn τ h (fun i => fderiv ℂ φ P.1 (β i)) u s (φ P.1, P.2) := by
  first | exact @GlobalTheory.TorsionForm.SuperconnComp.superconn_comp | exact GlobalTheory.TorsionForm.SuperconnComp.superconn_comp | (intros; apply GlobalTheory.TorsionForm.SuperconnComp.superconn_comp <;> assumption)
end _root_.GlobalTheory.T
