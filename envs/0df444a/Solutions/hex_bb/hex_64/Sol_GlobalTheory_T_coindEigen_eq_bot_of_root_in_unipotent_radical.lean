-- Prove2me | solution 1 for GlobalTheory.T.coindEigen_eq_bot_of_root_in_unipotent_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:13.842311+00:00
-- url     : https://prove2.me/submissions/a964f672-30f1-4b2e-9fdd-52e9a48f9cd9

import Mathlib
import Definitions.hex_5a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadical
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadicalStatement
import Theorems.hex_8c.hex_ea.Thm_GlobalTheory_FinGL_MackeyRadical_eig_eq_bot_of_radical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (ψ : AddChar F ℂ) (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V), IsCuspDatum b σ → ∀ (j : ℕ) (w : Equiv.Perm (Fin r)) (x : GL (Fin r) F), (∀ (g : GL (Fin r) F) (a c : Fin r), ((x⁻¹ * g * x : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) a c = (g : Matrix (Fin r) (Fin r) F) (w a) (w c)) → ψ ≠ 1 → ∀ a c : Fin r, cutEdge j a c → b (w a) < b (w c) → eig σ {p | x⁻¹ * (p : GL (Fin r) F) * x ∈ unip F r} (fun p => ψ (edgeSum (cutEdge j) (x⁻¹ * (p : GL (Fin r) F) * x))) = ⊥ := by
  first | exact @GlobalTheory.FinGL.MackeyRadical.eig_eq_bot_of_radical | exact GlobalTheory.FinGL.MackeyRadical.eig_eq_bot_of_radical | (intros; apply GlobalTheory.FinGL.MackeyRadical.eig_eq_bot_of_radical <;> assumption)
end _root_.GlobalTheory.T
