-- Prove2me | solution 1 for GlobalTheory.T.finrank_mirabolic_whittaker_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:33.480588+00:00
-- url     : https://prove2.me/submissions/ec1dc5d1-ad73-4d56-947e-869b845698d4

import Mathlib
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Theorems.hex_2f.hex_3c.Thm_GlobalTheory_FinGL_Mir_mirabolic_whittaker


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
theorem _root_.solution : ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ (k : ℕ) (P : Subgroup (GL (Fin (k + 1)) F)), (∀ g, g ∈ P ↔ ∀ j, (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (Fin.last k) j = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) (Fin.last k) j) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (π : Representation ℂ P V), finrank ℂ (eig π {p | (p : GL (Fin (k + 1)) F) ∈ unipSym F (k + 1) 0 k} fun p => ψ (edgeSum (symEdge 0 k) (p : GL (Fin (k + 1)) F))) = ∑ j ∈ Finset.range (k + 1), gam (Fintype.card F) (k - j) * finrank ℂ (eig π {p | (p : GL (Fin (k + 1)) F) ∈ unip F (k + 1)} fun p => ψ (edgeSum (cutEdge (j)) (p : GL (Fin (k + 1)) F))) := by
  first | exact @GlobalTheory.FinGL.Mir.mirabolic_whittaker | exact GlobalTheory.FinGL.Mir.mirabolic_whittaker | (intros; apply GlobalTheory.FinGL.Mir.mirabolic_whittaker <;> assumption)
end _root_.GlobalTheory.T
