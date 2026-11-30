-- Prove2me | solution 1 for GlobalTheory.T.absDetOnStableSubspace_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:26.439715+00:00
-- url     : https://prove2.me/submissions/107240f2-51c5-4b70-9ca0-358ba11f583a

import Mathlib
import Definitions.hex_38.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTranspose
import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTransposeStatement
import Theorems.hex_4c.hex_ab.Thm_GlobalTheory_FlagMeas_DetAdj_detOn_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) (V : Submodule ℂ (Fin n → ℂ)), (∀ y ∈ V, g *ᵥ y ∈ V) → (∀ y ∈ V, gᴴ *ᵥ y ∈ V) → GlobalTheory.FlagMeas.detOn gᴴ V = GlobalTheory.FlagMeas.detOn g V := by
  first | exact @GlobalTheory.FlagMeas.DetAdj.detOn_conjTranspose | exact GlobalTheory.FlagMeas.DetAdj.detOn_conjTranspose | (intros; apply GlobalTheory.FlagMeas.DetAdj.detOn_conjTranspose <;> assumption)
end _root_.GlobalTheory.T
