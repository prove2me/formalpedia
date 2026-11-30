-- Prove2me | solution 1 for Formalism.MainNotions.N.blockRep_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:36:25.113735+00:00
-- url     : https://prove2.me/submissions/c502c9a2-aa23-47b5-80af-2f7d9abed675

import Mathlib
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Matrix
variable {Γ k : Type} [Group Γ] [Field k] {a b : ℕ}
namespace Formalism.MainNotions.N
theorem _root_.solution (ρ : Γ →* GL (Fin a) k) (ρ' : Γ →* GL (Fin b) k) (g : Γ) :
    ((blockRep ρ ρ' g : GL _ _) : Matrix (Fin (a + b)) (Fin (a + b)) k) =
      blockHom k a b ((ρ g : Matrix (Fin a) (Fin a) k), (ρ' g : Matrix (Fin b) (Fin b) k)) := rfl
end Formalism.MainNotions.N
