-- Prove2me | solution 1 for Formalism.L2.NG.IsoRep.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:37:30.890953+00:00
-- url     : https://prove2.me/submissions/2283622e-8006-4b01-9729-84266ae89bc4

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
open Formalism.L2.NG
open NumberField ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']
namespace Formalism.L2.NG
namespace IsoRep
theorem _root_.solution (S : Submodule ℂ (GAf L n → W)) : IsoRep S S :=
  ⟨LinearEquiv.refl ℂ S, fun _ _ _ h => h⟩
end IsoRep
end Formalism.L2.NG
