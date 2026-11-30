-- Prove2me | solution 1 for Formalism.L2.NG.AlgWt.Iso.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:19:11.871802+00:00
-- url     : https://prove2.me/submissions/a2bcae05-c59b-41e3-b119-3b2c2e5b0fa9

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl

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
namespace AlgWt.Iso
theorem _root_.solution (a : AlgWt L n) : a.Iso a := ⟨LinearEquiv.refl ℂ a.W, fun _ _ => rfl⟩
end AlgWt.Iso
end Formalism.L2.NG
