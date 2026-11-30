-- Prove2me | solution 1 for UpperTheory.V.Hi.Frame.ctrl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:40:04.269973+00:00
-- url     : https://prove2.me/submissions/afffc82b-c8b1-4c40-8602-14014c071950

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.Hi.Frame
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {Ω : Type} [Field Ω]
  {O : Type} [CommRing O] [IsLocalRing O] [Algebra O Ω] (m : ℕ) (W : WtRep X.I O Ω)
namespace UpperTheory.V.Hi.Frame
theorem _root_.solution (F : Fin m → X.Fn Ω (W.d + 1)) (g : Ga × Gp) (i : Fin m) :
    X.ctrl m W F g i = X.unt m W F i g 0 := rfl
end UpperTheory.V.Hi.Frame
