-- Prove2me | solution 1 for UpperTheory.V.Hi.Frame.mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:26:57.96475+00:00
-- url     : https://prove2.me/submissions/7ca43997-480e-4c1d-a680-56bbf6f89e72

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
theorem _root_.solution (Λ : Submodule O Ω) (F : Fin m → X.Fn Ω (W.d + 1)) :
    F ∈ X.Lat m W Λ ↔ ∀ i g k, X.unt m W F i g k ∈ Λ := Iff.rfl
end UpperTheory.V.Hi.Frame
