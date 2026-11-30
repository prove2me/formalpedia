-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.tor_chr_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:20.69806+00:00
-- url     : https://prove2.me/submissions/7f2602c4-b497-48e7-877c-1f663c7db4a1

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution {O D : Type} [CommRing O] [Group D] (Ψ : D →* Oˣ) (A : Type) [CommRing A] [Algebra O A]
    (g : D) : (tor A (chr Ψ A g)).val = diagonal fun a => algebraMap O A (psi Ψ a g) := by
  rw [tor_val]
  congr 1
  funext a
  show (((Units.map (algebraMap O A).toMonoidHom (Ψ g)) ^ wt1 a : Aˣ) : A) = _
  rw [← map_zpow]
  rfl
end UpperTheory.V.UnitaryThreeInertia.TorStep
