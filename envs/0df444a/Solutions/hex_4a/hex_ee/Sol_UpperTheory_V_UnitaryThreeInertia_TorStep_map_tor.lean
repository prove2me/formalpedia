-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.map_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:22.001721+00:00
-- url     : https://prove2.me/submissions/7d56dd7a-c35d-4eab-bbc2-45514d78b5ce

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
variable {R : Type} [CommRing R]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) (t : Rˣ) :
    GeneralLinearGroup.map f (tor R t) = tor S (Units.map f.toMonoidHom t) := by
  apply Units.ext
  ext a b
  show f ((tor R t).val a b) = _
  rw [tor_val, tor_val, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [← map_zpow]; rfl
  · exact map_zero f
end UpperTheory.V.UnitaryThreeInertia.TorStep
