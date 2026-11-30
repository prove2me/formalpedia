-- Prove2me | solution 1 for UpperTheory.V.CA.coord_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:47:58.976664+00:00
-- url     : https://prove2.me/submissions/91c5df9c-a15a-4218-8356-1cb9d6ef9e7e

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_66.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DFactor
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_2d.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsOpenNormalSubgroupKillsOfGroupDetLawIsCont
import Definitions.hex_16.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UQuot
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.CA
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]
namespace UpperTheory.V.CA
theorem _root_.solution (D : GDet n A G) {B : Type} [CommRing B] (f : A →+* B) (t : ℕ × G) :
    coord (D.map f) t = f (coord D t) := by
  unfold coord
  rw [← ((d_gmap D).2.2.1 _ _).2 t.1, MonoidAlgebra.mapRingHom_single, map_one]
end UpperTheory.V.CA
