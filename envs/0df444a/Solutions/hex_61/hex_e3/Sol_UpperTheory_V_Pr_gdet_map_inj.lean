-- Prove2me | solution 1 for UpperTheory.V.Pr.gdet_map_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:21:14.340132+00:00
-- url     : https://prove2.me/submissions/9928ef1c-0f2b-4292-91a3-6e9003655982

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_54.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PhiMaps
import Theorems.hex_6f.hex_16.Thm_UpperTheory_V_CA_d_gext
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr
namespace UpperTheory.V.Pr
theorem _root_.solution {n : ℕ} {A B G : Type} [CommRing A] [CommRing B] [Group G] (f : A →+* B)
    (hf : Function.Injective f) {D D' : GDet n A G} (h : D.map f = D'.map f) : D = D' := by
  refine d_gext D D' fun g i _ _ => hf ?_
  rw [← ((d_gmap D).2.2.1 f _).2 i, ← ((d_gmap D').2.2.1 f _).2 i, h]
end UpperTheory.V.Pr
