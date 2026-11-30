-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ocg_AL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:12:46.293635+00:00
-- url     : https://prove2.me/submissions/bde2c657-b706-48a8-abe7-53e7ef7774d3

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
import Theorems.hex_1c.hex_6b.Thm_LateralTheory_CohomologicalPurity_ht_transport
import Theorems.hex_da.hex_42.Thm_LateralTheory_CohomologicalPurity_oj_mul_eq
import Theorems.hex_97.hex_3c.Thm_LateralTheory_CohomologicalPurity_resLE_comp_isoOpenInfPreimage_hom_naturality
import Theorems.hex_75.hex_d2.Thm_LateralTheory_CohomologicalPurity_off_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : OCG_AL := by
  intro q A B _ _ φ I1 I2 J _ _ D s t hc he m i H
  have T := ht_transport q (fun j => sch.obj (oj D s (I1 * I2) j).toScheme)
    (fun j => ((sysA I1 I2 D s).obj (op j)).left)
    (sch.obj (off B ((I1 * I2).map φ)).toScheme) (limA φ I1 I2).left
    (fun j => (opnMap (Spec.map (t.app j)) _ _ (oinf_pre φ D s t (I1 * I2) he j).le).left)
    (fun j => (conA φ I1 I2 D s t he j).left)
    (fun f => (opnMap (Spec.map (D.map f)) _ _ (oj_pre D s (I1 * I2) f).le).left)
    (fun f => ((sysA I1 I2 D s).map f.op).left)
    (fun j => sch.mapIso (isoW _ _ _ (oj_mul_eq D s I1 I2 j)))
    (sch.mapIso (isoW _ _ _ (by rw [Ideal.map_mul, off_mul])))
    (fun j => resLE_comp_isoOpenInfPreimage_hom_naturality _ _ _ _ _ _ _ _ _ _ _ _) (fun j k f => resLE_comp_isoOpenInfPreimage_hom_naturality _ _ _ _ _ _ _ _ _ _ _ _) m i
    ⟨fun x => let ⟨j, _, y, hy⟩ := H.1 x; ⟨j, y, hy⟩, fun j y hy => let ⟨k, f, _, hk⟩ := H.2 j _ y hy; ⟨k, f, hk⟩⟩
  exact T
end LateralTheory.CohomologicalPurity
