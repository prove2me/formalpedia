-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ocg_BL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:12:18.185117+00:00
-- url     : https://prove2.me/submissions/c081349c-ac12-47ce-af48-e8f43208a6b8

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
import Theorems.hex_1c.hex_6b.Thm_LateralTheory_CohomologicalPurity_ht_transport
import Theorems.hex_db.hex_e2.Thm_LateralTheory_CohomologicalPurity_sq_le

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
theorem _root_.solution : OCG_BL := by
  intro q A B _ _ φ I1 I2 J _ _ D s t hc he m i H
  have T := ht_transport q (fun j => sch.obj (oj D s I1 j).toScheme)
    (fun j => ((sysB I1 I2 D s).obj (op j)).left)
    (sch.obj (off B (I1.map φ)).toScheme) (limB φ I1 I2).left
    (fun j => (opnMap (Spec.map (t.app j)) _ _ (oinf_pre φ D s t I1 he j).le).left)
    (fun j => (conB φ I1 I2 D s t he j).left)
    (fun f => (opnMap (Spec.map (D.map f)) _ _ (oj_pre D s I1 f).le).left)
    (fun f => ((sysB I1 I2 D s).map f.op).left)
    (fun j => sch.mapIso (Scheme.Opens.isoOfLE (le_sup_left : oj D s I1 j ≤ oj D s I1 j ⊔ oj D s I2 j)).symm)
    (sch.mapIso (Scheme.Opens.isoOfLE (le_sup_left : off B (I1.map φ) ≤ off B (I1.map φ) ⊔ off B (I2.map φ))).symm)
    (fun j => sq_le _ _ _ _ _ le_sup_left le_sup_left _ _ _) (fun j k f => sq_le _ _ _ _ _ le_sup_left le_sup_left _ _ _) m i
    ⟨fun x => let ⟨j, _, y, hy⟩ := H.1 x; ⟨j, y, hy⟩, fun j y hy => let ⟨k, f, _, hk⟩ := H.2 j _ y hy; ⟨k, f, hk⟩⟩
  exact T
end LateralTheory.CohomologicalPurity
