-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ocg_BR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:02.299222+00:00
-- url     : https://prove2.me/submissions/b0254e57-4486-4994-9921-3190e3bdf22d

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
import Theorems.hex_1c.hex_6b.Thm_LateralTheory_CohomologicalPurity_ht_transport
import Theorems.hex_19.hex_35.Thm_LateralTheory_CohomologicalPurity_oj_sup_eq
import Theorems.hex_11.hex_00.Thm_LateralTheory_CohomologicalPurity_sq_iso
import Theorems.hex_e3.hex_14.Thm_LateralTheory_CohomologicalPurity_off_sup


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
theorem _root_.solution : OCG_BR := by
  intro q A B _ _ φ I1 I2 J _ _ D s t hc he n i H
  have T := ht_transport q (fun j => sch.obj (oj D s I1 j ⊔ oj D s I2 j).toScheme)
    (fun j => sch.obj (oj D s (I1 ⊔ I2) j).toScheme)
    (sch.obj (off B (I1.map φ) ⊔ off B (I2.map φ)).toScheme) (sch.obj (off B ((I1 ⊔ I2).map φ)).toScheme)
    (fun j => (conB φ I1 I2 D s t he j).right)
    (fun j => (opnMap (Spec.map (t.app j)) _ _ (oinf_pre φ D s t (I1 ⊔ I2) he j).le).left)
    (fun f => ((sysB I1 I2 D s).map f.op).right)
    (fun f => (opnMap (Spec.map (D.map f)) _ _ (oj_pre D s (I1 ⊔ I2) f).le).left)
    (fun j => sch.mapIso (Scheme.isoOfEq _ (oj_sup_eq D s I1 I2 j)))
    (sch.mapIso (Scheme.isoOfEq _ (by rw [Ideal.map_sup, off_sup])))
    (fun j => sq_iso _ _ _ _ _ _ _ _ _) (fun j k f => sq_iso _ _ _ _ _ _ _ _ _) n i H
  refine ⟨fun x => ?_, fun j h y hy => ?_⟩
  · obtain ⟨j, y, hy⟩ := T.1 x
    exact ⟨j, (oinf_pre φ D s t (I1 ⊔ I2) he j).le, y, hy⟩
  · obtain ⟨k, f, hk⟩ := T.2 j y hy
    exact ⟨k, f, (oj_pre D s (I1 ⊔ I2) f).le, hk⟩
end LateralTheory.CohomologicalPurity
