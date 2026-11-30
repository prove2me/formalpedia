-- Prove2me | solution 1 for QseriesFormalization.Ch10.GeometricSectorCert.lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:29.531647+00:00
-- url     : https://prove2.me/submissions/53ed4116-5580-463d-b1d2-dda70d0359da

import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Mathlib.Tactic
import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Theorems.hex_af.hex_e3.Thm_QseriesFormalization_Ch10_epsZPowMul_add
import Theorems.hex_de.hex_02.Thm_QseriesFormalization_Ch10_epsZPowMul_opposite_of_ne_zero
import Theorems.hex_8c.hex_2a.Thm_QseriesFormalization_Ch10_sameWindowSign_not_opposite


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace GeometricSectorCert
theorem _root_.solution {x : PhiInt}
    (c d : GeometricSectorCert x) : c.lift = d.lift := by
  by_contra hne
  have hdiff : c.lift - d.lift ≠ 0 := sub_ne_zero.mpr hne
  have hop := epsZPowMul_opposite_of_ne_zero hdiff c.normalized
  have heq :
      epsZPowMul (c.lift - d.lift) (epsZPowMul (-c.lift) x) =
        epsZPowMul (-d.lift) x := by
    rw [← epsZPowMul_add]
    congr 1
    ring
  rw [heq] at hop
  exact sameWindowSign_not_opposite d.normalized hop
end GeometricSectorCert
end QseriesFormalization.Ch10
