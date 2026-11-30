-- Prove2me | solution 1 for QseriesFormalization.Ch10.GeometricSectorCert.toSectorCert_reflected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:29:46.189163+00:00
-- url     : https://prove2.me/submissions/96ac0cfe-1c21-4173-a082-8fa3e7473a80

import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Mathlib.Tactic
import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace GeometricSectorCert
theorem _root_.solution {x : PhiInt}
    (c : GeometricSectorCert x) :
    c.reflected.toSectorCert = reflectedSectorCert x c.toSectorCert := by
  change
    ({ δ := ((-c.lift - 1 : Int) : ZMod 3) } :
      SectorCert (PhiInt.star x)) =
    ({ δ := -(c.lift : ZMod 3) - 1 } :
      SectorCert (PhiInt.star x))
  rw [SectorCert.mk.injEq]
  push_cast
  ring
end GeometricSectorCert
end QseriesFormalization.Ch10
