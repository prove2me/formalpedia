-- Prove2me | solution 1 for QseriesFormalization.Ch10.GeometricSectorCert.reflected_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:27:43.816727+00:00
-- url     : https://prove2.me/submissions/358bce42-6fe4-4f4c-8ff4-c51982877658

import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Mathlib.Tactic
import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace GeometricSectorCert
theorem _root_.solution {x : PhiInt}
    (c : GeometricSectorCert x) : c.reflected.lift = -c.lift - 1 := rfl
end GeometricSectorCert
end QseriesFormalization.Ch10
