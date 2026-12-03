-- Prove2me | solution 1 for GlobalTheory.NCyc.StrictLoc.isSepClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:29:45.559871+00:00
-- url     : https://prove2.me/submissions/eaf959c7-1b1e-445a-b7a8-3f9fe5635845

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
attribute [instance] StrictLoc.ring StrictLoc.isLocal
open GlobalTheory.NCyc.StrictLoc
variable {X : Scheme.{0}} {x : X}
namespace GlobalTheory.NCyc.StrictLoc
theorem _root_.solution (L : StrictLoc X x) : IsSepClosed (ResidueField L.A) := L.isStrictHenselisation.2.1
end GlobalTheory.NCyc.StrictLoc
