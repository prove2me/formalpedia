-- Prove2me | solution 1 for LateralTheory.E.LocSecPfA.locSecA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:24.3584+00:00
-- url     : https://prove2.me/submissions/53497edb-23f4-4f1a-bbd4-16a82c1ae045

import Definitions.hex_20.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPf
import Definitions.hex_db.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfA
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LocSecPfA
theorem _root_.solution : LateralTheory.E.LocSecPf.LocSecA := fun R _ X F n => ⟨transIso R (isoQ R X) n⟩
end LateralTheory.E.LocSecPfA
