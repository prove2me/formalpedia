-- Prove2me | solution 1 for UpperTheory.V.QbarInst.charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:38:18.194676+00:00
-- url     : https://prove2.me/submissions/45ad875f-0bd5-485d-aaa3-feb1ec22a553

import Mathlib
import Definitions.hex_7b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_QbarInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.QbarInst
namespace UpperTheory.V.QbarInst
theorem _root_.solution : CharZero (AlgebraicClosure ℚ) := inferInstance
end UpperTheory.V.QbarInst
