-- Prove2me | solution 1 for UpperTheory.V.QbarInst.algClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:36:12.771978+00:00
-- url     : https://prove2.me/submissions/d3227a02-7f82-4ea7-bb19-e540817fd745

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
theorem _root_.solution : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
end UpperTheory.V.QbarInst
