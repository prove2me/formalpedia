-- Prove2me | solution 1 for GlobalTheory.KZ.Germ.isOpen_Hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:25.114937+00:00
-- url     : https://prove2.me/submissions/aa297882-c91e-473d-ae57-f7ffe1ab428f

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLawsStatement
import Definitions.hex_3a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Germ
namespace GlobalTheory.KZ.Germ
theorem _root_.solution : IsOpen Hs := isOpen_lt continuous_const Complex.continuous_im
end GlobalTheory.KZ.Germ
