-- Prove2me | solution 1 for GlobalTheory.DetSqrtCover.continuous_covU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:21:52.113743+00:00
-- url     : https://prove2.me/submissions/1d874406-6144-4e5c-beb8-aeeb9fb2292d

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory Matrix
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.DetSqrtCover
variable {p q : ℕ}
namespace GlobalTheory.DetSqrtCover
theorem _root_.solution (T : GrpData p q) : Continuous T.covU :=
  Continuous.subtype_mk (continuous_fst.comp T.emb.continuous) _
end GlobalTheory.DetSqrtCover
