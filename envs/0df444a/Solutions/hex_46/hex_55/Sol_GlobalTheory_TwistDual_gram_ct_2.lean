-- Prove2me | solution 2 for GlobalTheory.TwistDual.gram_ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:28:43.192571+00:00
-- url     : https://prove2.me/submissions/809445e9-fd4d-4be4-8b2c-a01eefb81fa7

import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_ed.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FromColsMulVecEqZero
import Definitions.hex_43.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbedding
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistDual
variable {D : D7}
namespace GlobalTheory.TwistDual
theorem _root_.solution (V : HSp D) : V.gramᴴ = V.gram := by
  funext i j
  exact V.herm.eq (V.frame j) (V.frame i)
end GlobalTheory.TwistDual
