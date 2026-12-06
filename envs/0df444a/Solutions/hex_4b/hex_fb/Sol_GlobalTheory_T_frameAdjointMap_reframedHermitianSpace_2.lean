-- Prove2me | solution 2 for GlobalTheory.T.frameAdjointMap_reframedHermitianSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:45.592912+00:00
-- url     : https://prove2.me/submissions/058b64d1-794a-419a-a1e0-730d06f88f7a

import Mathlib
import Definitions.hex_49.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpace
import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpaceStatement
import Theorems.hex_93.hex_81.Thm_GlobalTheory_AdSpan_ReVec_FrMap_frMapAdj_reS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (x : WO (reS S b) T), frMapAdj (reS S b) T (frPinvGL S b * βS) βT x = frMapAdj S T βS βT (reW S T b x) := by
  first | exact @GlobalTheory.AdSpan.ReVec.FrMap.frMapAdj_reS | exact GlobalTheory.AdSpan.ReVec.FrMap.frMapAdj_reS | (intros; apply GlobalTheory.AdSpan.ReVec.FrMap.frMapAdj_reS <;> assumption)
end _root_.GlobalTheory.T
