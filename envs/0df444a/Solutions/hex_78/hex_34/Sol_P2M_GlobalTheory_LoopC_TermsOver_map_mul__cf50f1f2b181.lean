-- Prove2me | solution 1 for P2M_GlobalTheory_LoopC_TermsOver_map_mul__cf50f1f2b181
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:17:21.807995+00:00
-- url     : https://prove2.me/submissions/eea1e9b3-acdb-4b04-86d7-20fa4ee020c5

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSqStatement
import Definitions.hex_00.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBoundStatement
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSqStatement
import Definitions.hex_f9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.TermsOver
variable {E : Type} [Field E] {n : ℕ}
namespace GlobalTheory.LoopC.TermsOver
theorem _root_.solution (A B : Matrix (Fin n) (Fin n) (𝓞 E)) :
    (A * B).map (fun x => (x : E)) = A.map (fun x => (x : E)) * B.map (fun x => (x : E)) := by
  exact Matrix.map_mul (f := algebraMap (𝓞 E) E)
end GlobalTheory.LoopC.TermsOver
