-- Prove2me | solution 1 for GlobalTheory.KeyGroup.xlam_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:19:00.06361+00:00
-- url     : https://prove2.me/submissions/8be02403-d7c0-40a2-9a07-91592c222ce3

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeyGroup
variable {D : D7}
namespace GlobalTheory.KeyGroup
theorem _root_.solution {T1 T2 : D.host.E} {F1 : LFlag (VS D) D.R.rS T1} {G1 : LFlag (VS D) D.R.rS T2} {β : GV D}
    {Λ : LV D} (hΛ : ∀ x, β x ∈ Λ ↔ x ∈ Λ)
    (hX : ∀ x, β x ∈ Xsp G1 ↔ x ∈ Xsp F1) (x : (VS D).V) : β x ∈ XLam Λ G1 ↔ x ∈ XLam Λ F1 := by
  show (β x ∈ Λ ∧ β x ∈ Xsp G1) ↔ (x ∈ Λ ∧ x ∈ Xsp F1)
  exact and_congr (hΛ x) (hX x)
end GlobalTheory.KeyGroup
