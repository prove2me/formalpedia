-- Prove2me | solution 3 for GlobalTheory.GenMass.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:26:40.540506+00:00
-- url     : https://prove2.me/submissions/9c8b1f2e-45e2-4e06-baf4-a62b64a834a9

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_31.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentChangedRationalFramesOfUnitrian
import Theorems.hex_7c.hex_ac.Thm_Formalism_L2_SG_Pf_LocModel_plF_nonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GenMass
open Formalism.MainNotions.S.Loc
variable {D : D7}
theorem _root_.solution (D : D7) : Nonempty (PlF D) := by
  first
  | exact (Formalism.L2.SG.Pf.LocModel.plF_nonempty D)
  | (intros; exact (Formalism.L2.SG.Pf.LocModel.plF_nonempty D))
  | (apply Formalism.L2.SG.Pf.LocModel.plF_nonempty <;> first | assumption | infer_instance)
