-- Prove2me | solution 1 for Formalism.L2.SG.Closed.VolumesFromSW_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:46.873062+00:00
-- url     : https://prove2.me/submissions/bc92a1ab-4082-4a64-b870-c493acbd9c78

import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_3d.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolSemiDirect
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_ae.hex_3d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolumeUnipotentOne
import Definitions.hex_2d.hex_62.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolStabSW
import Definitions.hex_a0.hex_5e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SupportDatum
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_71.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeNormalizedOne
import Theorems.hex_96.hex_59.Thm_volume_stabilizer_from_siegel_weil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution (hS0 : PI.VolFromSW.VolumeDegenerateFromSiegelWeil) : Formalism.L2.SG.Volumes.VolumesFromSW := by
  have hS := volume_stabilizer_from_siegel_weil
  unfold PI.VolFromSW.VolStabFromSW at hS
  unfold PI.VolFromSW.VolumeDegenerateFromSiegelWeil at hS0
  unfold Formalism.L2.SG.Volumes.VolumesFromSW
  unfold Formalism.MainNotions.UnusedSlot34.ForAllCM at *
  intros
  beta_reduce
  intro h1 h2
  constructor
  · apply hS <;> assumption
  · apply hS0 <;> assumption
end Formalism.L2.SG.Closed
