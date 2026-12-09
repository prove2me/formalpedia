-- Prove2me | solution 1 for CompanionTheory.HU.hU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:41:31.887413+00:00
-- url     : https://prove2.me/submissions/3eafadd8-6d19-469b-8104-287e1bb04ae9

import Mathlib
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Definitions.hex_2f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicQuotientVolumeEqOfSignatureRankIndep
import Definitions.hex_60.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatio
import Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignatures
import Definitions.hex_f6.hex_4c.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_VolRatioFromSecondClause_volumeRatio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.HU
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace CompanionTheory.HU
theorem _root_.solution (h : SiegelOneAll) (D : D7) : RT.MassRatioUnderVolume D := GlobalTheory.VolRatioFromSecondClause.volumeRatio h D
end CompanionTheory.HU
