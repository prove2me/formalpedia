-- Prove2me | solution 1 for CompanionTheory.HU.volSigIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:12.569647+00:00
-- url     : https://prove2.me/submissions/3ee73c04-f23b-4415-895a-ee52deb49def

import Mathlib
import Definitions.hex_82.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfIndependence
import Definitions.hex_2f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicQuotientVolumeEqOfSignatureRankIndep
import Definitions.hex_60.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatio
import Definitions.hex_d1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryVolumeEqRankMassAllSignatures
import Definitions.hex_f6.hex_4c.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
import Theorems.hex_52.hex_43.Thm_CompanionTheory_HU_hU_of
import Theorems.hex_ed.hex_df.Thm_CompanionTheory_HU_volSigIndep_of_hU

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
theorem _root_.solution (h : SiegelOneAll) (D : D7) : VolSigIndep D := volSigIndep_of_hU (hU_of h) D
end CompanionTheory.HU
