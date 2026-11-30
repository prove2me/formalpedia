-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovR.covolR_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:34:11.846565+00:00
-- url     : https://prove2.me/submissions/6a103e4c-df23-4f8b-b17e-3ab8b2f502f7

import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Definitions.hex_38.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovR
import Theorems.hex_90.hex_82.Thm_Formalism_L2_S_S7_ZsCovR_mass_nonneg
import Theorems.hex_61.hex_ec.Thm_Formalism_L2_S_S7_IwasawaCovolume_volgU_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovR
open NumberField Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.IwasawaCovolume
namespace Formalism.L2.S.S7.ZsCovR
theorem _root_.solution (X : CData) : 0 ≤ covolR X :=
  mul_nonneg (pow_nonneg (volgU_pos _).le _) (mass_nonneg _ _)
end Formalism.L2.S.S7.ZsCovR
