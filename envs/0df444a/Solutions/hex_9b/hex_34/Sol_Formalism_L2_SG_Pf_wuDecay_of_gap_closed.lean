-- Prove2me | solution 1 for Formalism.L2.SG.Pf.wuDecay_of_gap_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:02.664407+00:00
-- url     : https://prove2.me/submissions/0d30095c-d0b3-4ca7-badc-7442e0a95e2d

import Mathlib
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
import Definitions.hex_ca.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayClosed
import Theorems.hex_14.hex_c7.Thm_Formalism_L2_SG_Pf_besselMultOne_of_uniq
import Theorems.hex_c4.hex_10.Thm_Formalism_L2_SG_Closed_BesselNVGap_holds
import Theorems.hex_1a.hex_1c.Thm_Formalism_L2_SG_Closed_CoefWeightedLoc_holds
import Theorems.hex_f8.hex_49.Thm_Formalism_L2_SG_Closed_WlocExists_holds
import Theorems.hex_6e.hex_b5.Thm_Formalism_L2_SG_Pf_WuDec_wuDecay_of_gap
import Theorems.hex_9b.hex_2b.Thm_Formalism_L2_SG_Pf_wuDecay_of_gap
import Theorems.hex_75.hex_ae.Thm_Formalism_MainNotions_BridgeCS3dBOW_besselOfW_of_local_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.Pf.WuDec
variable [Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc] [Fact Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap] [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hDI : Formalism.FourierDecayAlt.ThreeDimData.DecInf) (hMU : PI.BesselMapUniq.BesselMapUniq)
    (hQK : Formalism.L2.SG.Pf.WFL.QuotProdK) (hHN : Formalism.L2.SG.Pf.WFL.LocHNProps) (hNU : Formalism.L2.SG.Pf.WFL.NUnimodLoc)
    (hS : LocScalarStep) (hU : LocUniqStep) : WuDecayOfGap :=
  wuDecay_of_gap Formalism.L2.SG.Closed.BesselNVGap_holds Formalism.L2.SG.Closed.CoefWeightedLoc_holds
    Formalism.L2.SG.Closed.WlocExists_holds (Formalism.MainNotions.BridgeCS3dBOW.besselOfW_of_local_decomposition hDI hMU) (besselMultOne_of_uniq hMU)
    hQK hHN hNU hS hU
end Formalism.L2.SG.Pf
