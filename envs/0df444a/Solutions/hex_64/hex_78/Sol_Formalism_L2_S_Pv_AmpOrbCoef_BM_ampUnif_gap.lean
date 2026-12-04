-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpOrbCoef.BM.ampUnif_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:31:30.181203+00:00
-- url     : https://prove2.me/submissions/74549a02-d319-453d-b200-b4ea3264f1b2

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_b0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpOrbCoef
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_27.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Definitions.hex_0b.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalBetaInf
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Theorems.hex_1c.hex_89.Thm_Formalism_L2_SG_AmpOrbPf_BM_ampOrb0
import Theorems.hex_2b.hex_1d.Thm_Formalism_L2_S_Pv_AmpOrbCoef_BM_ampOrbCoefDD_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_e7.Thm_Formalism_L2_SG_AmpOrbClosed_ampOrb0
import Theorems.hex_11.hex_75.Thm_Formalism_L2_S_Pv_AmpFinal_ampUnif_of_parts
import Theorems.hex_ae.hex_ea.Thm_Formalism_L2_S_Pv_AmpOrbCoef_ampOrbCoefDD_of
import Theorems.hex_c9.hex_85.Thm_Formalism_MainNotions_S_Pv_BetaCut_betaInfCoef_ne_zero
import Theorems.hex_ef.hex_be.Thm_Formalism_MainNotions_S_Pv_LemmaJ_ampNZ_of_parts
import Theorems.hex_ba.hex_e8.Thm_Formalism_MainNotions_S_Pv_LemmaJ_relAtPt_holds
import Theorems.hex_d4.hex_1a.Thm_Formalism_MainNotions_S_Pv_LemmaJ_rootHaar_holds
import Theorems.hex_12.hex_9e.Thm_Formalism_MainNotions_S_Pv_LemmaJ_rootJac_holds
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_a0.hex_65.Thm_P2M_Formalism_MainNotions_S_Pv_LemmaJ_exists_orbQuot__9166c5fefa2c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.dupNamespace false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpOrbCoef Formalism.L2.S.Pv.AmpOrbCoef.BM
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.AmpOrbPf Formalism.L2.S.Pv.AmpOrbCoef
namespace Formalism.L2.S.Pv.AmpOrbCoef.BM
theorem _root_.solution (hJ : CompanionTheory.Lime.BM.UniqGap) (hKD : Formalism.MainNotions.S.Pv.AmpDD.KDense) : Formalism.MainNotions.S.Pv.LemmaJ.AmpUnif :=
  Formalism.L2.S.Pv.AmpFinal.ampUnif_of_parts (fun Cg cb Cu cT CT C0 => ⟨0, 1000, fun C' Cl _ hCl D large₂ =>
            Formalism.L2.SG.AmpOrbPf.BM.ampOrb0 hJ hKD D large₂ C' Cl Cg cb Cu cT CT C0 hCl⟩)
    Formalism.MainNotions.S.Pv.LemmaJ.rootJac_holds Formalism.MainNotions.S.Pv.LemmaJ.rootHaar_holds Formalism.MainNotions.S.Pv.LemmaJ.exists_orbQuot₂
    Formalism.MainNotions.S.Pv.LemmaJ.relAtPt_holds
    (Formalism.MainNotions.S.Pv.LemmaJ.ampNZ_of_parts (ampOrbCoefDD_of hJ) Formalism.MainNotions.S.Pv.BetaCut.betaInfCoef_ne_zero)
end Formalism.L2.S.Pv.AmpOrbCoef.BM
