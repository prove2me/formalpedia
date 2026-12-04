-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.BM.wuDecay_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:54:54.245895+00:00
-- url     : https://prove2.me/submissions/a3f637fb-56de-4347-9020-e2030488aa32

import Definitions.hex_94.hex_43.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGap
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_7f.hex_71.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocalUniquenessReduction
import Theorems.hex_8a.hex_2a.Thm_Formalism_L2_SG_Pf_WuDec_BM_local_uniqueness_reduction
import Theorems.hex_c5.hex_67.Thm_Formalism_L2_SG_Pf_WuDec_BM_locDecayStep_of
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_SG_Pf_WFL_locHNProps_holds
import Theorems.hex_61.hex_b0.Thm_Formalism_L2_SG_Pf_WuDec_locDecayStep_of
import Theorems.hex_b9.hex_0c.Thm_Formalism_L2_SG_Pf_WuDec_locReprodStep_of
import Theorems.hex_2c.hex_cb.Thm_Formalism_L2_SG_Pf_WuDec_local_uniqueness_reduction
import Theorems.hex_c6.hex_b6.Thm_Formalism_L2_SG_Pf_WuDec_quotAll_of
import Theorems.hex_ec.hex_ef.Thm_Formalism_L2_SG_Pf_WuDec_wuDecayOfGap_of_steps
import Theorems.hex_0f.hex_ad.Thm_Formalism_MainNotions_BridgeCS3dBOW_besselOfW_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.Pf.WuDec.BM
open Classical Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
namespace Formalism.L2.SG.Pf.WuDec.BM
theorem _root_.solution (hM1 : CompanionTheory.Lime.BM.UniqGap) (hB : BesselNVGap) (hC : CoefWeightedLoc) (hW : WlocExists)
    (hQK : QuotProdK) (hNU : NUnimodLoc) (hS : LocScalarStep) : Formalism.L2.SG.Pf.WuDecayOfGap :=
  wuDecayOfGap_of_steps hC (quotAll_of hQK locHNProps_holds hNU)
    (locDecayStep_of hB hC hW (Formalism.MainNotions.BridgeCS3dBOW.besselOfW_gap hM1) hM1 (locReprodStep_of hS) local_uniqueness_reduction)
end Formalism.L2.SG.Pf.WuDec.BM
