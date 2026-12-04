-- Prove2me | solution 1 for CompanionTheory.D.Upq.BesselFunctionalConstruction.rankOne_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:02:48.869745+00:00
-- url     : https://prove2.me/submissions/befcee18-88ed-425f-bad8-9b0f5af1556a

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Mathlib
import Definitions.hex_48.hex_3c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingL2
import Definitions.hex_42.hex_16.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_FromDS
import Definitions.hex_4a.hex_1d.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_RankOne
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_35.hex_cf.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_JacquetFunctionalNormalization
import Theorems.hex_05.hex_9f.Thm_CompanionTheory_FamilyDerivativeExpansion_M1_be_rank_one
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_7a.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBH_M1
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.BesselFunctionalConstruction
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu
namespace CompanionTheory.D.Upq.BesselFunctionalConstruction
theorem _root_.solution : RankOne := by
  intro k r ε lam h H _ _ _ σ w0 Wp _ _ _ _ z u π μW μN μG νq hS
  obtain ⟨hl, hσ, hg, hok, -, hz, hT, -, hπ, hW, hN, -⟩ := hS
  obtain ⟨L, hL⟩ := CompanionTheory.FamilyDerivativeExpansion.M1.be_rank_one hok.1 hl hσ hg hok.2.1 hz hT hπ hW hN
  exact ⟨L, fun w hw v hv => (hL w hw v hv).2⟩
end CompanionTheory.D.Upq.BesselFunctionalConstruction
