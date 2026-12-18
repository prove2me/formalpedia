-- Prove2me | solution 1 for GlobalTheory.RowChain.all_downFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:22:36.337298+00:00
-- url     : https://prove2.me/submissions/226cb6f2-c10c-485e-99d2-b25843af2c67

import Mathlib
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_b7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainDownEqLiftAlongPath
import Definitions.hex_52.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneLessEqTopBesselLevelPeriod
import Definitions.hex_41.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalVectorsRowAndColumnPaths
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_c2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunctionFockVectorRightwardArrow
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrorExponentStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_99.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColconSplitFamAppend
import Definitions.hex_4c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTOppTens
import Definitions.hex_cb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevJGridSuccIndep
import Definitions.hex_1a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIteratedInvariantIntegralLinearAndCongr
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IterationAndLinearityCuspidal
import Theorems.hex_1e.hex_bd.Thm_GlobalTheory_RowChain_all_append
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_fa.hex_9e.Thm_Formalism_G0_AllButLESmithP_down
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_ad.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_down
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_a6.hex_5f.Thm_GlobalTheory_SeeSaw_TupModel_down
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_fc.hex_7e.Thm_GlobalTheory_Square_IsAwayUnit_one
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_ec.hex_dc.Thm_GlobalTheory_UnipMean_Sc_one
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowChain
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowChain
theorem _root_.solution {S : Arrow T → Type} {P : ∀ a, S a → Prop} (t : T) (i : ℕ) :
    ∀ n (f : ∀ j : Fin n, S (.down t i j)), (∀ j, P _ (f j)) → Path.Fam.All P (downFam t i n f)
  | 0, _, _ => trivial
  | n + 1, f, h => all_append (p := Path.one (.down t i n)) (d := ((), f (Fin.last n))) ⟨trivial, h (Fin.last n)⟩ _ _
      (solution t i n _ fun j => h j.castSucc)
end GlobalTheory.RowChain
