-- Prove2me | solution 1 for GlobalTheory.DownLift.Sat.partner_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:37.377132+00:00
-- url     : https://prove2.me/submissions/b73504f3-d4e4-40cc-aa23-d911fa5cfa2c

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_25.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRangeRestrictEq
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_fd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormal
import Definitions.hex_b0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorAdjointIntertwinerNormalOperators
import Definitions.hex_72.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaIntertwinesMatchedOperators
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_b8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHowe
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoSidedHeckePartnerInertPrime
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlaces
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_38.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdjointComp
import Theorems.hex_2e.hex_7a.Thm_Formalism_L2_Theta_r_odd
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_25.hex_90.Thm_GlobalTheory_T_sphericalThetaCorrespondence_inertPlace_of_howe
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_T_splittingCharacters_unramified_offLevels
import Theorems.hex_1a.hex_13.Thm_GlobalTheory_T_thetaLiftGoodProjector_intertwines_matchedHecke
import Theorems.hex_96.hex_df.Thm_GlobalTheory_VacFixInert_r_odd
import Theorems.hex_38.hex_c3.Thm_GlobalTheory_VacFixInert_vacFix_of_inert
import Theorems.hex_25.hex_ef.Thm_P2M_GlobalTheory_VacFixInert_unrPl_mul_inv__1d73b65a8b8d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift GlobalTheory.Hk3 Formalism.IndefR
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.Sat
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.DownLift.Sat
theorem _root_.solution (hH : HoweUnram) (R : RealDat D A Ks) (F : Face D A) (hC : Core R F) (hS : SchurAll R) (hF : R.FullP)
    (i : Fin D.R.m) (t : T) (P : Pl D.host.E) (hG : Good R t P) (hP : Formalism.DivisionValues.conjPl P = P) (cV : List ℤ →₀ ℂ) :
    ∃ cW, MatchW R i t P cV cW := by
  have hU := GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hG
  have u1 : UnrPl P (R.toLevCh.mu t ((i : ℕ) + 1)) := hU.2 ((i : ℕ) + 1) (by omega) i.2
  have hV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have hWr : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have ht : Odd D.R.t := D.R.t_odd
  have hfix : VacFix R.ψ (R.ωP i t) P := by
    refine GlobalTheory.VacFixInert.vacFix_of_inert _ _ P (hF i t).inert ?_ ?_ hP u1 (GlobalTheory.VacFixInert.unrPl_mul_inv' u1 hU.1)
    · rw [hV, hWr]; have := ht.pos; omega
    · left; rw [hV]; exact GlobalTheory.VacFixInert.r_odd.add_odd ht
  have hc : SphCorr R.ψ (R.ωP i t) P := GlobalTheory.T.sphericalThetaCorrespondence_inertPlace_of_howe hH R.ψ _ _ _ _ _ P (hC.thP.ωP i t) hP hfix
  exact (hc.2.2 (dualC cV)).imp fun cW h => GlobalTheory.T.thetaLiftGoodProjector_intertwines_matchedHecke R F hC hS i t P hG hfix cV cW h
end GlobalTheory.DownLift.Sat
