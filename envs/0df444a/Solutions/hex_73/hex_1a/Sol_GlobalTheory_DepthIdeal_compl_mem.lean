-- Prove2me | solution 1 for GlobalTheory.DepthIdeal.compl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:59:06.018575+00:00
-- url     : https://prove2.me/submissions/91783af0-ab8e-4cbe-bf12-dfa6157b596b

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsValuationOneElementAtGridPlaces
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdVLeOfLoc
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsClearingIntegersPrincipalDatumHost
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
import Definitions.hex_0d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdealMembershipOffModulus
import Theorems.hex_8f.hex_1f.Thm_GlobalTheory_DepthIdeal_exists_idem
import Theorems.hex_62.hex_a0.Thm_GlobalTheory_DepthIdeal_exists_modul_conj
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_61.hex_3e.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_gen_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a2.hex_86.Thm_Formalism_IndefR_Fin_cA_mul_incA
import Theorems.hex_b0.hex_33.Thm_Formalism_IndefR_Fin_cF_int
import Theorems.hex_00.hex_fa.Thm_Formalism_IndefR_Fin_finPart_cA
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_f6.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_gen_mem
import Theorems.hex_87.hex_66.Thm_Formalism_L2_Ker_exists_idem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_27.hex_5f.Thm_GlobalTheory_AdLat_RootNear_exists_idem
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_AdjointPair_finPart_cA
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_3d.hex_52.Thm_GlobalTheory_FinPlLoc_ePl_int
import Theorems.hex_45.hex_1c.Thm_GlobalTheory_FinPl_FrameLat_finPart_cA
import Theorems.hex_35.hex_92.Thm_GlobalTheory_FinPl_HalfInd_exists_idem
import Theorems.hex_4a.hex_d3.Thm_GlobalTheory_IdVGen_incA_mul_tmul
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_10.hex_69.Thm_GlobalTheory_LocWCompare_finPart_cA
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_MovedIdem_finPart_cA
import Theorems.hex_cf.hex_c7.Thm_GlobalTheory_OddRank_exists_idem
import Theorems.hex_ec.hex_c2.Thm_GlobalTheory_PlaceIdem_finPart_cA
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_5b.hex_b5.Thm_GlobalTheory_SeeSaw_IdVMul_gen_mem
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_SeeSaw_IdVMul_incA_mul_tmul
import Theorems.hex_a1.hex_d8.Thm_GlobalTheory_SeeSaw_IdVMul_mul_mem_idV
import Theorems.hex_5f.hex_ab.Thm_GlobalTheory_SplitCharCond_exists_idem
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_SplitDualLat_finPart_cA
import Theorems.hex_e1.hex_8a.Thm_GlobalTheory_SplitHalf_exists_idem
import Theorems.hex_e6.hex_ad.Thm_GlobalTheory_SplitHeckeLabel_finPart_cA
import Theorems.hex_a4.hex_a2.Thm_GlobalTheory_SplitHomLattice_finPart_cA
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_StdFrames_exists_idem
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_cb.hex_9b.Thm_GlobalTheory_VacInert_finPart_cA
import Theorems.hex_2b.hex_f1.Thm_GlobalTheory_VacuumCharacter_finPart_cA
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.DepthIdeal
open GlobalTheory.SeeSaw (FI idV dI)
open GlobalTheory.FinPlLoc (idem)
open Formalism.IndefR.Fin
variable {D : D7}
variable {T : Type} {L : LevCh D T}
namespace GlobalTheory.DepthIdeal
theorem _root_.solution (P : Places L) (sc : Consts) {v : GlobalTheory.FinPl.Pl D} (hv : v ∈ P.S0) {e : AE D} (he : IsIdemSum e P.W0)
    (𝔞 : FI D) {s : AE D} (hs : s ∈ idV (𝔞 * ((P.modul sc : Ideal (𝓞 D.host.E)) : FI D)⁻¹) v) :
    (1 - e) * idem D (· = v) * s ∈ idV 𝔞 v := by
  obtain ⟨f, hf, hfe⟩ := exists_idem P hv he
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_modul_conj P sc hv
  have hy0 : y ≠ 0 := fun h => hy (h ▸ zero_mem _)
  have hx0 : (x : D.host.E) ≠ 0 := by
    intro h
    apply hy0
    apply FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E
    rw [map_zero]
    change (y : D.host.E) = 0
    rw [hxy, h, star_zero]
  have hm0 : ((P.modul sc : Ideal (𝓞 D.host.E)) : FI D) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 (P.modul_ne_bot sc)
  have h1 : idem D (· = v) * incA D x ∈ idV ((P.modul sc : Ideal (𝓞 D.host.E)) : FI D) v := by
    unfold idem
    rw [mul_comm, GlobalTheory.SeeSaw.IdVMul.incA_mul_tmul, mul_one]
    refine GlobalTheory.SeeSaw.IdVMul.gen_mem (GlobalTheory.FinPlLoc.ePl_int _) (fun w hw => ?_)
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨x, hx, rfl⟩)
    rw [GlobalTheory.FinPlLoc.evalV_ePl, if_neg hw]
  have h2 := GlobalTheory.SeeSaw.IdVMul.mul_mem_idV h1 hs
  rw [mul_left_comm, mul_inv_cancel₀ hm0, mul_one] at h2
  have hint : finPart D (cA D f * incA D (x : D.host.E)⁻¹) ∈ intAE D := by
    have h3 : finPart D (f * incA D (y : D.host.E)⁻¹) ∈ intAE D := not_not.1 (mt (hf.2 y hy0).2 hy)
    have h4 := cF_int h3
    rwa [← finPart_cA, cA_mul_incA, hxy, star_inv₀, star_star] at h4
  have h5 : cA D f * incA D (x : D.host.E)⁻¹ ∈ idV (1 : FI D) v := by
    refine (GlobalTheory.SeeSaw.idV_one_eq_intAt D v _).2 ⟨?_, hint⟩
    rw [← hfe]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (GlobalTheory.FinPlLoc.idem_mem_idAt _))
  have h6 := GlobalTheory.SeeSaw.IdVMul.mul_mem_idV h5 h2
  rw [one_mul, ← hfe] at h6
  have e1 : incA D (x : D.host.E)⁻¹ * incA D x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have e2 := GlobalTheory.FinPlLoc.idem_mul_self (D := D) (· = v)
  have e3 : (1 - e) * idem D (· = v) * incA D (x : D.host.E)⁻¹ * (idem D (· = v) * incA D x * s) =
      (1 - e) * idem D (· = v) * s := by
    calc _ = (1 - e) * (idem D (· = v) * idem D (· = v)) * (incA D (x : D.host.E)⁻¹ * incA D x) * s := by ring
      _ = _ := by rw [e1, e2, mul_one]
  rwa [e3] at h6
end GlobalTheory.DepthIdeal
