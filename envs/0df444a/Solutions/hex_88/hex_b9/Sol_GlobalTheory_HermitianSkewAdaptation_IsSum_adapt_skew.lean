-- Prove2me | solution 1 for GlobalTheory.HermitianSkewAdaptation.IsSum.adapt_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:37:24.740632+00:00
-- url     : https://prove2.me/submissions/4c591d83-9f83-40f4-b068-94f88cd5ba3f

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSuccessorCoefficients
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_HermitianSkewAdaptation_IsSum_exists_bases
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c6.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_form
import Theorems.hex_aa.hex_2b.Thm_Formalism_L2_G_Cmp_exists_bases
import Theorems.hex_23.hex_bb.Thm_Formalism_L2_G_LocGood_exists_bases
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e7.hex_33.Thm_Formalism_L2_SG_Pf_orth_map
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_fa.hex_b5.Thm_Formalism_MainNotions_G_KAat_exists_bases
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3f.hex_db.Thm_Formalism_MainNotions_LocalOrbitGerms_Meas_skew
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_f9.hex_4b.Thm_GlobalTheory_FrameCplx_cartan
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_68.hex_57.Thm_GlobalTheory_HeckeTate_IsUnimod_skew
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_55.hex_3f.Thm_GlobalTheory_LinSchur_dual
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Member_Arch_form_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_1e.hex_ef.Thm_GlobalTheory_PlaneSkew_form_map
import Theorems.hex_92.hex_d1.Thm_GlobalTheory_PlaneSkew_gram_map
import Theorems.hex_55.hex_c8.Thm_GlobalTheory_PlaneSkew_herm_map
import Theorems.hex_f1.hex_53.Thm_GlobalTheory_PlaneSkew_inj_map
import Theorems.hex_20.hex_11.Thm_GlobalTheory_PlaneSkew_orth_map
import Theorems.hex_ea.hex_0f.Thm_GlobalTheory_RealLift_QuadFock_dual
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_31.hex_42.Thm_GlobalTheory_RightRegFund_map_one
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_61.hex_b1.Thm_GlobalTheory_SW_Decay_herm_map
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_SW_HAct_skew
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c5.hex_9c.Thm_GlobalTheory_SmallDatumPure_exists_bases
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_98.hex_f8.Thm_GlobalTheory_T_exists_cartanInvolution_hyperbolicSwap_extension
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_TensHead_MinStab_map
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermitianSkewAdaptation
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (IsSplitBasis)
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.HermitianSkewAdaptation
namespace IsSum
theorem _root_.solution (hCM : IsCMExt F E σ) {B : Base F E} {n n₁ : ℕ} (hn : n = n₁ + 2) {Y : Spc F E n} {Y₁ : Spc F E n₁}
    {x₀ y₀ : Fin n → E} {ι : Matrix (Fin n) (Fin n₁) E} (h : IsSum σ Y Y₁ x₀ y₀ ι) (hyx : form σ Y.J y₀ x₀ ≠ 0) {r s r₁ s₁ : ℕ}
    (hY : Y.IsSkew σ B r s) (hY₁ : Y₁.IsSkew σ B r₁ s₁) {i₀ i₁ : ℕ} (h01 : i₀ < i₁) (h1n : i₁ < n) :
    ∃ (Y' : Spc F E n) (H : Plane E n n₁), (reS Y Y').IsSkew σ B r s ∧ H.IsAdapted σ B (reS Y Y') Y₁ i₀ i₁ := by
  subst hn
  have hτσ : ∀ (τ : E →+* ℂ) (a : E), τ (σ a) = star (τ a) := hCM.2.2.2
  obtain ⟨x, y, 𝔟, β, ⟨hxx, hyy, hxy, horth, hg, hlow, hsplit, hinj⟩, h𝔟, hβ, hβ'⟩ := h.exists_bases hCM B hyx hY.lat hY₁.bas h01 h1n
  choose θ hθ using fun w => GlobalTheory.T.exists_cartanInvolution_hyperbolicSwap_extension n₁ (Complex.I • Y.J.map (B.emb w).1) (fun i => (B.emb w).1 (x i))
    (fun i => (B.emb w).1 (y i)) (ι.map (B.emb w).1) (Y₁.θ w) (herm_map _ (hτσ _) hY.skew)
    (by rw [form_map _ (hτσ _), hxx, map_zero, mul_zero]) (by rw [form_map _ (hτσ _), hyy, map_zero, mul_zero])
    (by rw [form_map _ (hτσ _), hxy, map_one, mul_one])
    (fun u => ⟨orth_map _ (hτσ _) Y.J ι x (fun u => (horth u).1) u, orth_map _ (hτσ _) Y.J ι y (fun u => (horth u).2) u⟩)
    (inj_map _ ι hinj) (by rw [gram_map _ (hτσ _), hg]; exact hY₁.cartan w)
  exact ⟨⟨Y.J, Y.L, θ, β⟩, ⟨x, y, ι, 𝔟⟩, ⟨hY.skew, hY.sig, hY.lat, hY.dual, fun w => (hθ w).1, hβ⟩,
    ⟨rfl, hxx, hyy, hxy, horth, hg, hlow, hsplit, h𝔟, fun w => (hθ w).2, hβ'⟩⟩
end IsSum
end GlobalTheory.HermitianSkewAdaptation
