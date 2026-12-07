-- Prove2me | solution 1 for GlobalTheory.FlatRow.EigLocal.eigBasis_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:57.905804+00:00
-- url     : https://prove2.me/submissions/233d95ff-cd58-4dc1-af7e-7d6f0defd405

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrime
import Theorems.hex_0e.hex_4a.Thm_GlobalTheory_FlatRow_EigLocal_eq_zero_of_loc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_96.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eq_of_loc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
open GlobalTheory GlobalTheory.FlatRow GlobalTheory.FlatRow.EigLocal
open GlobalTheory.Serre
namespace GlobalTheory.FlatRow.EigLocal
theorem _root_.solution {R O M : Type} [CommRing R] [AddCommGroup M] [Module R M] [SMul O M] (χ : O → R) {m : ℕ}
    (u : Fin m → M)
    (loc : ∀ (p : Ideal R) [p.IsPrime], ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module (Localization.AtPrime p) M')
      (_ : SMul O M') (ρ : M →ₛₗ[algebraMap R (Localization.AtPrime p)] M'),
      (∀ (x : O) w, ρ (x • w) = x • ρ w) ∧ (∀ w, ρ w = 0 → ∃ q ∉ p, q • w = 0) ∧
      (∀ i (x : O), x • ρ (u i) = algebraMap R (Localization.AtPrime p) (χ x) • ρ (u i)) ∧
      ∀ w : M', (∀ x : O, x • w = algebraMap R (Localization.AtPrime p) (χ x) • w) →
        ∃! c : Fin m → Localization.AtPrime p, w = ∑ i, c i • ρ (u i)) :
    (∀ i (x : O), x • u i = χ x • u i) ∧
      ∀ w : M, (∀ x : O, x • w = χ x • w) → ∃! c : Fin m → R, w = ∑ i, c i • u i := by
  refine ⟨fun i x => sub_eq_zero.1 (eq_zero_of_loc (R := R) fun p _ => ?_), fun w hw => ?_⟩
  · obtain ⟨M', _, _, _, ρ, h₁, h₂, h₃, -⟩ := loc p
    exact h₂ _ (by rw [map_sub, h₁, h₃, map_smulₛₗ, sub_self])
  have ex : w ∈ Submodule.span R (Set.range u) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine eq_zero_of_loc (R := R) fun p _ => ?_
    obtain ⟨M', _, _, _, ρ, h₁, h₂, -, h₄⟩ := loc p
    obtain ⟨c, hc, -⟩ := h₄ (ρ w) fun x => by rw [← h₁, hw, map_smulₛₗ]
    obtain ⟨⟨q, hq⟩, hqi⟩ := IsLocalization.exist_integer_multiples p.primeCompl (Finset.univ : Finset (Fin m)) c
    choose b hb using fun i => hqi i (Finset.mem_univ _)
    obtain ⟨r, hr, e⟩ := h₂ (q • w - ∑ i, b i • u i) (by
      rw [map_sub, map_smulₛₗ, hc, map_sum, Finset.smul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, hb, smul_smul, Algebra.smul_def])
    refine ⟨r * q, p.primeCompl.mul_mem hr hq, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul, sub_eq_zero.1 ((smul_sub _ _ _).symm.trans e)]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 ex
  refine ⟨c, hc.symm, fun c' hc' => funext fun i => Chart.eq_of_loc fun p _ => ?_⟩
  obtain ⟨M', _, _, _, ρ, h₁, -, -, h₄⟩ := loc p
  have k : ∀ c : Fin m → R, w = ∑ i, c i • u i →
      ρ w = ∑ i, algebraMap R (Localization.AtPrime p) (c i) • ρ (u i) := fun c e => by
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smulₛₗ _ _ _
  exact congrFun ((h₄ (ρ w) fun x => by rw [← h₁, hw, map_smulₛₗ]).unique (k _ hc') (k _ hc.symm)) i
end GlobalTheory.FlatRow.EigLocal
