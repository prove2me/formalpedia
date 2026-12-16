-- Prove2me | solution 1 for GlobalTheory.ChartBir.stalkMap_birational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:23:32.151578+00:00
-- url     : https://prove2.me/submissions/d87ceee0-52ed-4f27-944b-f8653fe7c781

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleOfDensePart
import Definitions.hex_0a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericStalkPointInInteriorStatement
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkMapInjectiveBirational
import Theorems.hex_50.hex_c2.Thm_GlobalTheory_ChartBir_isIso_stalkMap_j
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_43.Thm_GlobalTheory_ArcPointDescent_exists_frac
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_PsiAbelian_exists_frac
import Theorems.hex_ba.hex_43.Thm_GlobalTheory_PushInv_exists_frac
import Theorems.hex_05.hex_11.Thm_GlobalTheory_PushInv_gs_specializes
import Theorems.hex_8a.hex_0d.Thm_GlobalTheory_PushInv_stalkSpecializes_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_9e.Thm_GlobalTheory_T_generic_stalk_point_in_interior
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_32.Thm_GlobalTheory_VolFin_exists_frac
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_82.hex_b2.Thm_GlobalTheory_ZJ_TestNorm_exists_frac
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c7.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_H1_LocalResidues_exists_frac
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ChartBir
namespace GlobalTheory.ChartBir
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (X Z : GMod Xo c) (π : Z.X ⟶ X.X), Z.j ≫ π = X.j → π ≫ X.s = Z.s →
    ∀ z : Z.X, Function.Injective (π.stalkMap z).hom ∧ ∀ b : Z.X.presheaf.stalk z, ∃ a s : X.X.presheaf.stalk (π z),
      (π.stalkMap z).hom s ≠ 0 ∧ (π.stalkMap z).hom s * b = (π.stalkMap z).hom a := by
  intro E _ _ _ H D l Xo c X Z π hj _ z
  obtain ⟨hBd, -⟩ := Z.normal z
  obtain ⟨hAd, -⟩ := X.normal (π z)
  let p0 : PrimeSpectrum (Z.X.presheaf.stalk z) := ⟨⊥, Ideal.bot_prime⟩
  obtain ⟨w, hw⟩ := GlobalTheory.T.generic_stalk_point_in_interior E H D l Xo c Z z p0 rfl
  have hy : Z.j w ⤳ z := by
    have hm : Z.X.fromSpecStalk z p0 ∈ Set.range (Z.X.fromSpecStalk z) := ⟨p0, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hm
    rw [hw]; exact hm

  have hg : IsIso (π.stalkMap (Z.j w)) := by
    have h1 : IsIso ((Z.j ≫ π).stalkMap w) := by rw [hj]; exact isIso_stalkMap_j X w
    rw [Scheme.Hom.stalkMap_comp] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (isIso_stalkMap_j Z w) h1
  have hgb := (ConcreteCategory.isIso_iff_bijective (π.stalkMap (Z.j w))).1 hg
  have hπy : π (Z.j w) ⤳ π z := hy.map π.continuous

  have sq : ∀ a : X.X.presheaf.stalk (π z), (Z.X.presheaf.stalkSpecializes hy).hom ((π.stalkMap z).hom a) =
      (π.stalkMap (Z.j w)).hom ((X.X.presheaf.stalkSpecializes hπy).hom a) := fun a =>
    (Scheme.Hom.stalkSpecializes_stalkMap_apply π (Z.j w) z hy a).symm
  have hσ := GlobalTheory.PushInv.stalkSpecializes_injective (X := Z.X) hy
  have hτ := GlobalTheory.PushInv.stalkSpecializes_injective (X := X.X) hπy
  have hinj : Function.Injective (π.stalkMap z).hom := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => hτ ?_
    rw [map_zero]
    apply hgb.1
    rw [← sq, ha, map_zero, map_zero]
  refine ⟨hinj, fun b => ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X.X) (U := ⊤) (x := π z) trivial
  have hyU : π (Z.j w) ∈ U := hπy.mem_open U.2 hxU
  obtain ⟨κ, hκ⟩ := hgb.2 ((Z.X.presheaf.stalkSpecializes hy).hom b)
  obtain ⟨r, t, ht, e⟩ := GlobalTheory.PushInv.exists_frac hU hyU κ
  have er := GlobalTheory.PushInv.gs_specializes (𝟙 X.X) hπy U hxU r
  have et := GlobalTheory.PushInv.gs_specializes (𝟙 X.X) hπy U hxU t
  refine ⟨gs (𝟙 X.X) (π z) U r, gs (𝟙 X.X) (π z) U t, fun h0 => ?_, hσ ?_⟩
  · have h0' := hinj (h0.trans (map_zero _).symm)
    rw [h0', map_zero] at et
    rw [← et] at ht
    exact not_isUnit_zero ht
  · rw [map_mul, sq, sq, et, er, ← e, map_mul, hκ, mul_comm]
end GlobalTheory.ChartBir
