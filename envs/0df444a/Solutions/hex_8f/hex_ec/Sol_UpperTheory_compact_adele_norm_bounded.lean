-- Prove2me | solution 1 for UpperTheory.compact_adele_norm_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:54.231594+00:00
-- url     : https://prove2.me/submissions/78b9f2a9-365a-4289-ad1a-218ad22172a0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_9b.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_CompactAdeleNormBounded
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_10.hex_2c.Thm_GlobalTheory_Mem_WildChar_one_lt_absNorm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_84.hex_c9.Thm_GlobalTheory_TateConv_absE_eq
import Theorems.hex_63.hex_65.Thm_GlobalTheory_TateConv_idl_val
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_c0.hex_1b.Thm_GroundTheory_Global_absNorm_asIdeal_pos
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_ba.hex_9c.Thm_GroundTheory_Global_finiteModule_rpow_eq
import Theorems.hex_43.hex_2f.Thm_GroundTheory_Global_mem_idealFiniteAdeles_iff_ord
import Theorems.hex_39.hex_fc.Thm_GroundTheory_Global_zetaWeight_add
import Theorems.hex_03.hex_55.Thm_GroundTheory_Global_zetaWeight_nonneg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open GroundTheory.Global GroundTheory.Global.IdeleGroup in
open scoped nonZeroDivisors in
private theorem finiteModule_le_of_mem {K : Type} [Field K] [NumberField K]
    (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : IdeleGroup K)
    (hx : (x : AdeleRing (𝓞 K) K).2 ∈ idealFiniteAdeles L) :
    finiteModule x ≤ zetaWeight 1 (countFinsupp L) := by
  have h1 : finiteModule x = finiteModule (ofFinite (IdeleGroup.toFinite K x)) := rfl
  have h2 := (mem_idealFiniteAdeles_iff_ord L (IdeleGroup.toFinite K x)).1 hx
  set y := ofFinite (IdeleGroup.toFinite K x)
  have h3 := finiteModule_rpow_eq y 1
  rw [Real.rpow_one] at h3
  rw [h1, h3]
  set n : HeightOneSpectrum (𝓞 K) →₀ ℤ := ordFinsupp K y with hn
  have h4 : n = (n - countFinsupp L) + countFinsupp L := (sub_add_cancel _ _).symm
  have hk : ∀ v, 0 ≤ (n - countFinsupp L) v := fun v => by
    have : (n - countFinsupp L) v =
      ord v y - FractionalIdeal.count K v (L : FractionalIdeal (𝓞 K)⁰ K) := rfl
    rw [this]
    exact sub_nonneg.2 (h2 v)
  rw [h4, zetaWeight_add]
  refine mul_le_of_le_one_left (zetaWeight_nonneg _ _) ?_
  refine Finset.prod_le_one (fun v _ => (Real.rpow_pos_of_pos (absNorm_asIdeal_pos v) _).le) fun v _ => ?_
  refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
  · exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  · have : (0 : ℝ) ≤ (((n - countFinsupp L) v : ℤ) : ℝ) := by exact_mod_cast hk v
    linarith
open GroundTheory.Global GroundTheory.Global.IdeleGroup in
private theorem ideleModule_bdd {K : Type} [Field K] [NumberField K]
    {C : Set (AdeleRing (𝓞 K) K)} (hC : IsCompact C) :
    ∃ c : ℝ, ∀ x : IdeleGroup K, (x : AdeleRing (𝓞 K) K) ∈ C → (ideleModule K x : ℝ) ≤ c := by
  have hs : Continuous fun y : AdeleRing (𝓞 K) K => (y.2 : FiniteAdeleRing (𝓞 K) K) := continuous_snd
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles (hC.image hs)
  have hf : Continuous fun y : AdeleRing (𝓞 K) K =>
      ∏ w : InfinitePlace K, ‖(y.1 : InfiniteAdeleRing K) w‖ ^ w.mult :=
    continuous_finsetProd _ fun w _ =>
      (continuous_norm.comp ((continuous_apply w).comp continuous_fst)).pow _
  obtain ⟨b, hb⟩ := (hC.image hf).bddAbove
  refine ⟨b * zetaWeight 1 (countFinsupp L), fun x hx => ?_⟩
  rw [ideleModule_apply]
  have h1 : infiniteModule x ≤ b := hb ⟨_, hx, rfl⟩
  have h2 := finiteModule_le_of_mem L x (hL ⟨_, hx, rfl⟩)
  exact mul_le_mul h1 h2 (finiteModule_pos x).le ((infiniteModule_pos x).le.trans h1)
end

set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
namespace UpperTheory
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : Set (AE F E)), IsCompact C → ∃ c : ℝ, ∀ u : (AE F E)ˣ, (u : AE F E) ∈ C → (absE F E u : ℝ) ≤ c := by
  intro F E _ _ _ _ _ C hC
  obtain ⟨c, hc⟩ := ideleModule_bdd (hC.image (GlobalTheory.TateConv.continuous_tens F E))
  refine ⟨c, fun u hu => ?_⟩
  rw [GlobalTheory.TateConv.absE_eq]
  exact hc _ ⟨_, hu, (GlobalTheory.TateConv.idl_val F E u).symm⟩
end UpperTheory
