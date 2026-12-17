-- Prove2me | solution 1 for UpperTheory.exists_cover_power_readings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:53:02.774385+00:00
-- url     : https://prove2.me/submissions/a43322ac-e91d-4803-9000-fa8d8ce0f270

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjective
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_00.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsCoverPowerReadings
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_AffineCover_exists_cover
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_AmpleSpread_exists_cover
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_10.hex_a3.Thm_GlobalTheory_CovTop_Inhab_exists_cover
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_GenericKTriv_exists_cover
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e5.hex_cb.Thm_GlobalTheory_IntModel_exists_flat_model
import Theorems.hex_44.hex_94.Thm_GlobalTheory_IntModel_topologicalKrullDim_eq_succ
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_LevelQuotRep_exists_cover
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_LogDR_exists_chart
import Theorems.hex_19.hex_a6.Thm_GlobalTheory_ModelDom_exists_normal_dominating
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_bd.hex_e1.Thm_GlobalTheory_ProductAcyclic_exists_cover
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_e6.hex_f3.Thm_GlobalTheory_RaisedAmple_exists_cover
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_a1.hex_4c.Thm_GlobalTheory_ShFam_EigLoc_exists_chart
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_91.hex_c9.Thm_GlobalTheory_TrueGeo_ProjTest_isEqn_eqn
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_26.hex_83.Thm_GlobalTheory_TrueGeo_isEqn_eqn
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_89.hex_26.Thm_P2M_GlobalTheory_Mean4O_Cover_unitAt___f69abc2dea53
import Theorems.hex_e2.hex_7d.Thm_P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
private theorem exists_cover {F : Type} [Field F] [NumberField F] (Y : Var F) {N : ℕ} (M : Fin N → GlobalTheory.TrueGeo.Model Y) :
    ∃ (V : Cover Y) (b : ∀ i, V.X ⟶ (M i).X), ∀ i, V.j ≫ b i = V.π ≫ (M i).j := by
  obtain ⟨X', π, j, hXi, hπ, hfl, H, hg⟩ := GlobalTheory.IntModel.exists_flat_model (O := 𝓞 F) Y.str Y.isProjOver
    (fun i => (M i).X) (fun i => (M i).p) (fun i => (M i).j) (fun i => (M i).ar.isProjOver) (fun i => (M i).pb.w)
  have := CommonModel.isProper_of_isProjOver hπ
  have hZ : Flat (spMap (Int.castRingHom (𝓞 F))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := 𝓞 F)).2 inferInstance
  have har : IsArithVar π Y.dim := ⟨inferInstance, inferInstance, hXi, hπ, inferInstance,
    GlobalTheory.IntModel.topologicalKrullDim_eq_succ (RingOfIntegers.not_isField F) H Y.topologicalKrullDim_eq⟩
  let M₀ : GlobalTheory.TrueGeo.Model Y := ⟨X', π, har, j, H⟩
  obtain ⟨Q, π₁, -, hQ, -, -, hj, -⟩ := GlobalTheory.ModelDom.exists_normal_dominating F Y M₀ M₀
  choose g hg₁ _ using hg
  refine ⟨Cover.ofModel Q hQ, fun i => π₁ ≫ g i, fun i => ?_⟩
  show Q.j ≫ π₁ ≫ g i = 𝟙 _ ≫ (M i).j
  rw [← Category.assoc, hj, Category.id_comp]
  exact hg₁ i
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
namespace UpperTheory
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (N : ℕ) (Δ : Fin N → Y.Dv) (φ : Fin N → PtFn Y), (∀ i, FromModel Y (Δ i) (eqn (Δ i)) (φ i)) → ∃ V₀ : Cover Y, ∀ (V : Cover Y) (a : V.X ⟶ V₀.X) (g : V.G ⟶ V₀.G), V.j ≫ a = g ≫ V₀.j → g ≫ V₀.π = V.π → ∀ (p : ℕ) (i : Fin N), PowRead V p (genAt (Δ i)) (φ i) := by
  intro F _ _ Y N Δ φ h
  choose M L m r hL hr hv using h
  obtain ⟨V₀, b, hb⟩ := exists_cover Y M
  refine ⟨V₀, fun V a g hj hπ p i => ⟨m i, (m i).2, fun x _ => ?_⟩⟩
  have hc : V.j ≫ a ≫ b i = V.π ≫ (M i).j := by
    rw [← Category.assoc, hj, Category.assoc, hb, ← Category.assoc, hπ]
  obtain ⟨i₀, hi₀⟩ := exists_chart (hL i) ((a ≫ b i) x)
  have hu : ∀ z : V.G, V.j z ∈ (a ≫ b i) ⁻¹ᵁ (L i).U i₀ →
      UnitAt (V.π z) (genAt (Δ i) (V.π z) ^ (m i : ℕ) * (r i (fun _ => i₀) : Y.Fn)) := by
    intro z hz
    have hg : ((m i : ℕ) • Δ i).GeneratesAt (V.π z) (genAt (Δ i) (V.π z) ^ (m i : ℕ)) := by
      have := CartierDiv.isEqn_iff_generatesAt_inv.1 ((Base.isEqn_eqn (Δ i) (V.π z)).nsmul (m i))
      rwa [Units.val_pow_eq_pow_val, ← inv_pow, ← Units.val_inv_eq_inv_val] at this
    refine ((hr i).isEqn (fun _ => i₀) _ ?_).generatesAt_iff.1 hg
    refine Set.mem_iInter.2 fun _ => ?_
    show (V.π ≫ (M i).j) z ∈ (L i).U i₀
    rw [← hc]
    exact hz
  refine ⟨(a ≫ b i) ⁻¹ᵁ (L i).U i₀, V.φ (r i (fun _ => i₀)), hi₀, fun z hz => ?_, ?_⟩
  · rw [← map_pow, ← map_mul]
    exact V.unitAt_φ (hu z hz)
  · rintro v e y z yt ⟨-, -, e₁, e₂⟩ hi
    have hz : V.j (below z) ∈ (a ≫ b i) ⁻¹ᵁ (L i).U i₀ := by
      show (z ≫ V.j) (IsLocalRing.closedPoint _) ∈ _
      rw [← e₂]
      exact hi (Set.mem_univ _)
    have hU := hu _ hz
    have hπz : V.π (below z) = below y.1 := by
      rw [← e₁]
      rfl
    have H := hv i v e y (yt ≫ a ≫ b i) (fun _ => i₀)
      (by rw [← Category.assoc, e₂, Category.assoc, hc, ← Category.assoc, e₁]) hi
    rw [← hπz, ← map_pow, ← map_mul, V.valAt_φ z hU.regAt, e₁, hπz, H, Units.val_mul, Units.val_pow_eq_pow_val]
end UpperTheory
