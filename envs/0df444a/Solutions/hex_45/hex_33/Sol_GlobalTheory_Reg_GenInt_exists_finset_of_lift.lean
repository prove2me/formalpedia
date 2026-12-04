-- Prove2me | solution 1 for GlobalTheory.Reg.GenInt.exists_finset_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:18.189485+00:00
-- url     : https://prove2.me/submissions/04c3b303-de2b-4c3a-aa86-afde488b9d31

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_e9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModelChartGenericPointComponentStatement
import Definitions.hex_50.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TieBaseChange
import Definitions.hex_59.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrPtTie
import Definitions.hex_96.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FramedPointIntegralIntegralCellAnyModelStatement
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsCombAtIffCoordinateCombination
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_8a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericFrameIntegralOffFinitelyManyFunctions
import Theorems.hex_83.hex_7e.Thm_GlobalTheory_Reg_GenInt_integral_chg
import Theorems.hex_2d.hex_eb.Thm_GlobalTheory_Reg_GenInt_exists_factor
import Theorems.hex_17.hex_f6.Thm_GlobalTheory_Reg_GenInt_int_mem_range
import Theorems.hex_12.hex_26.Thm_GlobalTheory_Reg_GenInt_isUnit_of_vV
import Theorems.hex_b4.hex_a6.Thm_GlobalTheory_Reg_GenInt_exists_tie_cell
import Theorems.hex_9e.hex_76.Thm_Formalism_L2_PjFree_mem_range_of_vV_nonneg
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ef.hex_9a.Thm_GlobalTheory_Frames_ChgBC_frChg_baseChange
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_Frames_frChg_exists_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_ModelPoints_model_points_charts
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_16.hex_ba.Thm_GlobalTheory_Reg_MChart_tie_baseChange
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_86.hex_ce.Thm_GlobalTheory_T_framedPoint_integral_integralCell_anyModel
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.GenInt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.GenInt
theorem _root_.solution (hT : Out.SecTwistSt) (hbc : FrBC Xo c) {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
    (M : MChart Y) {R : Type} [Field R] [Algebra c.F R] (f : Γ(Y.X, M.U) →+* R) (y : FrPt Xo c R)
    (Λ : M.Lift f y.x) : ∃ S : Finset R, (∀ s ∈ S, s ≠ 0) ∧ ∀ (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra
      ∀ ψ : R →ₐ[c.F] T.Fr, (∀ s ∈ S, vV T.V (ψ s) = 0) → ∀ z : FrPt Xo c T.Fr, FrMap ψ y z → Integral T io z := by
  classical
  obtain ⟨ix, u, y₀, hcell, hx, ht⟩ := exists_tie_cell hT M f y Λ
  obtain ⟨k, a, hk, hchg⟩ := (GlobalTheory.Frames.frChg_exists_unique E H Dw l Xo c R y₀ y).1 hx.symm
  obtain ⟨α, hα, hfin, -⟩ := (GlobalTheory.ModelPoints.model_points_charts E H Dw l Xo c _ _ Y).2.2 M.U M.hU
  have hfα : f.comp α = (algebraMap c.F R).comp (algebraMap (𝓞 c.F) c.F) := by
    have e : spMap (f.comp α) = spMap ((algebraMap c.F R).comp (algebraMap (𝓞 c.F) c.F)) := by
      rw [← Formalism.L2.PjFree.spMap_comp', ← Formalism.L2.PjFree.spMap_comp', ← hα, ← Category.assoc, ← Λ.xF_j,
        Category.assoc, Y.j_s, ← Category.assoc, Λ.xF_snd]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  let _ := α.toAlgebra
  obtain ⟨G, hG⟩ := hfin.out
  let S₀ : Finset R := G.image f ∪
    Finset.univ.biUnion (fun τ : E →+* ℂ => Finset.univ.image fun p : Fin M.n × Fin (Dw.mult τ) => u τ p.1 p.2) ∪
    Finset.univ.biUnion (fun τ : E →+* ℂ =>
      Finset.univ.image fun p : Fin (Dw.mult τ) × Fin (Dw.mult τ) => k τ p.1 p.2) ∪
    Finset.univ.image (fun τ : E →+* ℂ => (k τ).det) ∪ {(a : R)}
  refine ⟨S₀.filter (· ≠ 0), fun s hs => (Finset.mem_filter.1 hs).2, fun T io => ?_⟩
  let _ := io.toAlgebra
  intro ψ hψ z hz
  have hinj : Function.Injective (algebraMap T.V T.Fr) := IsFractionRing.injective _ _
  have hin : ∀ s ∈ S₀, ∃ v, algebraMap T.V T.Fr v = ψ s := fun s hs => by
    by_cases h0 : s = 0
    · exact ⟨0, by rw [h0, map_zero, map_zero]⟩
    · exact Formalism.L2.PjFree.mem_range_of_vV_nonneg (hψ s (Finset.mem_filter.2 ⟨hs, h0⟩)).ge
  have hun : ∀ s ∈ S₀, IsUnit s → ∀ v, algebraMap T.V T.Fr v = ψ s → IsUnit v := fun s hs h0 v hv =>
    isUnit_of_vV T v (by rw [hv]; exact (h0.map ψ).ne_zero)
      (by rw [hv]; exact hψ s (Finset.mem_filter.2 ⟨hs, h0.ne_zero⟩))
  obtain ⟨f₀, hf₀⟩ := exists_factor (algebraMap T.V T.Fr) hinj (ψ.toRingHom.comp f) fun r => by
    have hr : r ∈ Algebra.adjoin (𝓞 c.F) (G : Set Γ(Y.X, M.U)) := hG ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact hin (f x) (by simp only [S₀, Finset.mem_union]; exact .inl (.inl (.inl (.inl
        (Finset.mem_image_of_mem f hx)))))
    | algebraMap o =>
      have e : (ψ.toRingHom.comp f) (algebraMap (𝓞 c.F) _ o) = io (algebraMap (𝓞 c.F) c.F o) :=
        (congrArg ψ (RingHom.congr_fun hfα o)).trans (ψ.commutes _)
      rw [e]; exact int_mem_range io o
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  choose u₀ hu₀ using fun τ j i => hin (u τ j i) (by
    simp only [S₀, Finset.mem_union, Finset.mem_biUnion]
    exact .inl (.inl (.inl (.inr ⟨τ, Finset.mem_univ _, Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩⟩))))
  choose k₀ hk₀ using fun τ j i => hin (k τ j i) (by
    simp only [S₀, Finset.mem_union, Finset.mem_biUnion]
    exact .inl (.inl (.inr ⟨τ, Finset.mem_univ _, Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩⟩)))
  have ha : (a : R) ∈ S₀ := by simp [S₀]
  obtain ⟨a₀, ha₀⟩ := hin a ha
  obtain ⟨a₁, rfl⟩ := hun a ha a.isUnit a₀ ha₀
  have eu : (fun τ => (Matrix.of (u₀ τ)).map (algebraMap T.V T.Fr)) = fun τ => (u τ).map ψ :=
    funext fun τ => Matrix.ext fun j i => hu₀ τ j i
  have ek : ∀ τ, (Matrix.of (k₀ τ)).map (algebraMap T.V T.Fr) = (k τ).map ψ :=
    fun τ => Matrix.ext fun j i => hk₀ τ j i
  obtain ⟨z₀, hz₀⟩ := hbc R T.Fr ψ y₀
  have ht₀ := GlobalTheory.Reg.MChart.tie_baseChange E H Dw l Xo c _ _ Y M R T.Fr f ψ u y₀ z₀ ht hz₀
  rw [← hf₀, ← eu] at ht₀
  have hi₀ : Integral T io z₀ := GlobalTheory.T.framedPoint_integral_integralCell_anyModel hT E H Dw l Xo c _ _ Y M T io f₀ ix (fun τ => Matrix.of (u₀ τ))
    (fun τ => ⟨fun i j hij => hinj ((hu₀ τ _ _).trans (by rw [(hcell τ).1 i j hij, map_zero, map_zero])),
      fun i => hinj ((hu₀ τ _ _).trans (by rw [(hcell τ).2 i, map_one, map_one]))⟩) z₀ ht₀
  have hc := (GlobalTheory.Frames.ChgBC.frChg_baseChange E H Dw l Xo c R T.Fr ψ y₀ y z₀ z k a hchg hz₀).1 hz
  refine integral_chg T io z₀ z (fun τ => Matrix.of (k₀ τ)) a₁ (fun τ => ?_) ?_ hi₀
  · refine hun (k τ).det ?_ (hk τ) _ ?_
    · simp only [S₀, Finset.mem_union]
      exact .inl (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ τ)))
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, ek]
      exact (ψ.toRingHom.map_det (k τ)).symm
  · rw [funext ek, ha₀]
    exact hc
end GlobalTheory.Reg.GenInt
