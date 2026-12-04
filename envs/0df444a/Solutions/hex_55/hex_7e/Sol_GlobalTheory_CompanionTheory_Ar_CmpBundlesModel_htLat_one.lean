-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CmpBundlesModel.htLat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:45:13.899309+00:00
-- url     : https://prove2.me/submissions/e1da0a7c-7e3b-4598-9e71-af7d14f27fc4

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
import Definitions.hex_24.hex_eb.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsDiff
import Theorems.hex_54.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_gen_comp
import Theorems.hex_98.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_pt_comp
import Theorems.hex_ea.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_ev_isHT
import Theorems.hex_4a.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_htLat_le_omLat
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_16.hex_a9.Thm_GlobalTheory_TorsorUnit_pt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Sp Ω ⟶ X) {A : Type} [AddCommGroup A]
namespace GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
theorem _root_.solution [IsIntegral X] {r : ℕ} (b : Module.Basis (Fin r) ℤ A) :
    ((TorusModel.lieModel ξ : LieModel (splitTorus X A) ξ (A →+ Ω)).htLat 1).IsVB r ⊤ := by
  let d : ∀ (R : Type) [CommRing R], Fin r → (A →+ R) := fun R _ i =>
    (Int.castAddHom R).comp (b.coord i).toAddMonoidHom
  have hd : ∀ i j, ev Ω (b j) (d Ω i) = if j = i then 1 else 0 := fun i j => by
    simp [ev, d, Finsupp.single_apply]
  have hsum : ∀ δ : A →+ Ω, δ = ∑ i, δ (b i) • d Ω i := fun δ => by
    ext a
    have h : δ a = ∑ i, δ (b.repr a i • b i) := by rw [← map_sum, b.sum_repr]
    simp [h, d, _root_.mul_comm]
  have hw : ∀ w : Module.Dual Ω (A →+ Ω), w = ∑ i, w (d Ω i) • ev Ω (b i) := fun w => by
    ext δ
    conv_lhs => rw [hsum δ]
    simp [ev, _root_.mul_comm]
  intro p _
  refine ⟨⊤, trivial, fun i => ev Ω (b i), ?_, fun q _ _ => ⟨?_, le_antisymm ?_ ?_⟩⟩
  · refine top_le_iff.1 fun w _ => ?_
    rw [hw w]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have := LinearMap.congr_fun hc (d Ω i)
    simpa [hd] using this
  · refine (HtLatModel.htLat_le_omLat _ 1 q).trans fun w h => ?_
    rw [hw w]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : w (d Ω i) ∈ regAt ξ q := h _ (Submodule.subset_span ⟨_, (TorusModel.lieModel _).tan (d _ i), by
      rw [← pt_comp ξ _ _ (gen_comp ξ q)]
      congr 2
      ext a
      simp [d]⟩)
    exact Submodule.smul_mem _ (⟨_, hi⟩ : regAt ξ q) (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (ev_isHT ξ (R := X.presheaf.stalk q.1) _ _ (gen_comp ξ q) _)
end GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
