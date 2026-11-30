-- Prove2me | solution 1 for PositivityTheory.Xgn.HolomorphicChart.chart_alt_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:00:16.300031+00:00
-- url     : https://prove2.me/submissions/110863bb-d93d-4195-8e03-ddccf066ae56

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SCV_contDiffAt_of_differentiableOn
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_anChart_alg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.HolomorphicChart
theorem _root_.solution {K A : Type} [Field K] [CommRing A] [Algebra K A] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    (σ : K →+* ℂ) (ψ₀ : A →+* ℂ) (h₀ : ψ₀.comp (algebraMap K A) = σ) (z : Fin d → A)
    (H : ∀ δ : A →+ ℂ, (∀ a b, δ (a * b) = ψ₀ a * δ b + ψ₀ b * δ a) → (∀ k, δ (algebraMap K A k) = 0) →
      (∀ i, δ (z i) = 0) → ∀ a, δ a = 0) :
    ∃ (O : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → (A →+* ℂ)), IsOpen O ∧ (fun i => ψ₀ (z i)) ∈ O ∧
      (∀ u ∈ O, (Φ u).comp (algebraMap K A) = σ ∧ ∀ i, Φ u (z i) = u i) ∧
      (∀ a, DifferentiableOn ℂ (fun u => Φ u a) O) ∧
      ∀ {J : Type} (l : Filter J) (y : J → (A →+* ℂ)), (∀ a, Tendsto (fun t => y t a) l (𝓝 (ψ₀ a))) →
        (∀ᶠ t in l, (y t).comp (algebraMap K A) = σ) → ∀ᶠ t in l, Φ (fun i => y t (z i)) = y t := by
  obtain ⟨N, g, f, B, ε, Ψ, ε0, oB, a₁, a₂, a₃⟩ := anChart_alg d σ ψ₀ h₀
  obtain ⟨mB, e₀⟩ := a₃ ψ₀ h₀ (fun j => by simpa using ε0)
  set b₀ : Fin d → ℂ := fun i => ψ₀ (f i) with hb₀
  have nB : B ∈ 𝓝 b₀ := oB.mem_nhds mB
  have dA : ∀ a, DifferentiableAt ℂ (fun b => Ψ b a) b₀ := fun a => (a₂ a).differentiableAt nB
  let G : (Fin d → ℂ) → (Fin d → ℂ) := fun b i => Ψ b (z i)
  have cd : ContDiffAt ℂ 1 G b₀ := contDiffAt_pi.2 fun i =>
    GlobalTheory.SCV.contDiffAt_of_differentiableOn (a₂ (z i)) nB 1
  let F := fderiv ℂ G b₀
  have hF : HasFDerivAt G F b₀ := (cd.differentiableAt one_ne_zero).hasFDerivAt
  have inj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun v hv => by
    let δ : A →+ ℂ :=
      { toFun := fun a => fderiv ℂ (fun b => Ψ b a) b₀ v
        map_zero' := by simp
        map_add' := fun a a' => by
          simp only [map_add]
          rw [fderiv_fun_add (dA a) (dA a')]; rfl }
    have hδ := H δ (fun a a' => by
        show fderiv ℂ (fun b => Ψ b (a * a')) b₀ v = _
        simp only [map_mul]
        rw [fderiv_fun_mul (dA a) (dA a'), e₀]; rfl)
      (fun k => by
        show fderiv ℂ (fun b => Ψ b (algebraMap K A k)) b₀ v = 0
        have : (fun b => Ψ b (algebraMap K A k)) =ᶠ[𝓝 b₀] fun _ => σ k := by
          filter_upwards [nB] with b hb using congrArg (fun φ : K →+* ℂ => φ k) (a₁ b hb).1
        rw [this.fderiv_eq]; simp)
      (fun i => by
        show fderiv ℂ (fun b => Ψ b (z i)) b₀ v = 0
        have := congrFun hv i
        rw [show F = _ from fderiv_pi (fun i => dA (z i))] at this
        exact this)
    funext i
    have h1 : fderiv ℂ (fun b => Ψ b (f i)) b₀ v = 0 := hδ (f i)
    have : (fun b => Ψ b (f i)) =ᶠ[𝓝 b₀] fun b => b i := by
      filter_upwards [nB] with b hb using (a₁ b hb).2 i
    rw [this.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℂ) i b₀).fderiv] at h1
    exact h1
  let F' : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) := (LinearEquiv.ofInjectiveEndo F.toLinearMap inj).toContinuousLinearEquiv
  let T := cd.toOpenPartialHomeomorph G (f' := F') hF one_ne_zero
  have mS : b₀ ∈ T.source := cd.mem_toOpenPartialHomeomorph_source (f' := F') hF one_ne_zero
  have mT : G b₀ ∈ T.target := T.map_source mS
  have cI : ContDiffAt ℂ 1 T.symm (G b₀) := cd.to_localInverse (f' := F') hF one_ne_zero
  have lI : T.symm (G b₀) = b₀ := T.left_inv mS
  have hG : G b₀ = fun i => ψ₀ (z i) := by simp only [G, e₀]
  have nO : {u | u ∈ T.target ∧ ContDiffAt ℂ 1 T.symm u ∧ T.symm u ∈ B} ∈ 𝓝 (G b₀) := by
    filter_upwards [T.open_target.mem_nhds mT, cI.eventually (by simp),
      cI.continuousAt.preimage_mem_nhds (lI.symm ▸ nB)] with u h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨interior {u | u ∈ T.target ∧ ContDiffAt ℂ 1 T.symm u ∧ T.symm u ∈ B}, fun u => Ψ (T.symm u), isOpen_interior,
    hG ▸ mem_interior_iff_mem_nhds.2 nO, fun u hu => ?_, fun a u hu => ?_, fun l y hy hσ => ?_⟩
  · obtain ⟨h1, -, h3⟩ := interior_subset hu
    exact ⟨(a₁ _ h3).1, fun i => congrFun (T.right_inv h1) i⟩
  · obtain ⟨-, h2, h3⟩ := interior_subset hu
    exact (((a₂ a).differentiableAt (oB.mem_nhds h3)).comp u (h2.differentiableAt one_ne_zero)).differentiableWithinAt
  · have t₁ : ∀ᶠ t in l, ∀ j, ‖y t (g j) - ψ₀ (g j)‖ < ε := eventually_all.2 fun j => by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hy (g j)) ε ε0
    have t₂ : ∀ᶠ t in l, (fun i => y t (f i)) ∈ T.source :=
      (tendsto_pi_nhds.2 fun i => hy (f i)) (T.open_source.mem_nhds mS)
    filter_upwards [t₁, t₂, hσ] with t h1 h2 h3
    obtain ⟨-, h4⟩ := a₃ (y t) h3 h1
    have h5 : (fun i => y t (z i)) = T (fun i => y t (f i)) := by
      show _ = G _
      simp only [G, h4]
    rw [h5, T.left_inv h2, h4]
end PositivityTheory.Xgn.HolomorphicChart
