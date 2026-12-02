-- Prove2me | solution 1 for PositivityTheory.Xgn.exists_holomorphic_chart_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:21.998283+00:00
-- url     : https://prove2.me/submissions/cb58105c-fd75-41d2-9c7d-702d6a031709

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
import Theorems.hex_a7.hex_33.Thm_PositivityTheory_Xgn_HolomorphicChart_der_zero_loc
import Theorems.hex_45.hex_2e.Thm_PositivityTheory_Xgn_HolomorphicChart_stdSmooth
import Theorems.hex_9f.hex_8b.Thm_PositivityTheory_Xgn_HolomorphicChart_ring_chart
import Theorems.hex_ee.hex_eb.Thm_PositivityTheory_Xgn_HolomorphicChart_ptHom_spec
import Theorems.hex_36.hex_2a.Thm_PositivityTheory_Xgn_HolomorphicChart_over_iff
import Theorems.hex_a6.hex_e0.Thm_PositivityTheory_Xgn_HolomorphicChart_centre_mem
import Theorems.hex_63.hex_d5.Thm_PositivityTheory_Xgn_HolomorphicChart_centre_mem_basicOpen
import Theorems.hex_59.hex_1f.Thm_PositivityTheory_Xgn_HolomorphicChart_top_le_iff
import Theorems.hex_1b.hex_87.Thm_PositivityTheory_Xgn_HolomorphicChart_smooth_sec
import Theorems.hex_6f.hex_c1.Thm_PositivityTheory_Xgn_HolomorphicChart_sec_tower
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (K : Type) [Field K] (σ : K →+* ℂ) (X : Scheme.{0}) (s : X ⟶ Sp K) (d : ℕ) (T : Set X), SmoothOfRelativeDimension d s → Geo.ResK.HasSncCoords s d T → ∀ (x : Sp ℂ ⟶ X) (W : X.Opens), x ≫ s = spMap σ → ⊤ ≤ x ⁻¹ᵁ W → ∃ (V : X.Opens) (hV : IsAffineOpen V) (a : ℕ) (ψ : (Fin d → ℂ) → (Γ(X, V) →+* ℂ)), V ≤ W ∧ a ≤ d ∧ IsHolPts (ball 0 1) ψ ∧ spMap (ψ 0) ≫ hV.fromSpec = x ∧ Set.InjOn ψ (ball 0 1) ∧ (∀ z ∈ ball (0 : Fin d → ℂ) 1, spMap (ψ z) ≫ hV.fromSpec ≫ s = spMap σ ∧ (centre (spMap (ψ z) ≫ hV.fromSpec) ∉ T ↔ z ∈ punct d a 1)) ∧ ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)), IsOpen B → IsHolTo B y → (∀ b ∈ B, y b ≫ s = spMap σ) → ∀ b₀ ∈ B, y b₀ = x → ∃ (ε : ℝ) (κ : (Fin m → ℂ) → (Fin d → ℂ)), 0 < ε ∧ ball b₀ ε ⊆ B ∧ DifferentiableOn ℂ κ (ball b₀ ε) ∧ κ b₀ = 0 ∧ ∀ b ∈ ball b₀ ε, κ b ∈ ball (0 : Fin d → ℂ) 1 ∧ y b = spMap (ψ (κ b)) ≫ hV.fromSpec := by
  intro K _ σ X s d T hs ⟨n, Vs, hcov, hVs⟩ x W hx hW
  obtain ⟨j, hj⟩ := hcov (centre x)
  obtain ⟨z, k, -, hz, hT⟩ := hVs j
  have hU : IsAffineOpen (Vs j : X.Opens) := (Vs j).2
  obtain ⟨g, hgW, hg⟩ := hU.exists_basicOpen_le ⟨centre x, (top_le_iff x W).1 hW⟩ hj
  have hV : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hxV : ⊤ ≤ x ⁻¹ᵁ X.basicOpen g := (top_le_iff x _).2 hg
  let := Geo.ResK.secAlgebra s (Vs j)
  let := Geo.ResK.secAlgebra s (X.basicOpen g)
  have := hU.isLocalization_basicOpen g
  have : IsScalarTower K Γ(X, (Vs j : X.Opens)) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq' (sec_tower s (X.basicOpen_le g))
  have := SmoothOfRelativeDimension.smooth d s
  have := smooth_sec s hU
  have : Nontrivial Γ(X, (Vs j : X.Opens)) :=
    ((ptHom x _ hxV).comp (algebraMap Γ(X, (Vs j : X.Opens)) Γ(X, X.basicOpen g))).domain_nontrivial
  have := stdSmooth (K := K) (A' := Γ(X, X.basicOpen g)) g z hz.1 hz.2
  have h₀ := (over_iff s hV σ (ptHom x _ hxV)).1 (by rw [← Category.assoc, ptHom_spec x hV hxV, hx])
  obtain ⟨a, ψ, ha, hol, e₀, inj, a₁, a₂⟩ := ring_chart d σ (ptHom x _ hxV) h₀
    (fun i => algebraMap Γ(X, (Vs j : X.Opens)) Γ(X, X.basicOpen g) (z i))
    (fun δ h1 h2 h3 => der_zero_loc g z hz.2 _ δ h1 h2 h3) k
  refine ⟨X.basicOpen g, hV, a, ψ, hgW, ha, hol, by rw [e₀, ptHom_spec], inj,
    fun w hw => ⟨(over_iff s hV σ _).2 (a₁ w hw).1, ?_⟩, fun m B y oB hy hσ b₀ hb₀ hy₀ => ?_⟩
  · rw [← (a₁ w hw).2]
    have c₁ := centre_mem hV (ψ w)
    have c₂ : centre (spMap (ψ w) ≫ hV.fromSpec) ∈ (Vs j : X.Opens) := X.basicOpen_le g c₁
    have c₃ : ∀ i, centre (spMap (ψ w) ≫ hV.fromSpec) ∈ X.basicOpen (z i) ↔
        ψ w (algebraMap Γ(X, (Vs j : X.Opens)) Γ(X, X.basicOpen g) (z i)) ≠ 0 := fun i => by
      rw [← centre_mem_basicOpen hV, RingHom.algebraMap_toAlgebra, Scheme.basicOpen_res]
      exact ⟨fun h => ⟨c₁, h⟩, fun h => h.2⟩
    have c₄ := Set.ext_iff.1 hT (centre (spMap (ψ w) ≫ hV.fromSpec))
    constructor
    · intro h i hi
      rw [← c₃]
      by_contra h'
      exact h (c₄.2 ⟨c₂, i, hi, h'⟩).2
    · intro h h'
      obtain ⟨-, i, hi, h''⟩ := c₄.1 ⟨c₂, h'⟩
      exact h'' ((c₃ i).2 (h i hi))
  · classical
    let U := {b ∈ B | ⊤ ≤ y b ⁻¹ᵁ X.basicOpen g}
    let y' : (Fin m → ℂ) → (Γ(X, X.basicOpen g) →+* ℂ) := fun b =>
      if h : ⊤ ≤ y b ⁻¹ᵁ X.basicOpen g then ptHom (y b) _ h else ptHom x _ hxV
    have hy' : ∀ b ∈ U, spMap (y' b) ≫ hV.fromSpec = y b := fun b hb => by
      simp only [y', dif_pos hb.2, ptHom_spec]
    obtain ⟨ε, κ, ε0, b₁, b₂, b₃, b₄⟩ := a₂ m U y' (hy (X.basicOpen g) 0).1
      (fun f => (hy (X.basicOpen g) f).2.congr fun b hb => by
        simp only [y', valAt', dif_pos hb.2]; rfl)
      (fun b hb => (over_iff s hV σ _).1 (by rw [← Category.assoc, hy' b hb, hσ b hb.1]))
      b₀ ⟨hb₀, by rw [hy₀]; exact hxV⟩ (by subst hy₀; exact dif_pos hxV)
    exact ⟨ε, κ, ε0, fun b hb => (b₁ hb).1, b₂, b₃, fun b hb => ⟨(b₄ b hb).1, by rw [← (b₄ b hb).2, hy' b (b₁ hb)]⟩⟩
end PositivityTheory.Xgn
