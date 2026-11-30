-- Prove2me | solution 1 for PositivityTheory.Xgn.HolomorphicChart.ring_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:08:46.017916+00:00
-- url     : https://prove2.me/submissions/9464c048-4d63-44ef-9d15-33ed4f64dca1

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
import Theorems.hex_a4.hex_c7.Thm_PositivityTheory_Xgn_HolomorphicChart_chart_alt_bis
import Theorems.hex_f3.hex_11.Thm_PositivityTheory_Xgn_HolomorphicChart_exists_perm
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
      (∀ i, δ (z i) = 0) → ∀ a, δ a = 0) (k : ℕ) :
    ∃ (a : ℕ) (ψ : (Fin d → ℂ) → (A →+* ℂ)), a ≤ d ∧ IsHolPts (ball 0 1) ψ ∧ ψ 0 = ψ₀ ∧ Set.InjOn ψ (ball 0 1) ∧
      (∀ w ∈ ball (0 : Fin d → ℂ) 1, (ψ w).comp (algebraMap K A) = σ ∧
        ((∀ i : Fin d, i.val < k → ψ w (z i) ≠ 0) ↔ w ∈ punct d a 1)) ∧
      ∀ (m : ℕ) (U : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (A →+* ℂ)), IsOpen U →
        (∀ a, DifferentiableOn ℂ (fun b => y b a) U) → (∀ b ∈ U, (y b).comp (algebraMap K A) = σ) →
        ∀ b₀ ∈ U, y b₀ = ψ₀ → ∃ (ε : ℝ) (κ : (Fin m → ℂ) → (Fin d → ℂ)), 0 < ε ∧ ball b₀ ε ⊆ U ∧
          DifferentiableOn ℂ κ (ball b₀ ε) ∧ κ b₀ = 0 ∧ ∀ b ∈ ball b₀ ε, κ b ∈ ball (0 : Fin d → ℂ) 1 ∧ y b = ψ (κ b) := by
  obtain ⟨O, Φ, oO, mO, a₁, a₂, a₃⟩ := chart_alt_bis d σ ψ₀ h₀ z H
  set c : Fin d → ℂ := fun i => ψ₀ (z i) with hc
  have e₀ : Φ c = ψ₀ := by
    simpa using a₃ (pure ()) (fun _ => ψ₀) (fun _ => tendsto_const_nhds) (by simpa using h₀)
  obtain ⟨a, π, ha, hπ⟩ := exists_perm (fun i : Fin d => i.val < k ∧ c i = 0)
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ball c r ⊆ {u | u ∈ O ∧ ∀ i, c i ≠ 0 → u i ≠ 0} := by
    apply Metric.mem_nhds_iff.1
    refine inter_mem (oO.mem_nhds mO) (eventually_all.2 fun i => ?_)
    by_cases h : c i = 0
    · simp [h]
    · filter_upwards [(continuous_apply i).continuousAt.eventually_ne h] with u hu _ using hu
  have rC : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  let L : (Fin d → ℂ) → (Fin d → ℂ) := fun w i => c i + r * w (π i)
  have dL : Differentiable ℂ L := differentiable_pi.2 fun i => by fun_prop
  have mL : ∀ w ∈ ball (0 : Fin d → ℂ) 1, L w ∈ ball c r := fun w hw => by
    rw [mem_ball, dist_pi_lt_iff r0]
    intro i
    have := (dist_pi_lt_iff one_pos).1 (mem_ball.1 hw) (π i)
    simp only [Pi.zero_apply, dist_zero_right] at this
    simp only [L, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
    exact mul_lt_of_lt_one_right r0 this
  have zL : ∀ w ∈ ball (0 : Fin d → ℂ) 1, ∀ i, Φ (L w) (z i) = c i + r * w (π i) := fun w hw i =>
    (a₁ _ (hr (mL w hw)).1).2 i
  refine ⟨a, fun w => Φ (L w), ha, ⟨isOpen_ball, fun x => (a₂ x).comp dL.differentiableOn fun w hw => (hr (mL w hw)).1⟩,
    ?_, fun w hw w' hw' h => ?_, fun w hw => ⟨(a₁ _ (hr (mL w hw)).1).1, ?_⟩, fun m U y oU hy hσ b₀ hb₀ hy₀ => ?_⟩
  · rw [← e₀]; show Φ (L 0) = Φ c; congr 1; funext i; simp [L]
  · funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    have h1 := zL w hw i
    have h2 := zL w' hw' i
    have h3 : Φ (L w) = Φ (L w') := h
    rw [h3, h2] at h1
    exact (mul_left_cancel₀ rC (add_left_cancel h1)).symm
  · refine ⟨fun h => ⟨hw, fun j hj => ?_⟩, fun h i hi => ?_⟩
    · obtain ⟨i, rfl⟩ := π.surjective j
      obtain ⟨h1, h2⟩ := (hπ i).1 hj
      have := h i h1
      rw [zL w hw, h2, zero_add] at this
      exact right_ne_zero_of_mul this
    · by_cases h' : c i = 0
      · rw [zL w hw, h', zero_add]
        exact mul_ne_zero rC (h.2 _ ((hπ i).2 ⟨hi, h'⟩))
      · rw [zL w hw]
        exact (hr (mL w hw)).2 i h'
  · let κ : (Fin m → ℂ) → (Fin d → ℂ) := fun b j => (y b (z (π.symm j)) - c (π.symm j)) / r
    have dκ : DifferentiableOn ℂ κ U := differentiableOn_pi.2 fun j => by
      simp only [κ, div_eq_mul_inv]; exact ((hy _).sub_const _).mul_const _
    have κ0 : κ b₀ = 0 := by funext j; simp [κ, hy₀, hc]
    have nU := oU.mem_nhds hb₀
    have t₁ := a₃ (𝓝 b₀) y (fun x => by
      have := ((hy x).differentiableAt nU).continuousAt
      rwa [ContinuousAt, hy₀] at this) (by filter_upwards [nU] with b hb using hσ b hb)
    have t₂ : ∀ᶠ b in 𝓝 b₀, κ b ∈ ball (0 : Fin d → ℂ) 1 :=
      (dκ.differentiableAt nU).continuousAt.preimage_mem_nhds (by rw [κ0]; exact ball_mem_nhds _ one_pos)
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (inter_mem nU (t₁.and t₂))
    refine ⟨ε, κ, ε0, fun b hb => (hε hb).1, dκ.mono fun b hb => (hε hb).1, κ0, fun b hb => ⟨(hε hb).2.2, ?_⟩⟩
    rw [← (hε hb).2.1]
    show _ = Φ (L (κ b))
    congr 1
    funext i
    simp only [L, κ, Equiv.symm_apply_apply]
    field_simp
    ring
end PositivityTheory.Xgn.HolomorphicChart
