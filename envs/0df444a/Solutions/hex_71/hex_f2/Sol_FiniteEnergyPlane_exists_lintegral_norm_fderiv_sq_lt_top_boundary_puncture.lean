-- Prove2me | solution 1 for FiniteEnergyPlane.exists_lintegral_norm_fderiv_sq_lt_top_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T00:30:38.915308+00:00
-- url     : https://prove2.me/submissions/6f5a5a49-d242-4420-a0fa-6ea8d5b768f4

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_07.hex_46.Thm_FiniteEnergyPlane_norm_le_add_of_norm_sub_one_mul_fderiv_le
import Theorems.hex_be.hex_cd.Thm_FiniteEnergyPlane_lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
import Theorems.hex_36.hex_0f.Thm_FiniteEnergyPlane_isCompact_aCoord_slab
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_lintegral_norm_fderiv_sq_lt_top_boundary_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∫⁻ z in ball 0 1 ∩ ball 1 s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
  obtain ⟨r, hr, C, hC⟩ := hG
  set η := max C 0 with hη
  set f : ℂ → ℝ := fun z => aCoord H (u z) with hf
  have hSK : ∀ y ∈ e '' K, y ≠ 0 := by
    rintro _ ⟨k, hk, rfl⟩ h0
    have h1 : H (e k) = 1 := he.2.2.1 (hKρ hk)
    have := hH.2.2 (e k) h1
    rw [h0] at this; simp at this
  have hcompK : IsCompact (e '' K) := hK.image he.1.continuous
  have hacont : ContinuousOn (aCoord H) (e '' K) := fun y hy =>
    ((contDiffAt_aCoord_proj H hH y (hSK y hy)).1.continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := hcompK.exists_bound_of_continuousOn hacont
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 \ {1} := by
    intro z hz
    refine ⟨ball_subset_closedBall hz, ?_⟩
    rintro rfl
    simp at hz
  have hcf : ContinuousOn f (closedBall 0 1 \ {1}) := fun z hz =>
    ((contDiffAt_aCoord_proj H hH (u z) (hu₀ z hz)).1.continuousAt).comp_continuousWithinAt
      (hu.continuousOn z hz)
  have hdf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η := by
    intro z hz hzr
    refine ⟨((contDiffAt_aCoord_proj H hH (u z) (hu₀ z (hmem z hz))).1.differentiableAt
      (by simp)).comp z (hhol z hz).1, ?_⟩
    calc ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ ‖z - 1‖ * gradNorm H u z :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      _ ≤ C := hC z hz hzr
      _ ≤ η := le_max_left _ _
  have hBf : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r → ‖f z‖ ≤ B :=
    fun z hz hz1 _ => hB _ (hb z hz hz1)
  have hbound := norm_le_add_of_norm_sub_one_mul_fderiv_le f r η B hr (le_max_right _ _) hcf hdf hBf
  refine ⟨r, hr, ?_⟩
  have hmaps : Set.MapsTo u (ball (0 : ℂ) 1 ∩ ball 1 r)
      {y | y ≠ 0 ∧ |aCoord H y| ≤ B + π * η} := by
    rintro z ⟨hz, hzr⟩
    refine ⟨hu₀ z (hmem z hz), ?_⟩
    have hzr' : ‖z - 1‖ < r := by rwa [mem_ball, dist_eq_norm] at hzr
    have := hbound z hz hzr'
    rwa [Real.norm_eq_abs] at this
  have hEU : energy H (ball (0 : ℂ) 1 ∩ ball 1 r) u < ⊤ := by
    refine lt_of_le_of_lt ?_ hE
    unfold energy
    exact iSup₂_mono fun φ _ => lintegral_mono_set Set.inter_subset_left
  exact lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top H hH J hJ _
    (isOpen_ball.inter isOpen_ball) _ (isCompact_aCoord_slab H hH J hJ (B + π * η))
    (fun h => h.1 rfl) u hmaps (fun z hz => hhol z hz.1) hEU

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∫⁻ z in ball 0 1 ∩ ball 1 s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ :=
  exists_lintegral_norm_fderiv_sq_lt_top_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ u hu hu₀ hhol hE hb hG
