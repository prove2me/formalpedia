-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_closedBall_of_continuousOn_boundary_puncture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T13:32:35.074511+00:00
-- url     : https://prove2.me/submissions/12965f25-a2fe-4e49-b25f-ddc23563fdd1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_cd.hex_41.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.hex_be.hex_cd.Thm_FiniteEnergyPlane_lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_c0.hex_19.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary_puncture



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem contDiffOn_closedBall_of_continuousOn_boundary_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (hvc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ {1}))
    (hv₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v)
    (hE : energy H (ball 0 1) v < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H v z ≤ C) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  obtain ⟨hJt, -, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  -- points of `S` are nonzero
  have hS0 : ∀ x : V 1, H x = 1 → x ≠ 0 := by
    intro x hx h0
    subst h0
    have := hH.2.2 0 hx
    simp at this
  have hall : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0 := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1
      obtain ⟨k, hk, hk1⟩ := hb 1 (by simp)
      rw [← hk1]
      exact hS0 _ (he.2.2.1 (hKρ hk))
    · exact hv₀ z ⟨hz, h1⟩
  have hmaps : Set.MapsTo v (closedBall 0 1) {y : V 1 | y ≠ 0} := fun z hz => hall z hz
  -- Dirichlet energy
  have hQ : IsCompact (v '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hvc
  have hQ₀ : (0 : V 1) ∉ v '' closedBall 0 1 := by
    rintro ⟨z, hz, h0⟩
    exact hall z hz h0
  have hL2 := lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top H hH J hJ (ball 0 1) isOpen_ball
    (v '' closedBall 0 1) hQ hQ₀ v (fun z hz => ⟨z, ball_subset_closedBall hz, rfl⟩) hhol hE
  -- gradient bound for `Dv`
  have hac : ContinuousOn (fun z => aCoord H (v z)) (closedBall 0 1) :=
    haC.continuousOn.comp hvc hmaps
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hac
  obtain ⟨M, hM⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
  have hG' : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ C := by
    obtain ⟨r, hr, C, hC⟩ := hG
    refine ⟨r, hr, |M| * C, fun z hz hzr => ?_⟩
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h1 : ‖fderiv ℝ v z‖ ≤ M * gradNorm H v z :=
      hM v z (hhol z hz).1 (hall z hzc) (by simpa [Real.norm_eq_abs] using hA z hzc)
    have hg : 0 ≤ gradNorm H v z := by unfold gradNorm; positivity
    have hn : 0 ≤ ‖z - 1‖ := norm_nonneg _
    calc ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ ‖z - 1‖ * (M * gradNorm H v z) :=
          mul_le_mul_of_nonneg_left h1 hn
      _ = M * (‖z - 1‖ * gradNorm H v z) := by ring
      _ ≤ |M| * (‖z - 1‖ * gradNorm H v z) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (mul_nonneg hn hg)
      _ ≤ |M| * C := mul_le_mul_of_nonneg_left (hC z hz hzr) (abs_nonneg M)
  -- total reality of the boundary disk
  have htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ e y : ℂ →ₗ[ℝ] V 1))
      ((LinearMap.range (fderiv ℝ e y : ℂ →ₗ[ℝ] V 1)).map (Jtilde H J (e y) : V 1 →ₗ[ℝ] V 1)) :=
    fun y hy => isCompl_range_fderiv_map_jtilde H hH J hJ e ρ he y (hKρ hy) (hK₀ y hy)
  exact contDiffOn_closedBall_of_totallyReal_boundary_puncture (Jtilde H J) {y : V 1 | y ≠ 0} hJt
    e (ball 0 ρ) isOpen_ball he.1.contDiffOn he.2.2.2.1 he.2.2.2.2 K hK hKρ htr v hvc hv hhol hmaps
    hb hL2 hG'

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (hvc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ {1}))
    (hv₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v)
    (hE : energy H (ball 0 1) v < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H v z ≤ C) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) :=
  contDiffOn_closedBall_of_continuousOn_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ v hvc hv hv₀ hhol hE hb hG
