-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_of_continuousOn_local_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T15:41:39.609751+00:00
-- url     : https://prove2.me/submissions/8232b279-0a27-4cc6-9699-63e41304b50c

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_cd.hex_41.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.hex_be.hex_cd.Thm_FiniteEnergyPlane_lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_cf.hex_6a.Thm_FiniteEnergyPlane_contDiffOn_of_totallyReal_local_boundary_puncture



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Smoothness at a filled boundary puncture, local form. -/
theorem contDiffOn_of_continuousOn_local_boundary_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, u z ∈ e '' K)
    (huc : ContinuousOn u (closedBall 0 1 ∩ ball 1 r))
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ u (closedBall 0 1 ∩ ball 1 s) := by
  obtain ⟨hJt, -, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set r₂ : ℝ := r / 2 with hr₂
  have hr₂pos : 0 < r₂ := by positivity
  have hr₂r : r₂ < r := by linarith
  set Dl : Set ℂ := closedBall 0 1 ∩ ball 1 r with hDl
  set Cp : Set ℂ := closedBall 0 1 ∩ closedBall 1 r₂ with hCp
  have hCpD : Cp ⊆ Dl := fun z hz => ⟨hz.1, closedBall_subset_ball hr₂r hz.2⟩
  have hCpc : IsCompact Cp := (isCompact_closedBall (0 : ℂ) 1).inter_right isClosed_closedBall
  -- points of `S` are nonzero
  have hS0 : ∀ x : V 1, H x = 1 → x ≠ 0 := by
    intro x hx h0
    subst h0
    have := hH.2.2 0 hx
    simp at this
  have hall : ∀ z ∈ Dl, u z ≠ 0 := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1
      obtain ⟨k, hk, hk1⟩ := hb 1 ⟨by simp, mem_ball_self hr⟩
      rw [← hk1]
      exact hS0 _ (he.2.2.1 (hKρ hk))
    · exact hu₀ z ⟨hz, h1⟩
  have hmaps : Set.MapsTo u Dl {y : V 1 | y ≠ 0} := fun z hz => hall z hz
  -- Dirichlet energy near the puncture
  set U₂ : Set ℂ := ball 0 1 ∩ ball 1 r₂ with hU₂
  have hU₂Cp : U₂ ⊆ Cp := fun z hz => ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩
  have hU₂D : U₂ ⊆ ball 0 1 ∩ ball 1 r := fun z hz => ⟨hz.1, ball_subset_ball hr₂r.le hz.2⟩
  have hQ : IsCompact (u '' Cp) := hCpc.image_of_continuousOn (huc.mono hCpD)
  have hQ₀ : (0 : V 1) ∉ u '' Cp := by
    rintro ⟨z, hz, h0⟩
    exact hall z (hCpD hz) h0
  have hE₂ : energy H U₂ u < ⊤ := by
    refine lt_of_le_of_lt ?_ hE
    unfold energy
    exact iSup₂_mono fun φ _ => lintegral_mono_set hU₂D
  have hL2 := lintegral_norm_fderiv_sq_lt_top_of_energy_lt_top H hH J hJ U₂
    (isOpen_ball.inter isOpen_ball) (u '' Cp) hQ hQ₀ u
    (fun z hz => ⟨z, hU₂Cp hz, rfl⟩) (fun z hz => hhol z (hU₂D hz)) hE₂
  -- gradient bound for `Du`
  have hac : ContinuousOn (fun z => aCoord H (u z)) Cp :=
    haC.continuousOn.comp (huc.mono hCpD) fun z hz => hmaps (hCpD hz)
  obtain ⟨A, hA⟩ := hCpc.exists_bound_of_continuousOn hac
  obtain ⟨M, hM⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
  have hG' : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * ‖fderiv ℝ u z‖ ≤ C := by
    obtain ⟨s, hs, C, hC⟩ := hG
    refine ⟨min s r₂, lt_min hs hr₂pos, |M| * C, fun z hz hzr => ?_⟩
    have hzs : ‖z - 1‖ < s := hzr.trans_le (min_le_left _ _)
    have hzU : z ∈ U₂ := ⟨hz, by rw [mem_ball, dist_eq_norm]; exact hzr.trans_le (min_le_right _ _)⟩
    have hzc : z ∈ Cp := hU₂Cp hzU
    have h1 : ‖fderiv ℝ u z‖ ≤ M * gradNorm H u z :=
      hM u z (hhol z (hU₂D hzU)).1 (hall z (hCpD hzc)) (by simpa [Real.norm_eq_abs] using hA z hzc)
    have hg : 0 ≤ gradNorm H u z := by unfold gradNorm; positivity
    have hn : 0 ≤ ‖z - 1‖ := norm_nonneg _
    calc ‖z - 1‖ * ‖fderiv ℝ u z‖ ≤ ‖z - 1‖ * (M * gradNorm H u z) :=
          mul_le_mul_of_nonneg_left h1 hn
      _ = M * (‖z - 1‖ * gradNorm H u z) := by ring
      _ ≤ |M| * (‖z - 1‖ * gradNorm H u z) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (mul_nonneg hn hg)
      _ ≤ |M| * C := mul_le_mul_of_nonneg_left (hC z hz hzs) (abs_nonneg M)
  -- total reality of the boundary disk
  have htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ e y : ℂ →ₗ[ℝ] V 1))
      ((LinearMap.range (fderiv ℝ e y : ℂ →ₗ[ℝ] V 1)).map (Jtilde H J (e y) : V 1 →ₗ[ℝ] V 1)) :=
    fun y hy => isCompl_range_fderiv_map_jtilde H hH J hJ e ρ he y (hKρ hy) (hK₀ y hy)
  have hsub : closedBall (0 : ℂ) 1 ∩ ball 1 r₂ ⊆ Dl := fun z hz =>
    ⟨hz.1, ball_subset_ball hr₂r.le hz.2⟩
  exact contDiffOn_of_totallyReal_local_boundary_puncture (Jtilde H J) {y : V 1 | y ≠ 0} hJt
    e (ball 0 ρ) isOpen_ball he.1.contDiffOn he.2.2.2.1 he.2.2.2.2 K hK hKρ htr r₂ hr₂pos u
    (huc.mono hsub) (hu.mono (Set.diff_subset_diff_left hsub)) (fun z hz => hhol z (hU₂D hz))
    (fun z hz => hmaps (hsub hz))
    (fun z hz => hb z ⟨hz.1, ball_subset_ball hr₂r.le hz.2⟩) hL2 hG'

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, u z ∈ e '' K)
    (huc : ContinuousOn u (closedBall 0 1 ∩ ball 1 r))
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ u (closedBall 0 1 ∩ ball 1 s) :=
  contDiffOn_of_continuousOn_local_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ r hr u hu hu₀ hhol hE hb huc hG
