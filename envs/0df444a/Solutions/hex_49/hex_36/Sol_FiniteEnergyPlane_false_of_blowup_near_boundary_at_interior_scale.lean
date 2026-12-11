-- Prove2me | solution 1 for FiniteEnergyPlane.false_of_blowup_near_boundary_at_interior_scale
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:50:39.346788+00:00
-- url     : https://prove2.me/submissions/a2526428-3f96-4a00-9dd6-d054ad458ea7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_dc.hex_a9.Thm_FiniteEnergyPlane_exists_pos_not_sameLeaf_of_short_interval
import Theorems.hex_40.hex_79.Thm_FiniteEnergyPlane_exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk
import Theorems.hex_d5.hex_2d.Thm_FiniteEnergyPlane_eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A point of the unit circle is `ccwLoop 1 t` for some `t`. -/
theorem gbq_exists_ccwLoop_eq (z : ℂ) (hz : ‖z‖ = 1) : ∃ t : ℝ, ccwLoop 1 t = z := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have h : (2 * π * (Complex.arg z / (2 * π)) : ℝ) = Complex.arg z := by field_simp
  simp only [ccwLoop, h, Complex.ofReal_one, one_mul]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [hz]; simp

/-- Glue for leaf Q of HWZ (1995), Theorem 2.1. -/
theorem gbq_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1)
    (hζ1 : Tendsto (fun k => ‖ζ k‖) atTop (𝓝 1)) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (_hint : Tendsto (fun k => (1 - ‖ζ k‖) * R k) atTop atTop) : False := by
  classical
  -- `R k → ∞`
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hεR
    filter_upwards [hεR.eventually_ge_atTop 1, hε0.eventually (ge_mem_nhds one_pos)]
      with k hk1 hk2
    have hRpos : 0 < R k := by
      by_contra h; push_neg at h
      have : ε k * R k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hε k).le h
      linarith
    calc ε k * R k ≤ 1 * R k := mul_le_mul_of_nonneg_right hk2 hRpos.le
      _ = R k := one_mul _
  -- a convergent subsequence of `ζ`
  obtain ⟨zs, hzs, ψ, hψ, hζψ⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun k => hζ k)
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hzs1 : ‖zs‖ = 1 := by
    have h1 : Tendsto (fun k => ‖ζ (ψ k)‖) atTop (𝓝 ‖zs‖) := hζψ.norm
    exact tendsto_nhds_unique h1 (hζ1.comp hψt)
  -- `p (ψ k) → zs`
  have hpζ0 : Tendsto (fun k => ‖p k - ζ k‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hinv
    filter_upwards [hR.eventually_gt_atTop 0] with k hk
    have h := (le_div_iff₀ hk).2 (hp k).2
    simpa [one_div] using h
  have hpψ : Tendsto (fun k => p (ψ k)) atTop (𝓝 zs) := by
    have h1 : Tendsto (fun k => p (ψ k) - ζ (ψ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hpζ0.comp hψt)
    simpa using h1.add hζψ
  -- `|∇(u k)(p k)| → ∞`
  have hgr : Tendsto (fun k => gradNorm H (u k) (p k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (hR.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    linarith [hpR k]
  -- the singular set of the subsequence
  obtain ⟨φ, hφ, γ, hγ, Γ, hΓD, hbd, hconc⟩ :=
    exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk H hH J hJ P e z₀ he K hK hK₁
      hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ (fun k => u (ψ k)) (fun k => c (ψ k))
      (fun k => hu (ψ k)) (fun k => hc (ψ k)) (fun k => hc₁ (ψ k)) (fun k => hc₂ (ψ k))
      (fun k => hc₃ (ψ k))
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  set v : ℕ → ℂ → V 1 := fun j => u (ψ (φ j)) with hv
  have hpv : Tendsto (fun j => p (ψ (φ j))) atTop (𝓝 zs) := hpψ.comp hφt
  have hgv : Tendsto (fun j => gradNorm H (v j) (p (ψ (φ j)))) atTop atTop :=
    hgr.comp (hψt.comp hφt)
  -- a ball around `zs` meeting `Γ` at most in `zs`
  have hfin : (↑(Γ.erase zs) : Set ℂ).Finite := (Γ.erase zs).finite_toSet
  have hopen : IsOpen (↑(Γ.erase zs) : Set ℂ)ᶜ := hfin.isClosed.isOpen_compl
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hopen zs (by simp)
  have hball : ∀ y ∈ ball zs r, y ∈ Γ → y = zs := by
    intro y hy hyΓ
    by_contra hne
    exact hrb hy (by simp [hne, hyΓ])
  -- `zs ∈ Γ`
  have hzsΓ : zs ∈ Γ := by
    by_contra hzn
    set Kc : Set ℂ := closedBall (0 : ℂ) 1 ∩ closedBall zs (r / 2) with hKc
    have hKcc : IsCompact Kc := (isCompact_closedBall _ _).inter_right isClosed_closedBall
    have hKcs : Kc ⊆ closedBall 0 1 \ ↑Γ := by
      intro y hy
      refine ⟨hy.1, fun hyΓ => ?_⟩
      have hyb : y ∈ ball zs r := by
        have := hy.2; rw [mem_closedBall] at this; rw [mem_ball]; linarith
      exact hzn (hball y hyb hyΓ ▸ hyΓ)
    obtain ⟨M, hM⟩ := hbd Kc hKcc hKcs
    have hev : ∀ᶠ j in atTop, p (ψ (φ j)) ∈ closedBall zs (r / 2) :=
      hpv.eventually (closedBall_mem_nhds zs (by linarith))
    obtain ⟨j, hj1, hj2⟩ := (hev.and (hgv.eventually_gt_atTop M)).exists
    have hpb := (hp (ψ (φ j))).1
    have := hM j (p (ψ (φ j))) ⟨⟨ball_subset_closedBall hpb, hj1⟩, hpb⟩
    simp only [hv] at hj2
    linarith
  -- the boundary point as a parameter
  obtain ⟨t₀, ht₀⟩ := gbq_exists_ccwLoop_eq zs hzs1
  -- the normalization gap
  obtain ⟨δ, hδ, hN⟩ := exists_pos_not_sameLeaf_of_short_interval H hH J hJ P e z₀ he K hK hK₁ hK₀
    q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃
  -- the leaf cover near `zs`
  have hbd' : ∃ r > 0, ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (v k) z ≤ M := by
    refine ⟨r, hr, fun Kc hKc hsub => hbd Kc hKc fun y hy => ?_⟩
    have h := hsub hy
    rw [ht₀] at h
    refine ⟨h.1.1, fun hyΓ => h.2 ?_⟩
    exact hball y h.1.2 hyΓ
  have hconc' : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (v k) := by
    rw [ht₀]; exact hconc zs hzsΓ
  have hcov := eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates H hH J hJ P e z₀ he K hK
    hK₁ hK₀ v (fun j => c (ψ (φ j))) (fun j => hu (ψ (φ j))) (fun j => hc (ψ (φ j))) t₀ γ hγ
    hbd' hconc' δ hδ
  obtain ⟨j, θ, hθ⟩ := hcov.exists
  obtain ⟨s, hs, hns⟩ := hN (u (ψ (φ j))) (c (ψ (φ j))) (hu _) (hc _) (hc₁ _) (hc₂ _) (hc₃ _) t₀ θ
  obtain ⟨t, ht, hst⟩ := hθ s hs
  exact hns t ht hst

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1)
    (hζ1 : Tendsto (fun k => ‖ζ k‖) atTop (𝓝 1)) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (hint : Tendsto (fun k => (1 - ‖ζ k‖) * R k) atTop atTop) : False :=
  gbq_main H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc hc₁ hc₂ hc₃ ζ hζ hζ1 R ε hε hε0 hεR hloc p hp hpR hint
