-- Prove2me | solution 1 for FoundationsML.ModelSelection.classification_calibrated_convex_phi_deriv_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:54:43.94738+00:00
-- url     : https://prove2.me/submissions/2f7a5b2b-cf8c-4f30-abfe-fa59d1a68bb1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection Filter Topology

theorem solution (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (hcal : ∀ p : ℝ, 1 / 2 < p → p ≤ 1 → ∃ u₀ > 0, p * Φ (-u₀) + (1 - p) * Φ u₀ < Φ 0) :
    ∃ d > 0, HasDerivAt Φ d 0 := by
  set s : ℝ → ℝ := fun t => (Φ t - Φ 0) / t with hs
  have smono : ∀ x y, x ≠ 0 → y ≠ 0 → x ≤ y → s x ≤ s y := by
    intro x y hx hy hxy
    have := hΦconv.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y) hx hy hxy
    simpa [s] using this
  have hMR : MonotoneOn s (Set.Ioi 0) := fun x hx y hy hxy =>
    smono x y (ne_of_gt hx) (ne_of_gt hy) hxy
  have hML : MonotoneOn s (Set.Iio 0) := fun x hx y hy hxy =>
    smono x y (ne_of_lt hx) (ne_of_lt hy) hxy
  have hbddR : BddBelow (s '' Set.Ioi 0) := by
    refine ⟨s (-1), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : (0 : ℝ) < y := hy
    exact smono (-1) y (by norm_num) hy'.ne' (by linarith)
  have hbddL : BddAbove (s '' Set.Iio 0) := by
    refine ⟨s 1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y < (0 : ℝ) := hy
    exact smono y 1 hy'.ne (by norm_num) (by linarith)
  set R := sInf (s '' Set.Ioi 0) with hRdef
  set L := sSup (s '' Set.Iio 0) with hLdef
  have hRt : Tendsto s (𝓝[>] 0) (𝓝 R) := hMR.tendsto_nhdsGT hbddR
  have hLt : Tendsto s (𝓝[<] 0) (𝓝 L) := hML.tendsto_nhdsLT hbddL
  have hRle : ∀ u > 0, R ≤ s u := fun u hu => csInf_le hbddR ⟨u, hu, rfl⟩
  have hLge : ∀ u < 0, s u ≤ L := fun u hu => le_csSup hbddL ⟨u, hu, rfl⟩
  have hLR : L ≤ R := by
    apply csSup_le (Set.Nonempty.image _ ⟨-1, by norm_num⟩)
    rintro _ ⟨y, hy, rfl⟩
    apply le_csInf (Set.Nonempty.image _ ⟨1, by norm_num⟩)
    rintro _ ⟨z, hz, rfl⟩
    have hy' : y < (0 : ℝ) := hy
    have hz' : (0 : ℝ) < z := hz
    exact smono y z hy'.ne hz'.ne' (by linarith)
  have key : ∀ p : ℝ, 1 / 2 < p → p ≤ 1 → (1 - p) * R < p * L := by
    intro p hp1 hp2
    obtain ⟨u, hu, hlt⟩ := hcal p hp1 hp2
    have hu0 : u ≠ 0 := hu.ne'
    have e1 : Φ (-u) = Φ 0 + (-u) * s (-u) := by
      simp only [s]; field_simp; ring
    have e2 : Φ u = Φ 0 + u * s u := by
      simp only [s]; field_simp; ring
    rw [e1, e2] at hlt
    have hprod : u * ((1 - p) * s u - p * s (-u)) < 0 := by
      have : p * (Φ 0 + -u * s (-u)) + (1 - p) * (Φ 0 + u * s u) - Φ 0 =
        u * ((1 - p) * s u - p * s (-u)) := by ring
      linarith
    have h1 : (1 - p) * s u < p * s (-u) := by
      by_contra hc; push Not at hc
      have := mul_nonneg hu.le (sub_nonneg.mpr hc)
      linarith
    have h2 : (1 - p) * R ≤ (1 - p) * s u :=
      mul_le_mul_of_nonneg_left (hRle u hu) (by linarith)
    have h3 : p * s (-u) ≤ p * L :=
      mul_le_mul_of_nonneg_left (hLge (-u) (by linarith)) (by linarith)
    linarith
  have hRL : R ≤ L := by
    by_contra hlt
    push Not at hlt
    set M := |R| + |L| + 1 with hM
    have hMpos : 0 < M := by positivity
    obtain ⟨δ, hδpos, hδle, hδle2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ (R - L) / (2 * M) :=
      ⟨min (1 / 2) ((R - L) / (2 * M)), lt_min (by norm_num) (div_pos (by linarith) (by positivity)),
        min_le_left _ _, min_le_right _ _⟩
    have hk := key (1 / 2 + δ) (by linarith) (by linarith)
    have hRL' : R + L ≤ M - 1 := by
      have := le_abs_self R; have := le_abs_self L; linarith
    have hδM : δ * (2 * M) ≤ R - L := by rwa [le_div_iff₀ (by positivity)] at hδle2
    have : δ * (R + L) ≤ δ * (M - 1) := mul_le_mul_of_nonneg_left hRL' hδpos.le
    nlinarith
  have hLeq : L = R := le_antisymm hLR hRL
  have hpos : 0 < L := by have := key 1 (by norm_num) le_rfl; simpa using this
  refine ⟨R, by linarith, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope Φ 0 = s := by
    funext t; simp [slope, s, div_eq_inv_mul]
  rw [hslope, ← nhdsLT_sup_nhdsGT]
  rw [hLeq] at hLt
  exact hLt.sup hRt
