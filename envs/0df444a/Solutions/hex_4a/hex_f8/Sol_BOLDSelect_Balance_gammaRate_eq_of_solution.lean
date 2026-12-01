-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_eq_of_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:53:26.21052+00:00
-- url     : https://prove2.me/submissions/3ce5d1a7-595a-4dd1-b18d-8f63ffa39234

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

lemma min1_convex_tangent {f : ℝ → ℝ} {S : Set ℝ} (hc : ConvexOn ℝ S f) {w v d : ℝ} (hw : w ∈ S)
    (hv : v ∈ S) (hd : HasDerivAt f d w) : f w + d * (v - w) ≤ f v := by
  rcases lt_trichotomy w v with h | h | h
  · have := hc.le_slope_of_hasDerivAt hw hv h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · subst h; simp
  · have := hc.slope_le_of_hasDerivAt hv hw h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

lemma min1_rate_tangent {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (q c d : ℝ)
    (hdom : ∀ v ∈ uIcc c d, (v, q) ∈ effDom Fam x) {w v : ℝ} (hw : w ∈ uIcc c d)
    (hv : v ∈ uIcc c d) :
    (rateI Fam x w q).toReal + rateD Fam x w q * (v - w) ≤ (rateI Fam x v q).toReal := by
  have hc := rateI_toReal_convexOn Fam x q (hFam x q) (uIcc c d) (convex_uIcc c d)
    (fun v hv => interior_subset (hdom v hv))
  exact min1_convex_tangent hc hw hv
    (rateI_differentiableAt_of_mem_effDom Fam x w q (hFam x q) (hdom w hw)).hasDerivAt

lemma min1_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u q : ℝ)
    (h : (u, q) ∈ effDom Fam x) :
    rateE Fam x u q = ENNReal.ofReal (rateI Fam x u q).toReal := by
  unfold rateE
  exact EReal.toENNReal_of_ne_top (interior_subset h)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) (u : ℝ) (hu : u ∈ uIcc (θ x) (θ y))
    (heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0) :
    gammaRate Fam N θ x y =
      (N x : ℝ≥0∞) * rateE Fam x u (θ x) + (N y : ℝ≥0∞) * rateE Fam y u (θ y) := by
  have hdx : ∀ v ∈ uIcc (θ x) (θ y), (v, θ x) ∈ effDom Fam x := fun v hv =>
    hΘ.2.2 x y (θ x) hx (θ y) hy v hv
  have hdy : ∀ v ∈ uIcc (θ x) (θ y), (v, θ y) ∈ effDom Fam y := fun v hv =>
    hΘ.2.2 y x (θ y) hy (θ x) hx v (by rwa [uIcc_comm])
  have hix := (hΘ.2.1 x _ hx); have hiy := (hΘ.2.1 y _ hy)
  refine le_antisymm (gammaRate_le_of_mem_uIcc Fam N θ x y (hFam _ _) hix.1 hix.2 (hFam _ _)
    hiy.1 hiy.2 hdx hdy u hu) ?_
  obtain ⟨hrm, -⟩ := root_spec Fam N θ x y (hFam _ _) hix.1 hix.2 (hFam _ _) hiy.1 hiy.2 hdx hdy
  set r := root Fam N θ x y
  have t1 := min1_rate_tangent Fam hFam x (θ x) (θ x) (θ y) hdx hu hrm
  have t2 := min1_rate_tangent Fam hFam y (θ y) (θ x) (θ y) hdy hu hrm
  have n1 : 0 ≤ (rateI Fam x r (θ x)).toReal := EReal.toReal_nonneg (rateI_nonneg Fam x _ _ (hFam _ _))
  have n2 : 0 ≤ (rateI Fam y r (θ y)).toReal := EReal.toReal_nonneg (rateI_nonneg Fam y _ _ (hFam _ _))
  have n3 : 0 ≤ (rateI Fam x u (θ x)).toReal := EReal.toReal_nonneg (rateI_nonneg Fam x _ _ (hFam _ _))
  have n4 : 0 ≤ (rateI Fam y u (θ y)).toReal := EReal.toReal_nonneg (rateI_nonneg Fam y _ _ (hFam _ _))
  have hNx : (0 : ℝ) ≤ N x := Nat.cast_nonneg _
  have hNy : (0 : ℝ) ≤ N y := Nat.cast_nonneg _
  have key : (N x : ℝ) * (rateI Fam x u (θ x)).toReal + (N y : ℝ) * (rateI Fam y u (θ y)).toReal
      ≤ (N x : ℝ) * (rateI Fam x r (θ x)).toReal + (N y : ℝ) * (rateI Fam y r (θ y)).toReal := by
    have h1 := mul_le_mul_of_nonneg_left t1 hNx
    have h2 := mul_le_mul_of_nonneg_left t2 hNy
    have h3 : (N x : ℝ) * (rateD Fam x u (θ x) * (r - u)) + (N y : ℝ) * (rateD Fam y u (θ y) * (r - u))
        = ((N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y)) * (r - u) := by ring
    rw [heq, zero_mul] at h3
    nlinarith
  unfold gammaRate
  rw [min1_rateE Fam x r _ (hdx r hrm), min1_rateE Fam y r _ (hdy r hrm),
    min1_rateE Fam x u _ (hdx u hu), min1_rateE Fam y u _ (hdy u hu)]
  rw [← ENNReal.ofReal_natCast (N x), ← ENNReal.ofReal_natCast (N y),
    ← ENNReal.ofReal_mul hNx, ← ENNReal.ofReal_mul hNx, ← ENNReal.ofReal_mul hNy,
    ← ENNReal.ofReal_mul hNy, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal key
