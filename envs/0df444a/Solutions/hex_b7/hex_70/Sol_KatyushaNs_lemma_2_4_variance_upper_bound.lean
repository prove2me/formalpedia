-- Prove2me | solution 1 for KatyushaNs.lemma_2_4_variance_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:45:53.282998+00:00
-- url     : https://prove2.me/submissions/0869c504-e82f-4d4d-a798-a7e6e2ea3cb5

import Definitions.hex_07.hex_63.Def_KatyushaNs_IsConvexLSmooth
import Definitions.hex_77.hex_61.Def_KatyushaNs_favg
import Definitions.hex_03.hex_2b.Def_KatyushaNs_svrgEst

open KatyushaNs
open scoped RealInnerProductSpace

private lemma hasDerivAt_segment {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (a b : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (AffineMap.lineMap a b s))
      ⟪gradient f (AffineMap.lineMap a b t), b - a⟫ t := by
  have hline : HasDerivAt (fun s : ℝ => AffineMap.lineMap a b s) (b - a) t := by
    simpa only [AffineMap.lineMap_apply_module', one_smul] using
      ((hasDerivAt_id' t).smul_const (b - a)).add_const a
  rw [inner_gradient_left]
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hline

private lemma supporting_plane {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (a b : EuclideanSpace ℝ (Fin d)) :
    f a + ⟪gradient f a, b - a⟫ ≤ f b := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => f (AffineMap.lineMap a b t)) := by
    simpa only [Set.preimage_univ, Function.comp_def] using hc.comp_affineMap (AffineMap.lineMap a b)
  have hs := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (hasDerivAt_segment hf a b 0)
  simp only [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at hs
  linarith

private lemma smooth_upper {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexLSmooth L f) (a b : EuclideanSpace ℝ (Fin d)) :
    f b ≤ f a + ⟪gradient f a, b - a⟫ + L / 2 * ‖b - a‖ ^ 2 := by
  let line := AffineMap.lineMap (k := ℝ) a b
  let c := ⟪gradient f a, b - a⟫
  let k := L / 2 * ‖b - a‖ ^ 2
  let r (t : ℝ) := f (line t) - t * c - k * t ^ 2
  have hderiv (t : ℝ) : HasDerivAt r
      (⟪gradient f (line t), b - a⟫ - c - k * (2 * t)) t := by
    have hlinear : HasDerivAt (fun s : ℝ => s * c) c t := by
      simpa using (hasDerivAt_id' t).mul_const c
    have hquad : HasDerivAt (fun s : ℝ => k * s ^ 2) (k * (2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_mul k
    exact ((hasDerivAt_segment hf.2.1 a b t).sub hlinear).sub hquad
  have hanti : AntitoneOn r (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (show Differentiable ℝ r from fun t => (hderiv t).differentiableAt).continuous.continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := (interior_subset (s := Set.Icc (0 : ℝ) 1) ht).1
      have hdist : ‖line t - a‖ = t * ‖b - a‖ := by
        simp [line, AffineMap.lineMap_apply_module', norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hinner := real_inner_le_norm (gradient f (line t) - gradient f a) (b - a)
      rw [inner_sub_left] at hinner
      have hlip := mul_le_mul_of_nonneg_right (hf.2.2 (line t) a) (norm_nonneg (b - a))
      rw [hdist] at hlip
      dsimp [c, k]
      calc
        _ ≤ L * (t * ‖b - a‖) * ‖b - a‖ - L / 2 * ‖b - a‖ ^ 2 * (2 * t) := by
          linarith [hinner.trans hlip]
        _ = 0 := by ring
  have hend := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [r, line] at hend
  dsimp [c, k] at hend
  linarith

private lemma gradient_gap_sq {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexLSmooth L f) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ^ 2 ≤
      2 * L * (f y - f x - ⟪gradient f x, y - x⟫) := by
  by_cases hL : 0 < L
  · let g := gradient f y - gradient f x
    let z := y + (-L⁻¹) • g
    have hz : z - y = (-L⁻¹) • g := add_sub_cancel_left _ _
    have hsplit : z - x = (z - y) + (y - x) := by abel
    have hsupport := supporting_plane hf.1 hf.2.1 x z
    have hupper := smooth_upper hf y z
    rw [hsplit, inner_add_right] at hsupport
    have hbound : 0 ≤ f y - f x - ⟪gradient f x, y - x⟫ +
        ⟪g, z - y⟫ + L / 2 * ‖z - y‖ ^ 2 := by
      dsimp [g]
      rw [inner_sub_left]
      linarith
    rw [hz, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hL.le)] at hbound
    have hstep : -L⁻¹ * ‖g‖ ^ 2 + L / 2 * (L⁻¹ * ‖g‖) ^ 2 =
        -(‖g‖ ^ 2 / (2 * L)) := by
      field_simp
      ring
    rw [norm_sub_rev]
    change ‖g‖ ^ 2 ≤ _
    rw [mul_comm (2 * L)]
    apply (div_le_iff₀ (show 0 < 2 * L by positivity)).mp
    linarith
  · have hnorm := hf.2.2 x y
    have hz : ‖gradient f x - gradient f y‖ = 0 :=
      le_antisymm (hnorm.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hL) (norm_nonneg _)))
        (norm_nonneg _)
    by_cases hxy : x = y
    · subst y
      simp
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hzero : L = 0 := le_antisymm (le_of_not_gt hL)
        (nonneg_of_mul_nonneg_left (hz ▸ hnorm) hpos)
      simp [hz, hzero]

private lemma gradient_favg {d n : ℕ} {fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Differentiable ℝ (fi i)) (z : EuclideanSpace ℝ (Fin d)) :
    gradient (favg fi) z = (n : ℝ)⁻¹ • ∑ i, gradient (fi i) z := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt ((n : ℝ)⁻¹ • fun y => ∑ i, fi i y) _ z
  simpa only [map_smul, map_sum, toDual_gradient] using
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf i z).hasFDerivAt)).const_smul (n : ℝ)⁻¹

theorem solution {d n : ℕ} {L : ℝ}
    {fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hfi : ∀ i, IsConvexLSmooth L (fi i))
    (xt x : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i, ‖svrgEst fi xt x i - gradient (favg fi) x‖ ^ 2 ≤
      2 * L * (favg fi xt - favg fi x - inner ℝ (gradient (favg fi) x) (xt - x)) := by
  by_cases hn : n = 0
  · subst n
    have hzero : favg fi = 0 := by ext; simp [favg]
    simp [hzero]
  let c := (n : ℝ)⁻¹
  let v (i : Fin n) := gradient (fi i) x - gradient (fi i) xt
  let m := c • ∑ i, v i
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcn : c * (n : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)
  have hg := gradient_favg (fun i => (hfi i).2.1)
  have hm : gradient (favg fi) x - gradient (favg fi) xt = m := by
    rw [hg x, hg xt, ← smul_sub, ← Finset.sum_sub_distrib]
  have herr (i : Fin n) : svrgEst fi xt x i - gradient (favg fi) x = v i - m := by
    rw [← hm]
    dsimp [svrgEst, v]
    abel
  have hcross : c * ∑ i, ⟪v i, m⟫ = ‖m‖ ^ 2 := by
    rw [← sum_inner, ← real_inner_smul_left]
    exact real_inner_self_eq_norm_sq m
  have hconst : c * ∑ _i : Fin n, ‖m‖ ^ 2 = ‖m‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hcn,
      one_mul]
  have hvar : c * ∑ i, ‖v i - m‖ ^ 2 ≤ c * ∑ i, ‖v i‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add, mul_sub,
      ← mul_assoc c 2, mul_comm c 2, mul_assoc 2, hcross, hconst]
    linarith [sq_nonneg ‖m‖]
  have havg : c * (∑ i, 2 * L * (fi i xt - fi i x - ⟪gradient (fi i) x, xt - x⟫)) =
      2 * L * (favg fi xt - favg fi x - ⟪gradient (favg fi) x, xt - x⟫) := by
    rw [← Finset.mul_sum, hg x, real_inner_smul_left, sum_inner]
    simp only [favg, Finset.sum_sub_distrib]
    dsimp [c]
    ring
  calc
    _ = c * ∑ i, ‖v i - m‖ ^ 2 := by simp only [herr, c]
    _ ≤ c * ∑ i, ‖v i‖ ^ 2 := hvar
    _ ≤ c * ∑ i, 2 * L * (fi i xt - fi i x - ⟪gradient (fi i) x, xt - x⟫) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => gradient_gap_sq (hfi i) x xt)) hc
    _ = _ := havg
