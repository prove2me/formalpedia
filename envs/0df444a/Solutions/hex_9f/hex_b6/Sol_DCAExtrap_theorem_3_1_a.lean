-- Prove2me | solution 1 for DCAExtrap.theorem_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:29:11.174456+00:00
-- url     : https://prove2.me/submissions/d5eeefa7-cd96-475c-bb88-0ac8a5903b88

import Mathlib
import Definitions.hex_ff.hex_8b.Def_DCAExtrap_Assumption1
import Definitions.hex_3c.hex_73.Def_DCAExtrap_IsDCAeRun

open scoped InnerProductSpace
open Filter Topology DCAExtrap

namespace DCAExtrapThm31a

lemma slope_ge {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * c ≤ γ t - γ 0) : c ≤ D := by
  have ht := hγ.tendsto_slope_zero_right
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [le_inv_mul_iff₀ htm.1]
  exact h t htm

lemma slope_le {γ : ℝ → ℝ} {D c : ℝ} (hγ : HasDerivAt γ D 0)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t - γ 0 ≤ t * c) : D ≤ c := by
  have ht := hγ.tendsto_slope_zero_right
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t htm
  simp only [zero_add, smul_eq_mul]
  rw [inv_mul_le_iff₀ htm.1]
  exact h t htm

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hψ : HasFDerivAt ψ ψ' y) (d : E) :
    HasDerivAt (fun t : ℝ => ψ (y + t • d)) (ψ' d) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have h2 : HasFDerivAt ψ ψ' (y + (0 : ℝ) • d) := by simpa using hψ
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma convex_first_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {ψ' : E →L[ℝ] ℝ} {y : E} (hc : ConvexOn ℝ Set.univ ψ)
    (hψ : HasFDerivAt ψ ψ' y) (z : E) : ψ y + ψ' (z - y) ≤ ψ z := by
  have := slope_le (c := ψ z - ψ y) (line_deriv hψ (z - y)) (by
    intro t ht
    have hconv := hc.2 (Set.mem_univ y) (Set.mem_univ z) (show 0 ≤ 1 - t by linarith [ht.2])
      ht.1.le (by ring)
    have heq : (1 - t) • y + t • z = y + t • (z - y) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq] at hconv
    simp only [smul_eq_mul, zero_smul, add_zero] at hconv ⊢
    linarith)
  linarith

lemma inner_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (y d : E) : ⟪gradient φ y, d⟫_ℝ = fderiv ℝ φ y d := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

end DCAExtrapThm31a

open DCAExtrapThm31a in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) (k : ℕ) :
    objF f g h (x (k + 1)) + ((L * bregman φ (x k) (x (k + 1)) : ℝ) : EReal) ≤
      objF f g h (x k) + ((δ * L * bregman φ (prev x k) (x k) : ℝ) : EReal) := by
  set y := extrap x β k with hy
  set xp := x (k + 1) with hxp
  set x0 := x k with hx0
  set v := L • gradient φ y - gradient f y + ξ k with hv
  have hmin := hrun.isMin k
  rw [← hy] at hmin
  have hfd : Differentiable ℝ f := hA1.f_contDiff.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable one_ne_zero
  obtain ⟨hgbot, -, -, hgconv⟩ := hA1.g_properClosedConvex
  -- case g x0 = ⊤
  by_cases hgx : g x0 = ⊤
  · have : objF f g h x0 = ⊤ := by
      simp [objF, hgx]
    rw [this, EReal.top_add_coe]
    exact le_top
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g x0 = b := ⟨(g x0).toReal, (EReal.coe_toReal hgx (hgbot _)).symm⟩
  have hm0 := isMinOn_iff.mp hmin x0 (Set.mem_univ _)
  simp only [objG] at hm0
  rw [← hxp] at hm0
  have hgxp : g xp ≠ ⊤ := by
    intro htop
    rw [htop, hb] at hm0
    rw [EReal.coe_add_top, EReal.top_sub_coe] at hm0
    rw [← EReal.coe_add, ← EReal.coe_sub] at hm0
    exact EReal.coe_ne_top _ (top_le_iff.mp hm0)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g xp = a := ⟨(g xp).toReal, (EReal.coe_toReal hgxp (hgbot _)).symm⟩
  -- (A) three-point inequality from minimality along the segment
  have hA : a - b + ⟪v, x0 - xp⟫_ℝ ≤ L * fderiv ℝ φ xp (x0 - xp) := by
    have hd := line_deriv ((hφd xp).hasFDerivAt.const_mul L) (x0 - xp)
    refine slope_ge (γ := fun t : ℝ => L * φ (xp + t • (x0 - xp))) (by simpa using hd) ?_
    intro t ht
    have hut := isMinOn_iff.mp hmin (xp + t • (x0 - xp)) (Set.mem_univ _)
    simp only [objG] at hut
    rw [← hxp] at hut
    have hepi : (1 - t) • (xp, a) + t • (x0, b) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
      hgconv (by simp [ha]) (by simp [hb]) (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
        (by ring)
    have heq : (1 - t) • xp + t • x0 = xp + t • (x0 - xp) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, heq] at hepi
    rw [ha] at hut
    have h2 : ((L * φ (xp + t • (x0 - xp)) : ℝ) : EReal) + g (xp + t • (x0 - xp)) -
        ((⟪v, xp + t • (x0 - xp)⟫_ℝ : ℝ) : EReal) ≤
        (((L * φ (xp + t • (x0 - xp))) + ((1 - t) * a + t * b) -
          ⟪v, xp + t • (x0 - xp)⟫_ℝ : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_add]
      exact EReal.sub_le_sub (add_le_add_right hepi _) le_rfl
    have h3 := hut.trans h2
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h3
    simp only [zero_smul, add_zero, inner_add_right, inner_smul_right] at h3 ⊢
    nlinarith
  -- (B) convexity of Lφ - f at y
  have hB := convex_first_order hA1.convex_Lφ_sub_f
    (((hφd y).hasFDerivAt.const_mul L).sub (hfd y).hasFDerivAt) xp
  -- (C) convexity of lφ + f at y
  have hC := convex_first_order hA1.convex_lφ_add_f
    (((hφd y).hasFDerivAt.const_mul l).add (hfd y).hasFDerivAt) x0
  -- (D) subgradient of h
  have hD := ((hrun.ξ_mem k).2 xp)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← hx0] at hD
  -- (E) extrapolation condition
  have hE := hrun.extrap_cond k
  rw [← hy, ← hx0] at hE
  -- reduce goal to reals
  have hobj : ∀ z (c : ℝ), g z = (c : EReal) → objF f g h z = ((f z + c - h z : ℝ) : EReal) := by
    intro z c hc
    simp [objF, hc, EReal.coe_add, EReal.coe_sub]
  rw [hobj xp a ha, hobj x0 b hb, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at hB hC
  simp only [bregman] at hE ⊢
  simp only [← inner_grad] at hA hB hC hE ⊢
  simp only [hv, inner_add_left, inner_sub_left, inner_smul_left, inner_sub_right,
    RCLike.conj_to_real] at hA hB hC hD hE ⊢
  nlinarith
