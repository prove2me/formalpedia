-- Prove2me | solution 1 for SFTvsICL.proposition_g_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:15:38.166691+00:00
-- url     : https://prove2.me/submissions/06b28ce0-abdd-41f1-9249-3252d037b62f

import Mathlib

open Set

theorem solution (a b c d α : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hα : 0 < α) (hα1 : α ≤ 1) :
    let f : ℝ → ℝ := fun x => (a * x ^ α + b) / (c * x ^ α + d) ^ 2
    let Q : ℝ → ℝ := fun t => a * c ^ 2 * (α + 1) * t ^ 2 +
      2 * c * ((2 * α + 1) * b * c - 2 * a * α * d) * t + (α - 1) * d * (a * d - 2 * b * c)
    (∀ x : ℝ, 0 < x →
      HasDerivAt (deriv f) (α * x ^ (α - 2) / (c * x ^ α + d) ^ 4 * Q (x ^ α)) x) ∧
    (a * d / (b * c) ≤ min 2 ((2 * α + 1) / (2 * α)) → StrictConvexOn ℝ (Ici 0) f) := by
  intro f Q
  let D (x : ℝ) := α * x ^ (α-1) * (a*d-a*c*x^α-2*b*c) / (c*x^α+d)^3
  have one (x : ℝ) (hx : 0 < x) : HasDerivAt f (D x) x := by
    have h := Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
    have den : 0 < c*x^α+d := by positivity
    have p := ((h.const_mul a).add_const b).div (((h.const_mul c).add_const d).pow 2)
      (by dsimp; positivity)
    convert p using 1 <;> try rfl
    unfold D
    dsimp
    field_simp
    ring
  have two (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv f)
      (α * x ^ (α - 2) / (c * x ^ α + d) ^ 4 * Q (x ^ α)) x := by
    have hn : deriv f =ᶠ[nhds x] D := by
      filter_upwards [lt_mem_nhds hx] with y hy using (one y hy).deriv
    have h := Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
    have l := Real.hasDerivAt_rpow_const (p := α-1) (Or.inl hx.ne')
    have den : 0 < c*x^α+d := by positivity
    have p := ((l.const_mul α).mul (((h.const_mul (a*c)).const_sub (a*d)).sub_const (2*b*c))).div
      (((h.const_mul c).add_const d).pow 3) (by dsimp; positivity)
    apply HasDerivAt.congr_of_eventuallyEq _ hn
    convert p using 1 <;> try rfl
    unfold Q
    dsimp
    rw [show α-1-1 = α-2 by ring, Real.rpow_sub hx α 2, Real.rpow_two, Real.rpow_sub_one hx.ne']
    field_simp
    ring
  refine ⟨two, fun h => strictConvexOn_of_deriv2_pos (convex_Ici _) ?_ ?_⟩
  · intro x hx
    have hx' : 0 ≤ x := hx
    unfold f
    fun_prop (disch := first | positivity | grind)
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [Function.iterate_succ_apply', Function.iterate_one, (two x hx).deriv]
  obtain ⟨hl,hr⟩ := le_min_iff.mp h
  have h0 := (div_le_iff₀ (by positivity : 0 < b*c)).mp hl
  have h1 := (div_le_div_iff₀ (by positivity : 0 < b*c) (by positivity : 0 < 2*α)).mp hr
  have hlin : 0 ≤ (2*α+1)*b*c - 2*a*α*d := by linarith
  have hconst : 0 ≤ (α-1)*d*(a*d-2*b*c) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le) (by linarith)
  apply mul_pos (by positivity)
  unfold Q
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) hconst
