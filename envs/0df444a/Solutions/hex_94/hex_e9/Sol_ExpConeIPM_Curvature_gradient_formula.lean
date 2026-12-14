-- Prove2me | solution 1 for ExpConeIPM.Curvature.gradient_formula
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:40.285276+00:00
-- url     : https://prove2.me/submissions/9121e058-b1cc-45ce-ae09-740e65787bf0

import Mathlib
import Definitions.hex_f5.hex_8a.Def_ExpConeIPM_Curvature_ExpCone
import Definitions.hex_55.hex_d8.Def_ExpConeIPM_Curvature_NegativeCurvature

open scoped InnerProductSpace Topology
open Filter ExpConeIPM.Curvature

local notation "V" => EuclideanSpace ℝ (Fin 3)

private lemma domain_pos (x : V) (hx : x ∈ interior Kexp) :
    0 < x 0 ∧ 0 < x 1 ∧ 0 < psi x := by
  have shift (v : V) : ∃ t : ℝ, 0 < t ∧ x - t • v ∈ Kexp := by
    have ht : Tendsto (fun t : ℝ => x - t • v) (𝓝[>] 0) (𝓝 x) := by
      have hc : ContinuousAt (fun t : ℝ => x - t • v) 0 := by fun_prop
      simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    exact (hp.and (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have coord (i : Fin 3) (y : V) : ContinuousAt (fun z : V => z i) y :=
    (EuclideanSpace.proj i).continuous.continuousAt
  have h1 : 0 < x 1 := by
    obtain ⟨t, ht, hy⟩ := shift !₂[0, 1, 0]
    unfold Kexp at hy
    have hle := le_of_tendsto_of_tendsto_of_frequently (tendsto_const_nhds (x := (0 : ℝ)))
      (coord 1 _).tendsto ((mem_closure_iff_frequently.mp hy).mono fun _ h => h.2.le)
    simp at hle
    linarith
  have hlt : x 1 * Real.exp (x 2 / x 1) < x 0 := by
    obtain ⟨t, ht, hy⟩ := shift !₂[1, 0, 0]
    let y := x - t • !₂[1, 0, 0]
    have hn : y 1 ≠ 0 := by simpa [y] using h1.ne'
    have hc : ContinuousAt (fun z : V => z 1 * Real.exp (z 2 / z 1)) y :=
      (coord 1 y).mul ((coord 2 y).div (coord 1 y) hn).rexp
    unfold Kexp at hy
    have hle := le_of_tendsto_of_tendsto_of_frequently hc.tendsto (coord 0 y).tendsto
      ((mem_closure_iff_frequently.mp hy).mono fun _ h => h.1)
    simp [y] at hle
    linarith
  have h0 := (mul_pos h1 (Real.exp_pos _)).trans hlt
  refine ⟨h0, h1, sub_pos.mpr ?_⟩
  rw [mul_comm, ← div_lt_iff₀ h1, Real.lt_log_iff_exp_lt (div_pos h0 h1), lt_div_iff₀ h1]
  exact (mul_comm _ _).trans_lt hlt

theorem solution (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ interior Kexp) :
    gradient psi x = !₂[x 1 / x 0, Real.log (x 0 / x 1) - 1, -1] ∧
      gradient h x = -!₂[1 / x 0, 1 / x 1, 0] ∧
      gradient g x = -(1 / psi x) • gradient psi x ∧
      gradient barrier x = gradient g x + gradient h x := by
  obtain ⟨h0, h1, hp⟩ := domain_pos x hx
  let P : Fin 3 → V →L[ℝ] ℝ := EuclideanSpace.proj
  have d (i : Fin 3) : HasFDerivAt (fun y : V => y i) (P i) x := (P i).hasFDerivAt
  have d0 := (d 0).log h0.ne'
  have d1 := (d 1).log h1.ne'
  let L := (x 0)⁻¹ • P 0 - (x 1)⁻¹ • P 1
  have dl : HasFDerivAt (fun y : V => Real.log (y 0 / y 1)) L x := by
    apply (d0.sub d1).congr_of_eventuallyEq
    filter_upwards [(d 0).continuousAt.eventually_ne h0.ne',
      (d 1).continuousAt.eventually_ne h1.ne'] with y hy0 hy1
    exact Real.log_div hy0 hy1
  have dp : HasFDerivAt psi (x 1 • L + Real.log (x 0 / x 1) • P 1 - P 2) x :=
    ((d 1).mul dl).sub (d 2)
  have dh : HasFDerivAt h (-((x 0)⁻¹ • P 0) - (x 1)⁻¹ • P 1) x :=
    d0.neg.sub d1
  have dg : HasFDerivAt g (-((psi x)⁻¹ • fderiv ℝ psi x)) x :=
    (dp.differentiableAt.hasFDerivAt.log hp.ne').neg
  refine ⟨ext_inner_right ℝ fun v => ?_, ext_inner_right ℝ fun v => ?_,
    ext_inner_right ℝ fun v => ?_, ?_⟩
  · rw [inner_gradient_left, dp.fderiv]
    simp [L, P, PiLp.inner_apply, Fin.sum_univ_succ]
    field_simp
    ring
  · rw [inner_gradient_left, dh.fderiv, inner_neg_left]
    simp [P, PiLp.inner_apply, Fin.sum_univ_succ]
    ring
  · rw [inner_gradient_left, dg.fderiv, real_inner_smul_left, inner_gradient_left]
    simp
  · have db : HasFDerivAt barrier (fderiv ℝ g x + fderiv ℝ h x) x := by
      have heq : barrier = g + h := by
        funext y
        simp [barrier, g, h, psi, sub_eq_add_neg, add_assoc]
      rw [heq]
      exact dg.differentiableAt.hasFDerivAt.add dh.differentiableAt.hasFDerivAt
    unfold gradient
    rw [db.fderiv, map_add]
