-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_regularity_from_finite_tail_approximations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:10:44.643085+00:00
-- url     : https://prove2.me/submissions/5f7bd512-2c94-4cd6-beb0-a238aa68b328

import Theorems.hex_fa.hex_bf.Thm_LoeffenRenaud2010_Bridges_analytic_renewal_scale_candidate
import Theorems.hex_e0.hex_5c.Thm_LoeffenRenaud2010_Bridges_positive_bounded_log_convex_tilt_integrable
import Theorems.hex_43.hex_a3.Thm_LoeffenRenaud2010_Bridges_log_convex_renewal_kernel
import Theorems.hex_61.hex_c9.Thm_LoeffenRenaud2010_Bridges_monotone_scale_laplace_convergence
import Theorems.hex_78.hex_62.Thm_LoeffenRenaud2010_Bridges_convex_scale_slopes_limit_regularity
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Order.Field

open Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution (T : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (ψ W : ℝ → ℝ) (q s : ℝ)
    (hq : 0 ≤ q) (hs : 0 < s)
    (hC : ContinuousOn W (Ioi 0)) (hW : ∀ x > 0, 0 ≤ W x)
    (hT : ∀ n, (∀ x ≥ 0, 0 ≤ T n x) ∧ (∃ B, ∀ x > 0, T n x ≤ B) ∧
      LoeffenRenaud2010.LogConvex (T n))
    (hLap : ∀ θ ≥ s, q < ψ θ ∧ IntegrableOn (fun y => Real.exp (-θ*y)*W y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = (ψ θ-q)⁻¹)
    (hApprox : ∀ θ > 0, Tendsto (fun n => θ*(d n-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y)))
      atTop (𝓝 (ψ θ))) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  let p := fun n θ => θ*(d n-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y))
  have hP (θ : ℝ) (hθ : 0 < θ) : Tendsto (fun n => p n θ) atTop (𝓝 (ψ θ)) :=
    hApprox θ hθ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 (hP s hs)).1 q (hLap s le_rfl).1)
  let f := fun n (x : ℝ) => (q+T (n+N) x)/d (n+N)
  have hd (n : ℕ) : 0 < d (n+N) := by
    have H := hN (n+N) (Nat.le_add_left _ _)
    change q < s*(d (n+N)-(∫ y in Ioi (0 : ℝ), Real.exp (-s*y)*T (n+N) y)) at H
    have hm : 0 ≤ (∫ y in Ioi (0 : ℝ), Real.exp (-s*y)*T (n+N) y) :=
      setIntegral_nonneg measurableSet_Ioi (fun y hy => mul_nonneg (Real.exp_nonneg _) ((hT (n+N)).1 y hy.le))
    exact hm.trans_lt (sub_pos.mp (pos_of_mul_pos_right (hq.trans_lt H) hs.le))
  have hTZ (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
      IntegrableOn (fun y => Real.exp (-θ*y)*T n y) (Ioi 0) :=
    (LoeffenRenaud2010.Bridges.positive_bounded_log_convex_tilt_integrable (T n)
      (fun x hx => (hT n).1 x hx.le) (hT n).2.1 (hT n).2.2).2 θ hθ
  have K (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f n y) =
      (q/θ+(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T (n+N) y))/d (n+N) := by
    have hExp : (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)) = θ⁻¹ := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hθ)]
      simp [div_eq_mul_inv]
    simp_rw [show ∀ y, Real.exp (-θ*y)*f n y =
      (q*Real.exp (-θ*y)+Real.exp (-θ*y)*T (n+N) y)/d (n+N) from
      fun y => by dsimp [f]; ring]
    rw [integral_div,integral_add ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0).const_mul q)
      (hTZ (n+N) θ hθ),integral_const_mul,hExp,div_eq_mul_inv q]
  have hK (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
      d (n+N)*θ*(1-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f n y)) = p (n+N) θ-q := by
    rw [K n θ hθ]
    dsimp [p]
    field_simp [(hd n).ne',hθ.ne'] <;> ring
  have hSmall (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (h : q < p (n+N) θ) :
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*f n y) < 1 := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (mul_nonneg (hd n).le hθ.le)
    rw [hK n θ hθ]
    exact sub_pos.mpr h
  let U := fun n x => (∑' j : ℕ, LoeffenRenaud2010.renewalPower (f n) j x)/d (n+N)
  have hfPos (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f n x :=
    div_nonneg (add_nonneg hq ((hT (n+N)).1 x hx)) (hd n).le
  have hfc (n : ℕ) : LoeffenRenaud2010.LogConvex (f n) :=
    LoeffenRenaud2010.Bridges.log_convex_renewal_kernel (T (n+N)) q (d (n+N)) hq (hd n) (hT (n+N)).2.2
  have hbound (n : ℕ) : ∃ B, ∀ x > 0, f n x ≤ B := by
    obtain ⟨B,hB⟩ := (hT (n+N)).2.1
    exact ⟨(q+B)/d (n+N),fun x hx => div_le_div_of_nonneg_right
      (add_le_add_right (hB x hx) q) (hd n).le⟩
  have hU (n : ℕ) := by
    obtain ⟨hm,hIF⟩ := LoeffenRenaud2010.Bridges.positive_bounded_log_convex_tilt_integrable
      (f n) (fun x hx => hfPos n x hx.le) (hbound n) (hfc n)
    exact LoeffenRenaud2010.Bridges.analytic_renewal_scale_candidate (f n) (d (n+N)) (hd n)
      (hfPos n) hm (hfc n) (hbound n) ⟨0,hIF⟩
  have hμ (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (hqθ : q < p (n+N) θ) :
      IntegrableOn (fun y => Real.exp (-θ*y)*U n y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*U n y) = (p (n+N) θ-q)⁻¹ := by
    obtain ⟨_,hIF⟩ := LoeffenRenaud2010.Bridges.positive_bounded_log_convex_tilt_integrable
      (f n) (fun x hx => hfPos n x hx.le) (hbound n) (hfc n)
    obtain ⟨hi,he⟩ := (hU n).2.2.2.2.2 θ hθ (hIF θ hθ) (hSmall n θ hθ hqθ)
    exact ⟨hi,he.trans (congrArg (fun x : ℝ => x⁻¹) (hK n θ hθ))⟩
  have hTail (θ : ℝ) (hθ : 0 < θ) :
      Tendsto (fun n => p (n+N) θ) atTop (𝓝 (ψ θ)) := by
    have he : Tendsto (fun n : ℕ => n+N) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      exact (eventually_ge_atTop k).mono (fun n hn => hn.trans (Nat.le_add_right _ _))
    exact (hP θ hθ).comp he
  have hUL (k : ℕ) : Tendsto (fun n => ∫ y in Ioi (0 : ℝ),Real.exp (-(s+(k : ℝ))*y)*U n y)
    atTop (𝓝 (∫ y in Ioi (0 : ℝ),Real.exp (-(s+(k : ℝ))*y)*W y)) := by
    let θ := s+(k : ℝ)
    have hθ : s ≤ θ := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hθ' := hs.trans_le hθ
    obtain ⟨hψ,_,hEq⟩ := hLap θ hθ
    change Tendsto (fun n => ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*U n y)
      atTop (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y))
    rw [hEq]
    apply ((hTail θ hθ').sub_const q).inv₀ (sub_ne_zero.mpr hψ.ne')
      |>.congr'
    exact ((tendsto_order.1 (hTail θ hθ')).1 q hψ).mono (fun n hn => (hμ n θ hθ' hn).2.symm)
  have hWs := LoeffenRenaud2010.Bridges.monotone_scale_laplace_convergence U W s hC
    (fun n => (hU n).1.mono Ioi_subset_Ici_self) hW (fun n x hx => (hU n).2.2.1 x hx.le)
    (fun n => (hU n).2.1.mono Ioi_subset_Ici_self) (hLap s le_rfl).2.1
    (fun n => (hμ n s hs (hN (n+N) (Nat.le_add_left _ _))).1)
    (by rw [(hLap s le_rfl).2.2]; exact inv_pos.mpr (sub_pos.mpr (hLap s le_rfl).1)) hUL
  exact LoeffenRenaud2010.Bridges.convex_scale_slopes_limit_regularity U W hWs
    (fun n => (hU n).2.2.2.1) (fun n => (hU n).2.2.2.2.1)
