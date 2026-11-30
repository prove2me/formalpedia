-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:34:50.226693+00:00
-- url     : https://prove2.me/submissions/948af628-643d-4ecc-b123-cd01da18b85d

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem
import Definitions.hex_10.hex_20.Def_PDSmooth_Framework_Supplement_Alg2

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

/-- Theorem 5.3, p. 26 (§5.4, `μ > 0`): for a run of Algorithm 2 and any `t ≥ 0`, with
`e(u_{t+1}) = ĝ_{t+1} − ∇h(u_{t+1})` (5.37), `G_t = L_h(w_{t+1} − u_{t+1})` and
`Ḡ_t = (A_tμ + L̄)α_{t+1}⁻¹(∇ω(ū_{t+1}) − ∇ω(w_{t+1}))` (5.38): if `‖Ḡ_t‖²_* + ‖G_t‖² ≤ μϵ/3` and
`‖e(u_{t+1})‖_* ≤ √(μϵ/3)` (5.39), then `P(w_{t+1}) − P* ≤ ϵ`; `P*` is the minimum of `P` on `U`, and
the bound is stated against every `x ∈ U`. -/
theorem solution {UU : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    (hμ : 0 < μ)
    (Lbar : ℝ) (α δ hhat : ℕ → ℝ) (ghat s : ℕ → UU →L[ℝ] ℝ) (u ubar z w : ℕ → UU)
    (hrun : IsAlg2Run U Wo ζ ω μ Lh Lbar α δ hhat ghat s u ubar z w) (ε : ℝ) :
    ∀ t : ℕ,
      ‖((accW α t * μ + Lbar) * (α (t + 1))⁻¹) • (fderiv ℝ ω (ubar (t + 1)) - fderiv ℝ ω (w (t + 1)))‖ ^ 2
          + ‖Lh • (w (t + 1) - u (t + 1))‖ ^ 2 ≤ μ * ε / 3 →
      ‖ghat (t + 1) - fderiv ℝ h (u (t + 1))‖ ≤ Real.sqrt (μ * ε / 3) →
      ∀ x ∈ U, Pobj h ζ ω μ (w (t + 1)) - Pobj h ζ ω μ x ≤ ε := by
        have hA : ∀ t : ℕ, 0 < accW α t := by
          intro t
          unfold accW
          exact Finset.sum_pos (fun i _ => hrun.α_pos i) ⟨0, by simp⟩
        have hτ0 : ∀ t, 0 ≤ avgW α t := fun t => (div_pos (hrun.α_pos t) (hA t)).le
        have hτ1 : ∀ t, avgW α t ≤ 1 := by
          intro t
          unfold avgW
          rw [div_le_one (hA t)]
          unfold accW
          exact Finset.single_le_sum (f := α) (fun i _ => (hrun.α_pos i).le) (by simp)
        have hcomb : ∀ t, ∀ x ∈ U, ∀ y ∈ U,
            (1 - avgW α t) • x + avgW α t • y ∈ U := by
          intro t x hx y hy
          exact hS.U_convex hx hy (by linarith [hτ1 t]) (hτ0 t) (by ring)
        have hz : ∀ t, z t ∈ U := by
          intro t
          induction t with
          | zero => exact hrun.z_zero.1.1
          | succ n ih =>
            rw [hrun.z_succ n]
            exact hcomb _ _ ih _ (hrun.w_succ n).1.1
        intro t hG he x hx
        have hv : u (t + 1) ∈ U := by
          rw [hrun.u_succ t]
          exact hcomb _ _ (hz t) _ (hrun.ubar_succ t).1.1
        obtain ⟨⟨hwU, hwW⟩, hopt⟩ := hrun.w_succ t
        have ha := hrun.α_pos (t + 1)
        -- one-sided directional derivative
        have hslope : ∀ f : UU → ℝ, DifferentiableAt ℝ f (w (t + 1)) →
            Filter.Tendsto (fun r : ℝ => r⁻¹ * (f (w (t + 1) + r • (x - w (t + 1))) - f (w (t + 1))))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f (w (t + 1)) (x - w (t + 1)))) := by
          intro f hd
          have hline : HasDerivAt (fun r : ℝ => w (t + 1) + r • (x - w (t + 1))) (x - w (t + 1)) 0 := by
            simpa using ((hasDerivAt_id (0:ℝ)).smul_const (x - w (t + 1))).const_add (w (t + 1))
          have hder : HasDerivAt (fun r : ℝ => f (w (t + 1) + r • (x - w (t + 1))))
              (fderiv ℝ f (w (t + 1)) (x - w (t + 1))) 0 := by
            have h0 : HasFDerivAt f (fderiv ℝ f (w (t + 1))) (w (t + 1) + (0:ℝ) • (x - w (t + 1))) := by
              simpa using hd.hasFDerivAt
            exact h0.comp_hasDerivAt (0:ℝ) hline
          simpa using hder.tendsto_slope_zero_right
        have hmem : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT one_pos
        have hωs := hslope ω (hS.ω_diff _ hwW)
        have hhs := hslope h (hS.h_diff _ (hS.U_sub hwU))
        have hptU : ∀ r ∈ Set.Ioo (0:ℝ) 1, w (t + 1) + r • (x - w (t + 1)) ∈ U := by
          intro r hr
          have := hS.U_convex hwU hx (by linarith [hr.2] : (0:ℝ) ≤ 1 - r) hr.1.le (by ring)
          have he : (1 - r) • w (t + 1) + r • x = w (t + 1) + r • (x - w (t + 1)) := by module
          rwa [he] at this
        -- gradient inequality for h
        have hhle : fderiv ℝ h (w (t + 1)) (x - w (t + 1)) ≤ h x - h (w (t + 1)) := by
          refine le_of_tendsto hhs ?_
          filter_upwards [hmem] with r hr
          have hcv := hS.h_convex.2 hwU hx (by linarith [hr.2] : (0:ℝ) ≤ 1 - r) hr.1.le (by ring)
          have he : (1 - r) • w (t + 1) + r • x = w (t + 1) + r • (x - w (t + 1)) := by module
          rw [he] at hcv
          simp only [smul_eq_mul] at hcv
          rw [inv_mul_le_iff₀ hr.1]
          linarith
        -- strong convexity of ω
        have hωle : fderiv ℝ ω (w (t + 1)) (x - w (t + 1))
            ≤ ω x - ω (w (t + 1)) - ‖x - w (t + 1)‖ ^ 2 / 2 := by
          have hlim : Filter.Tendsto (fun r : ℝ => ω x - ω (w (t + 1)) - (1 - r) * (‖x - w (t + 1)‖ ^ 2 / 2))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (ω x - ω (w (t + 1)) - ‖x - w (t + 1)‖ ^ 2 / 2)) := by
            have hc : Continuous
                (fun r : ℝ => ω x - ω (w (t + 1)) - (1 - r) * (‖x - w (t + 1)‖ ^ 2 / 2)) := by fun_prop
            have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
            simpa using this
          refine le_of_tendsto_of_tendsto hωs hlim ?_
          filter_upwards [hmem] with r hr
          have hcv := hS.ω_strong.2 hwU hx (by linarith [hr.2] : (0:ℝ) ≤ 1 - r) hr.1.le (by ring)
          have he : (1 - r) • w (t + 1) + r • x = w (t + 1) + r • (x - w (t + 1)) := by module
          rw [he, norm_sub_rev] at hcv
          simp only [smul_eq_mul] at hcv
          rw [inv_mul_le_iff₀ hr.1]
          linarith
        -- first-order optimality of w
        have hfo : 0 ≤ α (t + 1) * (ghat (t + 1) (x - w (t + 1)) + ζ x - ζ (w (t + 1)))
            + (α (t + 1) * μ + (accW α t * μ + Lbar)) * fderiv ℝ ω (w (t + 1)) (x - w (t + 1))
            - (accW α t * μ + Lbar) * fderiv ℝ ω (ubar (t + 1)) (x - w (t + 1)) := by
          have hlim := ((hωs.const_mul (α (t + 1) * μ + (accW α t * μ + Lbar))).const_add
            (α (t + 1) * (ghat (t + 1) (x - w (t + 1)) + ζ x - ζ (w (t + 1))))).sub_const
            ((accW α t * μ + Lbar) * fderiv ℝ ω (ubar (t + 1)) (x - w (t + 1)))
          refine ge_of_tendsto hlim ?_
          filter_upwards [hmem] with r hr
          have hcv := hS.ζ_convex.2 hwU hx (by linarith [hr.2] : (0:ℝ) ≤ 1 - r) hr.1.le (by ring)
          have he : (1 - r) • w (t + 1) + r • x = w (t + 1) + r • (x - w (t + 1)) := by module
          rw [he] at hcv
          simp only [smul_eq_mul] at hcv
          have ho := hopt _ (hptU r hr)
          unfold bregman at ho
          have he2 : w (t + 1) + r • (x - w (t + 1)) - ubar (t + 1)
              = (w (t + 1) - ubar (t + 1)) + r • (x - w (t + 1)) := by abel
          rw [he2, map_add, map_add, map_smul, map_smul] at ho
          simp only [smul_eq_mul] at ho
          have hcv' := mul_le_mul_of_nonneg_left hcv ha.le
          set W := ω (w (t + 1) + r • (x - w (t + 1))) with hW
          set gd := ghat (t + 1) (x - w (t + 1)) with hgd
          set od := fderiv ℝ ω (ubar (t + 1)) (x - w (t + 1)) with hod
          have key : 0 ≤ r * (α (t + 1) * (gd + ζ x - ζ (w (t + 1)))
              + (α (t + 1) * μ + (accW α t * μ + Lbar)) * (r⁻¹ * (W - ω (w (t + 1))))
              - (accW α t * μ + Lbar) * od) := by
            have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.1.ne'
            have : r * (α (t + 1) * (gd + ζ x - ζ (w (t + 1)))
              + (α (t + 1) * μ + (accW α t * μ + Lbar)) * (r⁻¹ * (W - ω (w (t + 1))))
              - (accW α t * μ + Lbar) * od)
              = r * (α (t + 1) * (gd + ζ x - ζ (w (t + 1))))
              + (α (t + 1) * μ + (accW α t * μ + Lbar)) * (W - ω (w (t + 1))) * (r * r⁻¹)
              - r * ((accW α t * μ + Lbar) * od) := by ring
            rw [this, hr1]
            linarith
          exact nonneg_of_mul_nonneg_right key hr.1
        set d := x - w (t + 1) with hd
        set Gb := ((accW α t * μ + Lbar) * (α (t + 1))⁻¹) •
          (fderiv ℝ ω (ubar (t + 1)) - fderiv ℝ ω (w (t + 1))) with hGb
        have hfo2 : Gb d ≤ ghat (t + 1) d + ζ x - ζ (w (t + 1)) + μ * fderiv ℝ ω (w (t + 1)) d := by
          have hGbd : Gb d = (α (t + 1))⁻¹ * ((accW α t * μ + Lbar) *
              (fderiv ℝ ω (ubar (t + 1)) d - fderiv ℝ ω (w (t + 1)) d)) := by
            rw [hGb]
            simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
            ring
          rw [hGbd, inv_mul_le_iff₀ ha]
          linarith
        have hb : ∀ L : UU →L[ℝ] ℝ, |L d| ≤ ‖L‖ * ‖d‖ := fun L => L.le_opNorm d
        have b1 := (abs_le.1 (hb Gb)).1
        have b2 := (abs_le.1 (hb (ghat (t + 1) - fderiv ℝ h (u (t + 1))))).2
        have b3 := (abs_le.1 (hb (fderiv ℝ h (w (t + 1)) - fderiv ℝ h (u (t + 1))))).1
        have hlip : ‖fderiv ℝ h (w (t + 1)) - fderiv ℝ h (u (t + 1))‖
            ≤ ‖Lh • (w (t + 1) - u (t + 1))‖ := by
          refine (hS.h_lip _ hwU _ hv).trans ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        have b3' := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
        rw [ContinuousLinearMap.sub_apply] at b2 b3
        set p := ‖Gb‖
        set q := ‖Lh • (w (t + 1) - u (t + 1))‖
        set e := ‖ghat (t + 1) - fderiv ℝ h (u (t + 1))‖ with hee
        set D := ‖d‖
        have he2 : e ^ 2 ≤ μ * ε / 3 := by
          have h0 : 0 ≤ μ * ε / 3 := le_trans (by positivity) hG
          calc e ^ 2 ≤ Real.sqrt (μ * ε / 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
            _ = _ := Real.sq_sqrt h0
        have hωm := mul_le_mul_of_nonneg_left hωle hμ.le
        have hmain : Pobj h ζ ω μ (w (t + 1)) - Pobj h ζ ω μ x ≤ (p + q + e) * D - μ * (D ^ 2 / 2) := by
          unfold Pobj
          linarith
        refine hmain.trans ?_
        have hfin : μ * ((p + q + e) * D - μ * (D ^ 2 / 2)) ≤ μ * ε := by
          nlinarith [sq_nonneg (p + q + e - μ * D), sq_nonneg (p - q), sq_nonneg (p - e), sq_nonneg (q - e)]
        exact le_of_mul_le_mul_left hfin hμ
