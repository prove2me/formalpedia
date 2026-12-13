-- Prove2me | solution 1 for KLP2012.Bridges.derivativeFromSubquadraticExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:07.609437+00:00
-- url     : https://prove2.me/submissions/f70977d0-a2e9-49e9-b951-fd89a31fafbc

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (W ψ : ℝ → ℝ) (q : ℝ) (hW : ∀ x>0,0<W x)
    (hM : MonotoneOn W (Ioi 0))
    (hc : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0))
    (hC : ConcaveOn ℝ (Ioi 0) (fun x=>Real.log (W x)))
    (hd : ∀ x>0,DifferentiableAt ℝ W x)
    (hLap : ∀ θ>0,q<ψ θ →
       IntegrableOn (fun y=>Real.exp (-θ*y)*W y) (Ioi 0) ∧
       (∫ y in Ioi (0:ℝ),Real.exp (-θ*y)*W y)=(ψ θ-q)⁻¹)
    (hPos : ∀ᶠ θ in atTop,q<ψ θ)
    (hQuad : Tendsto (fun θ=>(ψ θ-q)/θ^2) atTop (𝓝 0)) :
    Tendsto (deriv W) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro B
  let A := max B 0
  have hpA : 0<A+1 := by dsimp [A]; linarith [le_max_right B (0:ℝ)]
  have hA0 : 0≤A := le_max_right _ _
  let c := 1/(A+1)^2
  have hc0 : 0<c := by dsimp [c]; positivity
  have hEv : ∀ᶠ θ in atTop,q<ψ θ ∧ (ψ θ-q)/θ^2<c :=
    hPos.and (hQuad.eventually (Iio_mem_nhds hc0))
  obtain ⟨R,hR⟩ := eventually_atTop.mp hEv
  let T := max R 1
  have hT : 0<T := zero_lt_one.trans_le (le_max_right _ _)
  have hTail := hc.eventually (Iio_mem_nhds (div_pos hpA hT))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),hTail] with x hx hx0
  have hx' : 0<x := hx
  have hWx := hW x hx'
  by_contra hn
  have hdA : deriv W x≤A := (le_of_not_ge hn).trans (le_max_left _ _)
  let θ := (A+1)/W x
  have hθ : 0<θ := div_pos hpA hWx
  have hθT : T≤θ := by
    apply (le_div_iff₀ hWx).2
    have H := (lt_div_iff₀ hT).mp (mem_Iio.mp hx0)
    linarith
  obtain ⟨hQ,hSmall⟩ := hR θ ((le_max_left _ _).trans hθT)
  have hdlog : HasDerivAt (fun y=>Real.log (W y)) (deriv W x/W x) x :=
    (hd x hx').hasDerivAt.log hWx.ne'
  have hExp (y : ℝ) (hy : 0<y) : W y≤W x*Real.exp (A/W x*y) := by
    by_cases H : y≤x
    · have gf : 0≤A/W x*y := by positivity
      exact (hM hy hx H).trans (le_mul_of_one_le_right hWx.le (Real.one_le_exp_iff.mpr gf))
    · have hxy := lt_of_not_ge H
      have hS := hC.slope_le_deriv (x:=x) (y:=y) hx hy hxy hdlog.differentiableAt
      rw [hdlog.deriv,slope_fun_def_field] at hS
      change (Real.log (W y)-Real.log (W x))/(y-x)≤deriv W x/W x at hS
      have hE := (div_le_iff₀ (sub_pos.mpr hxy)).mp hS
      have H' : Real.log (W y)-Real.log (W x)≤A/W x*y :=
        hE.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdA hWx.le)
          (sub_nonneg.mpr hxy.le)).trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA0 hWx.le)))
      rw [← Real.log_div (hW y hy).ne' hWx.ne'] at H'
      have H'2 := Real.exp_le_exp.mpr H'
      rw [Real.exp_log (div_pos (hW y hy) hWx)] at H'2
      exact (div_le_iff₀ hWx).mp H'2 |>.trans_eq (mul_comm _ _)
  have hBnd (y : ℝ) (hy : 0<y) : Real.exp (-θ*y)*W y≤W x*Real.exp (-(W x)⁻¹*y) := by
    calc
      _ ≤ Real.exp (-θ*y)*(W x*Real.exp (A/W x*y)) :=
        mul_le_mul_of_nonneg_left (hExp y hy) (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_left_comm,← Real.exp_add]
        congr 2
        dsimp [θ]
        field_simp
        ring
  have iB : IntegrableOn (fun y=>Real.exp (-(W x)⁻¹*y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hWx)) 0
  obtain ⟨iW,hWL⟩ := hLap θ hθ hQ
  have H' := integral_mono_ae iW (iB.const_mul (W x)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    exact hBnd y hy)
  rw [hWL,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hWx)) 0] at H'
  have H : (ψ θ-q)⁻¹ ≤ (W x)^2 := by
    simpa [pow_two] using H'
  have hInv : 1≤(W x)^2*(ψ θ-q) := by
    have H'' := mul_le_mul_of_nonneg_right H (sub_pos.mpr hQ).le
    rwa [inv_mul_cancel₀ (sub_pos.mpr hQ).ne'] at H''
  have hSmall' := (div_lt_iff₀ (sq_pos_of_pos hθ)).mp hSmall
  have hE : c*θ^2=((W x)^2)⁻¹ := by
    dsimp [c,θ]; field_simp
  rw [hE] at hSmall'
  have hBad := mul_lt_mul_of_pos_left hSmall' (sq_pos_of_pos hWx)
  rw [mul_inv_cancel₀ (sq_pos_of_pos hWx).ne'] at hBad
  exact hBad.not_ge hInv
