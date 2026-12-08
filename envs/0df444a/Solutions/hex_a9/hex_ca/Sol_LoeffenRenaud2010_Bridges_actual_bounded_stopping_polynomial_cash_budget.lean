-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_bounded_stopping_polynomial_cash_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:26:18.828582+00:00
-- url     : https://prove2.me/submissions/8f0884d1-da3e-498d-9260-1cce70f62f8f

import Theorems.hex_72.hex_e9.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_cash_and_terminal_limits
import Theorems.hex_d6.hex_4b.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_active_geometry
import Theorems.hex_23.hex_aa.Thm_LoeffenRenaud2010_Bridges_actual_exponential_grid_generator_drift_bound
import Theorems.hex_ef.hex_fb.Thm_LoeffenRenaud2010_Bridges_actual_expected_frozen_grid_budget
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q x B α ε : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hxB : x ≤ B)
    (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (T : ℝ≥0) (hT : 0 < T) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime 𝓕 (fun z => (σ z : WithTop ℝ≥0)))
    (hsT : ∀ z, σ z ≤ T) (hsR : ∀ z, (σ z : ℝ≥0∞) ≤ ruinTime X x D z)
    (hPre : ∀ z t, t < σ z → x+X.X t z ≤ B)
    (N : ℕ) (c : ℕ → ℝ) :
    let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
    (∀ z ∈ Icc 0 B, α ≤ deriv f z ∧ X.generator f z-q*f z ≤ ε) →
    let Cash := fun z =>
      (∫⁻ t in paymentTimes (ruinTime X x D z) ∩
        {t | t < (σ z : ℝ) ∨ t = 0},
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D z)).toReal
    let V := fun z => Real.exp (-q*(σ z : ℝ)) * f
      (if σ z = 0 then x-rightLimit D 0 z else riskProcess X x D (σ z) z)
    Integrable Cash P ∧ Integrable V P ∧
      α * (∫ z, Cash z ∂P) + (∫ z, V z ∂P) ≤ f x+ε*(T:ℝ) := by
  intro f hH Cash V
  let u := fun n i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
  let m := fun n w => Nat.ceil (((σ w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
  let F := fun n w => α*rightLimit D 0 w+
    ∑ i ∈ Finset.range (m n w-1), α*(Real.exp (-q*(u n (i+1):ℝ)) *
      (rightLimit D (u n (i+1)) w-rightLimit D (u n i) w))
  let G := fun n w => if m n w = 0 then
    Real.exp (-q*(u n 0:ℝ))*f (x+X.X (u n 0) w-rightLimit D (u n 0) w)
    else Real.exp (-q*(u n (m n w):ℝ))*f
      (x+X.X (u n (m n w)) w-rightLimit D (u n (m n w-1)) w)
  obtain ⟨hCash,hV,hInt,hCashLim,hVLim⟩ :=
    LoeffenRenaud2010.Bridges.actual_dyadic_cash_and_terminal_limits X hcomplete
      q x B α hq hx hxB hα D hD T hT σ hσ hsT hsR hPre N c
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    exact ContDiff.sum (fun i hi => contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  refine ⟨hCash,hV,?_⟩
  let h := fun n : ℕ => (T:ℝ)/(2:ℝ)^n
  have hpos (n : ℕ) : 0 < h n := by
    dsimp [h]
    positivity
  have hZ : Tendsto h atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hpos⟩
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2:ℝ)⁻¹ by positivity) (show (2:ℝ)⁻¹ < 1 by norm_num)
    simpa [h,div_eq_mul_inv,inv_pow] using H.const_mul (T:ℝ)
  let L : ℝ := α*(∫ w, Cash w ∂P) + (∫ w, V w ∂P)
  have hLim : Tendsto (fun n => (∫ w, F n w ∂P)+(∫ w, G n w ∂P))
      atTop (𝓝 L) := hCashLim.add hVLim
  have H (δ : ℝ) (hδ : 0 < δ) : L ≤ f x+(ε+δ)*(T:ℝ) := by
    apply le_of_tendsto hLim
    have HD := LoeffenRenaud2010.Bridges.actual_exponential_grid_generator_drift_bound X
      N c q B ε δ hδ (fun z hz => (hH z hz).2)
    filter_upwards [hZ.eventually HD] with n hn
    obtain ⟨hu,hu0,huT,huD,hm,hEquiv,hStop,hA0,hPost,hP,hAct,hMono⟩ :=
      LoeffenRenaud2010.Bridges.actual_dyadic_active_geometry X D x B hD.1 T hT σ hσ hsT hsR hPre n
    have hStep (i : ℕ) (_ : i < 2^n) (z : ℝ) (hz : z ∈ Icc 0 B) :
        (∑ j ∈ Finset.range N, c j*Real.exp ((j:ℝ)*z)*
          (Real.exp (((u n (i+1)-u n i : ℝ≥0):ℝ)*(X.ψ (j:ℝ)-q))-1)) ≤
            (ε+δ)*((u n (i+1)-u n i : ℝ≥0):ℝ) := by
      rw [huD i]
      change (∑ j ∈ Finset.range N, c j*Real.exp ((j:ℝ)*z)*
        (Real.exp (h n*(X.ψ (j:ℝ)-q))-1)) ≤ (ε+δ)*h n
      simpa only [mul_comm (h n)] using hn z hz
    have hG : (fun w => if m n w=0 then
      Real.exp (-q*(u n 0:ℝ))*f (x+X.X (u n 0) w-rightLimit D (u n 0) w)
      else Real.exp (-q*(u n (m n w-1+1):ℝ))*f
        (x+X.X (u n (m n w-1+1)) w-rightLimit D (u n (m n w-1)) w)) = G n := by
      funext w
      dsimp [G]
      by_cases hw : m n w=0
      · simp [hw]
      · simp [hw,Nat.sub_add_cancel (Nat.pos_of_ne_zero hw)]
    have hE := LoeffenRenaud2010.Bridges.actual_expected_frozen_grid_budget X D hD.1.1
      x q α B (ε+δ) hq.le hα (add_nonneg hε hδ.le) hxB N c (u n) hu hu0
      (2^n) (m n) hm (fun i _ => hStop i) hA0 hPost hP hAct hMono hf
      (fun z hz => (hH z hz).1) hStep (hInt n).1 (hG.symm ▸ (hInt n).2)
    have hS : (∑ i ∈ Finset.range (2^n), (ε+δ)*((u n (i+1)-u n i : ℝ≥0):ℝ))
        = (ε+δ)*(T:ℝ) := by
      have hStepEq (i : ℕ) : ((u n (i+1)-u n i : ℝ≥0):ℝ) = h n := by
        exact congrArg (fun t : ℝ≥0 => (t:ℝ)) (huD i)
      simp only [hStepEq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      dsimp [h]
      field_simp
      <;> ring
    rw [hS] at hE
    change (∫ w, F n w ∂P)+(∫ w, _ ∂P) ≤ _ at hE
    rw [hG] at hE
    exact hE
  change L ≤ f x+ε*(T:ℝ)
  by_contra ht
  have hGap : 0 < L-(f x+ε*(T:ℝ)) := sub_pos.mpr (not_le.mp ht)
  let d := (L-(f x+ε*(T:ℝ)))/(2*(T:ℝ))
  have hd : 0 < d := div_pos hGap (by positivity)
  have hEq : d*(2*(T:ℝ))=L-(f x+ε*(T:ℝ)) :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith [H d hd]
