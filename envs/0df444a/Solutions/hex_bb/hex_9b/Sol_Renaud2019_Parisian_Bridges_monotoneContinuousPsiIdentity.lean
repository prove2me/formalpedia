-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.monotoneContinuousPsiIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:16:32.167371+00:00
-- url     : https://prove2.me/submissions/219533d5-8690-411c-a649-751eed22958d

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ca.hex_10.Thm_Renaud2019_Parisian_Bridges_continuousMonotoneExponentialMesh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- A continuous increasing Lévy model has zero second exponential cumulant
increment. Use the vanishing mesh of squared increments and the exact
one-step Laplace formula, without assuming square-integrable raw jumps. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hmon : ∀ᵐ ω ∂P, Monotone (fun t => L.X t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => L.X t ω)) :
    L.ψ 2 = 2*L.ψ 1 := by
  letI : IsProbabilityMeasure P := L.isProbability
  let t (n i : ℕ) : ℝ≥0 := (i : ℝ≥0)/(n+1 : ℝ≥0)
  let u (n : ℕ) : ℝ≥0 := (n+1 : ℝ≥0)⁻¹
  let Δ (n i : ℕ) (ω : Ω) := L.X (t n (i+1)) ω-L.X (t n i) ω
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range (n+1), (Real.exp (Δ n i ω)-1)^2
  let B (ω : Ω) := (Real.exp (L.X 1 ω)-1)^2
  have hT (n i : ℕ) : t n i ≤ t n (i+1) := by dsimp [t]; gcongr; omega
  have hU (n i : ℕ) : t n (i+1)-t n i = u n := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (hT n i)]
    push_cast [t,u]
    field_simp
    ring
  have hMeas (s : ℝ≥0) : Measurable (L.X s) := (L.adapted s).mono (𝓕.le s) le_rfl
  have hBD : Integrable B P := by
    have H := ((L.laplace 1 2 (by norm_num)).1.sub ((L.laplace 1 1 (by norm_num)).1.const_mul 2)).add
      (integrable_const (1:ℝ))
    have he (ω : Ω) : B ω = Real.exp (2*L.X 1 ω)-2*Real.exp (L.X 1 ω)+1 := by
      dsimp [B]
      rw [show (2:ℝ)*L.X 1 ω = L.X 1 ω+L.X 1 ω by ring,Real.exp_add]
      ring
    exact H.congr (ae_of_all _ fun ω => by simpa only [Pi.add_apply,Pi.sub_apply,one_mul] using (he ω).symm)
  have hDCT : Tendsto (fun n => ∫ ω, S n ω ∂P) atTop (𝓝 0) := by
    rw [←integral_zero (μ:=P) (G:=ℝ)]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall (fun n => (Finset.measurable_sum _ fun i _ =>
        (((Real.continuous_exp.measurable.comp ((hMeas _).sub (hMeas _))).sub measurable_const).pow_const (2 : ℕ))).aestronglyMeasurable)
    · exact Eventually.of_forall fun n => by
        filter_upwards [hmon,hcont] with ω hm hc
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact (Renaud2019.Parisian.Bridges.continuousMonotoneExponentialMesh
          (fun t => L.X t ω) hc hm (L.X_zero ω)).1 n
    · exact hBD
    · filter_upwards [hmon,hcont] with ω hm hc
      exact (Renaud2019.Parisian.Bridges.continuousMonotoneExponentialMesh
        (fun t => L.X t ω) hc hm (L.X_zero ω)).2
  have hStep (n i : ℕ) (k : ℝ) (hk : 0 ≤ k) :
      Integrable (fun ω => Real.exp (k*Δ n i ω)) P ∧
      (∫ ω, Real.exp (k*Δ n i ω) ∂P) = Real.exp ((u n : ℝ)*L.ψ k) := by
    have hid := L.stationaryIncrements (t n i) (t n (i+1)) (hT n i)
    rw [hU n i] at hid
    have hmap := hid.comp (u := fun z : ℝ => Real.exp (k*z)) (by fun_prop)
    exact ⟨hmap.integrable_iff.mpr (L.laplace (u n) k hk).1,
      hmap.integral_eq.trans (L.laplace (u n) k hk).2⟩
  have hVal (n i : ℕ) : Integrable (fun ω => (Real.exp (Δ n i ω)-1)^2) P ∧
      (∫ ω, (Real.exp (Δ n i ω)-1)^2 ∂P) =
        Real.exp ((u n : ℝ)*L.ψ 2)-2*Real.exp ((u n : ℝ)*L.ψ 1)+1 := by
    obtain ⟨h2,h2v⟩ := hStep n i 2 (by norm_num)
    obtain ⟨h1,h1v⟩ := hStep n i 1 (by norm_num)
    simp only [one_mul] at h1 h1v
    have he (ω : Ω) : (Real.exp (Δ n i ω)-1)^2 =
        Real.exp (2*Δ n i ω)-2*Real.exp (Δ n i ω)+1 := by
      rw [show (2:ℝ)*Δ n i ω = Δ n i ω+Δ n i ω by ring, Real.exp_add]
      ring
    simp_rw [he]
    refine ⟨(h2.sub (h1.const_mul 2)).add (integrable_const _),?_⟩
    have h21 : Integrable (fun ω => Real.exp (2*Δ n i ω)-2*Real.exp (Δ n i ω)) P := h2.sub (h1.const_mul 2)
    rw [integral_add h21 (integrable_const _),
      integral_sub h2 (h1.const_mul 2),integral_const_mul, h2v,h1v,integral_const]
    simp
  have hMean (n : ℕ) : (∫ ω, S n ω ∂P) = (n+1 : ℝ)*
      (Real.exp ((u n : ℝ)*L.ψ 2)-2*Real.exp ((u n : ℝ)*L.ψ 1)+1) := by
    dsimp only [S]
    rw [integral_finset_sum _ (fun i _ => (hVal n i).1)]
    simp_rw [(hVal n _).2]
    simp [nsmul_eq_mul]
    ring
  let H (v : ℝ) := Real.exp (v*L.ψ 2)-2*Real.exp (v*L.ψ 1)+1
  have hH : HasDerivAt H (L.ψ 2-2*L.ψ 1) 0 := by
    have h₂ := (((hasDerivAt_id (0:ℝ)).mul_const (L.ψ 2)).exp)
    have h₁ := (((hasDerivAt_id (0:ℝ)).mul_const (L.ψ 1)).exp.const_mul 2)
    simpa [H,id] using (h₂.sub h₁).add_const 1
  have hH0 : H 0 = 0 := by simp [H]; norm_num
  have hLim : Tendsto (fun v => H v/v) (𝓝[≠] (0 : ℝ)) (𝓝 (L.ψ 2-2*L.ψ 1)) := by
    have hSlope := hH.tendsto_slope
    refine hSlope.congr fun v => ?_
    simp [slope_def_field,hH0]
  have hUn : Tendsto (fun n : ℕ => (u n : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hForm (n : ℕ) : (u n : ℝ) = 1/(n+1 : ℝ) := by simp [u,one_div]
      simp_rw [hForm]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall (fun n => by simp [u]; positivity)
  have hEq : Tendsto (fun n => ∫ ω, S n ω ∂P) atTop (𝓝 (L.ψ 2-2*L.ψ 1)) := by
    refine (hLim.comp hUn).congr fun n => ?_
    rw [hMean]
    simp only [Function.comp_apply,H,u,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    rw [div_inv_eq_mul,mul_comm]
  exact sub_eq_zero.mp (tendsto_nhds_unique hEq hDCT)
