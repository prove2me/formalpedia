-- Prove2me | solution 1 for NullConeRadiative.heat_trace_of_cubic_count
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:11:13.411977+00:00
-- url     : https://prove2.me/submissions/172a2281-fc4a-47c5-a60d-bd95fc546f86

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Set Filter Real
open scoped Topology

theorem solution {ι : Type*} [Countable ι] (ω : ι → ℝ) (gap : ∀ i, 1 ≤ ω i)
    (S : ℝ → Finset ι) (mem : ∀ x i, i ∈ S x ↔ ω i ≤ x)
    (count : ∀ x ≥ 0, |3*((S x).card:ℝ) - 4*x^3| ≤ 200*(x+1)^2) :
    let H := fun t : ℝ => ∑' i, Real.exp (-(t*ω i))
    (∀ t > 0, Summable (fun i => Real.exp (-(t*ω i))) ∧ t^3*H t ≤ 1800) ∧
    Tendsto (fun t => t^3*H t) (𝓝[>] 0) (𝓝 8) := by
  classical
  intro H
  let C := fun x : ℝ => ((S x).card:ℝ)
  have mon : Monotone C := fun a b hab => by
    change ((S a).card:ℝ) ≤ ((S b).card:ℝ)
    exact_mod_cast Finset.card_le_card (fun i hi => (mem b i).mpr (((mem a i).mp hi).trans hab))
  have cap (x : ℝ) (hx : 0 ≤ x) : C x ≤ 300*x^3 := by
    by_cases h : x < 1
    · have emp : S x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => (not_le.mpr h) ((gap i).trans ((mem _ _).mp hi)))
      simp only [C,emp,Finset.card_empty,Nat.cast_zero]
      positivity
    · have hx1 : 1 ≤ x := le_of_not_gt h
      have upper := (abs_le.mp (count x hx)).2
      change ((S x).card:ℝ) ≤ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg x),
        mul_nonneg (sub_nonneg.mpr hx1) hx]
  let G := fun y : ℝ => exp (-y)*y^3
  have intG : IntegrableOn G (Ioi 0) := by
    convert Real.GammaIntegral_convergent (s:=4) (by norm_num) using 1 <;> norm_num [G]
  have valG : (∫ y in Ioi 0, G y) = 6 := by
    have h := Real.Gamma_eq_integral (s:=4) (by norm_num)
    norm_num [Nat.factorial] at h
    simpa [G] using h.symm
  let e := fun (t y : ℝ) => exp (-y)*C (y/t)
  have me (t : ℝ) : Measurable (e t) := Real.measurable_exp.comp measurable_id.neg |>.mul
    (mon.measurable.comp (measurable_id.div_const t))
  have scaled_bound (t y : ℝ) (ht : 0 < t) (hy : 0 ≤ y) : t^3*e t y ≤ 300*G y := by
    have h := mul_le_mul_of_nonneg_left (cap (y/t) (by positivity)) (le_of_lt (mul_pos (pow_pos ht 3) (exp_pos (-y))))
    calc
      _ = (t^3*exp (-y))*C (y/t) := by dsimp [e]; ring
      _ ≤ _ := h
      _ = _ := by dsimp [G]; field_simp [ht.ne'] <;> ring
  have aeY : ∀ᵐ y : ℝ ∂volume.restrict (Ioi 0), 0 < y := ae_restrict_mem measurableSet_Ioi
  have nonneg (t y : ℝ) : 0 ≤ e t y := by dsimp [e,C]; positivity
  have ei (t : ℝ) (ht : 0 < t) : IntegrableOn (e t) (Ioi 0) := by
    apply (intG.const_mul (300/t^3)).mono' (me t).aestronglyMeasurable
    filter_upwards [aeY] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _)]
    have h : e t y ≤ 300*G y/t^3 := (le_div_iff₀ (pow_pos ht 3)).mpr (by
      rw [mul_comm]; exact scaled_bound t y ht hy.le)
    convert h using 1 <;> ring
  have formula (t : ℝ) (ht : 0 < t) :
      HasSum (fun i => exp (-(t*ω i))) (∫ y in Ioi 0, e t y) := by
    let K := fun (i : ι) => (Ici (t*ω i)).indicator (fun y : ℝ => exp (-y))
    have sk (y : ℝ) : HasSum (fun i => K i y) (e t y) := by
      have h : HasSum (fun i => K i y) (∑ i ∈ S (y/t), K i y) := hasSum_sum_of_ne_finset_zero (fun i hi => by
        apply indicator_of_notMem
        exact fun h => hi ((mem _ i).mpr ((le_div_iff₀ ht).mpr (by simpa [mul_comm] using h))))
      convert h using 1
      have hin (i : ι) (hi : i ∈ S (y/t)) : y ∈ Ici (t*ω i) := by
        simpa [mul_comm] using (le_div_iff₀ ht).mp ((mem _ _).mp hi)
      simp only [K,Finset.sum_congr rfl (fun i hi => indicator_of_mem (hin i hi) _),
        Finset.sum_const,nsmul_eq_mul,e,C,mul_comm]
    have ki (i : ι) : (∫ y in Ioi 0, K i y) = exp (-(t*ω i)) := by
      have sub : Ici (t*ω i) ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le (mul_pos ht (lt_of_lt_of_le zero_lt_one (gap i))) hy
      rw [show K i = _ from rfl,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr sub,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
    have h := hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=K) (f:=e t) K
      (fun i => (Real.measurable_exp.comp measurable_id.neg |>.indicator measurableSet_Ici).aestronglyMeasurable)
      (fun i => ae_of_all _ fun y => by
        have h : 0 ≤ K i y := indicator_nonneg (fun z _ => (exp_pos _).le) y
        exact (Real.norm_of_nonneg h).le)
      (ae_of_all _ fun y => (sk y).summable)
      ((ei t ht).congr (ae_of_all _ fun y => (sk y).tsum_eq.symm)) (ae_of_all _ sk)
    simpa only [ki] using h
  have I (t : ℝ) (ht : 0 < t) : (∫ y in Ioi 0, t^3*e t y) = t^3*H t := by
    rw [integral_const_mul,←(formula t ht).tsum_eq]
  have boundI := intG.const_mul 300
  constructor
  · intro t ht
    refine ⟨(formula t ht).summable,?_⟩
    rw [←I t ht]
    calc
      _ ≤ ∫ y in Ioi 0, 300*G y := integral_mono_ae ((ei t ht).const_mul _) boundI
          (aeY.mono fun y hy => scaled_bound t y ht hy.le)
      _ = 1800 := by rw [integral_const_mul,valG]; norm_num
  have point (y : ℝ) (hy : 0 < y) : Tendsto (fun t : ℝ => t^3*C (y/t)) (𝓝[>] 0) (𝓝 (4/3*y^3)) := by
    let err := fun t : ℝ => 200/3*t*(y+t)^2
    have vanish : Tendsto err (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous err := by dsimp [err]; fun_prop
      simpa [err] using (c.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
    have both : ∀ᶠ t in 𝓝[>] (0:ℝ), 4/3*y^3-err t ≤ t^3*C (y/t) ∧ t^3*C (y/t) ≤ 4/3*y^3+err t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      have ⟨hl,hu⟩ := abs_le.mp (count (y/t) (by positivity))
      change -(200*((y/t)+1)^2) ≤ 3*C (y/t)-4*(y/t)^3 at hl
      have l := mul_le_mul_of_nonneg_left hl (pow_pos ht 3).le
      have u := mul_le_mul_of_nonneg_left hu (pow_pos ht 3).le
      change _ ≤ t^3*(200*(y/t+1)^2) at u
      change t^3*(3*C (y/t)-4*(y/t)^3) ≤ _ at u
      field_simp [ht.ne'] at l u
      dsimp [err]; constructor <;> nlinarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun t => 4/3*y^3-err t) (h:=fun t => 4/3*y^3+err t)
    · simpa using tendsto_const_nhds.sub vanish
    · simpa using tendsto_const_nhds.add vanish
    · exact both.mono fun _ h => h.1
    · exact both.mono fun _ h => h.2
  have positive_t : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have limit := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0))
    (F:=fun t y => t^3*e t y) (f:=fun y => 4/3*G y) (fun y => 300*G y)
    (Eventually.of_forall fun t => ((me t).const_mul _).aestronglyMeasurable)
    (positive_t.mono fun t ht => aeY.mono fun y hy => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_pos ht _).le (nonneg _ _))]
      exact scaled_bound t y ht hy.le) boundI
    (aeY.mono fun y hy => by
      convert (point y hy).const_mul (exp (-y)) using 2 <;> dsimp [e,G] <;> ring)
  rw [integral_const_mul,valG] at limit
  norm_num at limit
  exact limit.congr' (positive_t.mono fun t ht => I t ht)
