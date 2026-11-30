-- Prove2me | solution 1 for EthierKurtz.twoType_good_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:52:28.864546+00:00
-- url     : https://prove2.me/submissions/0c00c36c-1164-497e-a612-481de5ca926f

import Theorems.hex_59.hex_c3.Thm_EthierKurtz_twoTypeKurtzPath_isTwoTypeBranching
import Theorems.hex_40.hex_64.Thm_EthierKurtz_twoType_driver_coupling
import Theorems.hex_13.hex_a3.Thm_EthierKurtz_twoTypeKurtz_pathwise_limit
import Theorems.hex_02.hex_c1.Thm_EthierKurtz_twoType_timeChanged_diffusion_law
import Theorems.hex_95.hex_8a.Thm_EthierKurtz_brownian_combination_path_properties

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

open EthierKurtz

namespace K2Asm

lemma expMeasure_Iic_zero : expMeasure 1 (Set.Iic 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have h1 : ∫⁻ a in Set.Iic (0:ℝ), gammaPDF 1 1 a = ∫⁻ a in Set.Iio (0:ℝ), gammaPDF 1 1 a :=
    setLIntegral_congr Iio_ae_eq_Iic.symm
  rw [h1]
  exact lintegral_gammaPDF_of_nonpos le_rfl

lemma ae_pos_of_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (D : Ω → (Fin 2 × ℕ → ℝ × (ℕ × ℕ))) (hD : Measurable D)
    (hlaw : Measure.map D P =
      Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1))) :
    ∀ᵐ w ∂P, ∀ p, 0 < (D w p).1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro p
  have hmeas : MeasurableSet {x : Fin 2 × ℕ → ℝ × (ℕ × ℕ) | (x p).1 ≤ 0} :=
    measurableSet_le (measurable_fst.comp (measurable_pi_apply p)) measurable_const
  have h0 : P (D ⁻¹' {x | (x p).1 ≤ 0}) = 0 := by
    rw [← Measure.map_apply hD hmeas, hlaw]
    have h2 : (Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1)))
        {x | (x p).1 ≤ 0} =
        ((expMeasure 1).prod (ρ p.1)) (Set.Iic 0 ×ˢ Set.univ) := by
      rw [← Measure.infinitePi_map_eval (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1)) p,
        Measure.map_apply (measurable_pi_apply p)]
      · congr 1; ext x; simp [Set.mem_prod]
      · exact measurableSet_Iic.prod MeasurableSet.univ
    rw [h2, Measure.prod_prod, expMeasure_Iic_zero, zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) h0
  simpa using hw


lemma cc_pos (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i) (ν μ : Fin 2 → ℝ)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0) (r : Fin 2) :
    0 < (if r = 0 then rate 0 * μ 1 / (ν 0 * μ 1 - μ 0 * ν 1)
      else -(rate 1 * μ 0 / (ν 0 * μ 1 - μ 0 * ν 1))) := by
  have h0 := hrate 0; have h1 := hrate 1; have hn0 := hνpos 0; have hn1 := hνpos 1
  rcases lt_or_gt_of_ne (show μ 0 ≠ 0 by rintro h; simp [h] at hμsign) with hm0 | hm0
  · have hm1 : 0 < μ 1 := by nlinarith
    have hd : 0 < ν 0 * μ 1 - μ 0 * ν 1 := by nlinarith
    fin_cases r
    · simp; positivity
    · simp; rw [div_neg_iff]; right; exact ⟨by nlinarith, hd⟩
  · have hm1 : μ 1 < 0 := by nlinarith
    have hd : ν 0 * μ 1 - μ 0 * ν 1 < 0 := by nlinarith
    fin_cases r
    · simp; rw [div_pos_iff]; right; exact ⟨by nlinarith, hd⟩
    · simp; rw [div_neg_iff]; left; exact ⟨by nlinarith, hd⟩

end K2Asm

open K2Asm in
theorem solution
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hthird : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^3) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^3) (ρ i))
    (m : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ i, m i 0 = ∫ k, (k.1 : ℝ) ∂ρ i)
    (hm' : ∀ i, m i 1 = ∫ k, (k.2 : ℝ) ∂ρ i)
    (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0) :
    let v := fun i : Fin 2 => if i = 0 then ν else μ
    let α := fun (r i j : Fin 2) => ∫ k : ℕ × ℕ,
      (v i 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v i 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) *
      (v j 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v j 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) ∂ρ r
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let a := fun i j => (rate 0 * μ 1 * α 0 i j - rate 1 * μ 0 * α 1 i j) / d
    let initial : EuclideanSpace ℝ (Fin 2) :=
      (ν 0 * z 0 + ν 1 * z 1) • EuclideanSpace.single 0 1 +
      (μ 0 * z 0 + μ 1 * z 1) • EuclideanSpace.single 1 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℕ → ℝ≥0 → Ω → ℕ × ℕ)
      (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      (∀ n, IsTwoTypeBranching rate ρ P (Z n)) ∧
      (∀ n w, Z n 0 w =
        (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊)) ∧
      IsContinuousDiffusionLaw (fun x i j => x 0 * a i j) (fun _ => 0)
        (Measure.dirac initial) P V ∧
      (∀ᵐ w ∂P, ∀ t, 0 ≤ V t w 0) ∧
      (∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        ‖(twoTypeMode ν n (Z n) t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (twoTypeMode μ n (Z n) t w +
            ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n (Z n) s.toNNReal w) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - V t w‖ < ε) ∧
      (∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
        |twoTypeMode μ n (Z n) t w -
          twoTypeMode μ n (Z n) 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| < ε) := by
  intro v α d a initial
  have hsecond : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^2) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^2) (ρ i) := by
    intro i
    refine ⟨(hthird i).1.mono' (by fun_prop) (Filter.Eventually.of_forall fun k => ?_),
      (hthird i).2.mono' (by fun_prop) (Filter.Eventually.of_forall fun k => ?_)⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos k.1 with h | h
      · simp [h]
      · have : (1:ℝ) ≤ k.1 := by exact_mod_cast h
        nlinarith [sq_nonneg (k.1 : ℝ)]
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos k.2 with h | h
      · simp [h]
      · have : (1:ℝ) ≤ k.2 := by exact_mod_cast h
        nlinarith [sq_nonneg (k.2 : ℝ)]
  have hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i) := by
    intro i
    refine ⟨(hsecond i).1.mono' (by fun_prop) (Filter.Eventually.of_forall fun k => ?_),
      (hsecond i).2.mono' (by fun_prop) (Filter.Eventually.of_forall fun k => ?_)⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos k.1 with h | h
      · simp [h]
      · have : (1:ℝ) ≤ k.1 := by exact_mod_cast h
        nlinarith
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos k.2 with h | h
      · simp [h]
      · have : (1:ℝ) ≤ k.2 := by exact_mod_cast h
        nlinarith
  obtain ⟨Ω, mΩ, P, D, B, M, hP, hDm, hDlaw, hBbm, hBm, hBc, hBind, hMcov, hconv⟩ :=
    twoType_driver_coupling ρ hsecond
  -- positivity patch of the gaps
  let D' : ℕ → Ω → (Fin 2 × ℕ → ℝ × (ℕ × ℕ)) := fun n w p =>
    if 0 < (D n w p).1 then D n w p else (1, (D n w p).2)
  have hD'pos : ∀ n w p, 0 < (D' n w p).1 := by
    intro n w p
    simp only [D']
    split_ifs with h
    · exact h
    · exact one_pos
  have hD'm : ∀ n, Measurable (D' n) := by
    intro n
    refine measurable_pi_lambda _ (fun p => ?_)
    refine Measurable.ite ?_ ((measurable_pi_apply p).comp (hDm n))
      (measurable_const.prodMk (measurable_snd.comp ((measurable_pi_apply p).comp (hDm n))))
    exact measurableSet_lt measurable_const (measurable_fst.comp ((measurable_pi_apply p).comp (hDm n)))
  have hD'ae : ∀ᵐ w ∂P, ∀ n, D' n w = D n w := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_pos_of_law ρ (D n) (hDm n) (hDlaw n)] with w hw
    funext p
    simp [D', hw p]
  have hD'law : ∀ n, Measure.map (D' n) P =
      Measure.infinitePi (fun p : Fin 2 × ℕ => (expMeasure 1).prod (ρ p.1)) := by
    intro n
    rw [← hDlaw n]
    exact Measure.map_congr (by filter_upwards [hD'ae] with w hw using hw n)
  let start : ℕ → ℕ × ℕ := fun n =>
    (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊)
  have hK2a := fun n => twoTypeKurtzPath_isTwoTypeBranching P rate hrate ρ hmean (D' n)
    (hD'm n) (hD'law n) (hD'pos n) (start n)
  have hmbar : ∀ r a : Fin 2, ∫ k : ℕ × ℕ, ((if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) -
      (if a = r then 1 else 0)) ∂ρ r = m r a - if a = r then 1 else 0 := by
    intro r a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [integral_sub (hmean r).1 (integrable_const _), integral_const, hm r]
      simp
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [integral_sub (hmean r).2 (integrable_const _), integral_const, hm' r]
      simp
  have hM' : ∀ r a b, ∑ c, M r a c * M r b c =
      ∫ k : ℕ × ℕ, ((if a = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if a = r then 1 else 0)) *
        ((if b = 0 then (k.1 : ℝ) else (k.2 : ℝ)) - (if b = r then 1 else 0)) ∂ρ r -
      (m r a - if a = r then 1 else 0) * (m r b - if b = r then 1 else 0) := by
    intro r a b
    have h := hMcov r a b
    simp only at h
    rw [h, hmbar r a, hmbar r b]
  obtain ⟨hdiff, hnn⟩ := twoType_timeChanged_diffusion_law P rate hrate ρ hsecond m hm hm' hmpos
    ν μ η hη hνpos hμsign hν hμ z B hBbm hBm hBc hBind M hM'
  refine ⟨Ω, mΩ, P, fun n t w => twoTypeKurtzPath (start n) rate
      (fun r i => (D' n w (r, i)).1) (fun r i => (D' n w (r, i)).2) t, _, hP,
    fun n => (hK2a n).1, fun n w => ((hK2a n).2 w).1, hdiff, hnn, ?_, ?_⟩
  all_goals
    have hcc := cc_pos rate hrate ν μ hνpos hμsign
    let cc := fun r : Fin 2 => if r = 0 then rate 0 * μ 1 / (ν 0 * μ 1 - μ 0 * ν 1)
      else -(rate 1 * μ 0 / (ν 0 * μ 1 - μ 0 * ν 1))
    let lam : Fin 2 → Fin 3 → ℝ := fun r =>
      ![-(∑ a, ν a * (m r a - if a = r then 1 else 0)), ∑ a, ν a * M r a 0, ∑ a, ν a * M r a 1]
    have hx0 : (0:ℝ) ≤ ν 0 * z 0 + ν 1 * z 1 := by
      have := hνpos 0; have := hνpos 1; positivity
    have hpp := brownian_combination_path_properties P B hBbm hBm hBc hBind lam cc hcc _ hx0
    have hB0 : ∀ᵐ w ∂P, ∀ r c, B r c 0 w = 0 := by
      rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro c
      exact (hBbm r c).toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hne : ∀ᵐ w ∂P, ∀ n (u : ℝ≥0), ∃ j, (u : ℝ≥0∞) < (twoTypeKurtzState (start n) rate
        (fun r i => (D' n w (r, i)).1) (fun r i => (D' n w (r, i)).2) j).time := by
      rw [ae_all_iff]; intro n
      obtain ⟨w0⟩ := nonempty_of_isProbabilityMeasure P
      exact ((hK2a n).2 w0).2
    have hβeq : ∀ w (u : ℝ≥0), (∑ a : Fin 2, ν a * ∑ r : Fin 2,
        ((fun r a u => ∑ c : Fin 2, M r a c * B r c.succ u w) r a (Real.toNNReal (cc r * u)) -
          (m r a - if a = r then 1 else 0) * (fun r u => B r 0 u w) r (Real.toNNReal (cc r * u))))
        = ∑ r : Fin 2, ∑ c : Fin 3, lam r c * B r c (Real.toNNReal (cc r * u)) w := by
      intro w u
      simp only [lam, Fin.sum_univ_two, Fin.sum_univ_three, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      simp only [Fin.isValue, if_true, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        if_false, mul_one, mul_zero, sub_zero, add_zero]
      ring_nf
    filter_upwards [hconv, hD'ae, hpp, hB0, hne] with w hcw hDw hpw hB0w hnew
    obtain ⟨hA1, hA2⟩ := twoTypeKurtz_pathwise_limit rate hrate m hmpos ν μ η hη hνpos hμsign
      hν hμ z (fun n => D' n w) (fun n p => hD'pos n w p) hnew (fun r u => B r 0 u w)
      (fun r a u => ∑ c : Fin 2, M r a c * B r c.succ u w) (fun r => hBc r 0 w)
      (fun r a => continuous_finsetSum _ (fun c _ => continuous_const.mul (hBc r c.succ w)))
      (fun r => hB0w r 0) (fun r a => by simp [hB0w])
      (by
        intro U ε hε
        filter_upwards [hcw U ε hε] with n hn u hu r
        obtain ⟨h1, h2⟩ := hn u hu r
        simp only [hDw n]
        refine ⟨h1, fun a => ?_⟩
        have h3 := h2 a
        rw [hmbar r a] at h3
        exact h3)
      (by
        convert hpw.1 using 3 with u
        exact hβeq w u)
      (by
        intro τ hτ h0 hpos δ hδ
        have h0' : ν 0 * (z 0 : ℝ) + ν 1 * (z 1 : ℝ) + ∑ r : Fin 2, ∑ c : Fin 3,
            lam r c * B r c (Real.toNNReal (cc r * τ)) w = 0 := by
          rw [← hβeq w τ]; exact h0
        obtain ⟨u, hu1, hu2, hu3⟩ := hpw.2 τ hτ h0'
          (fun u hu => by rw [← hβeq w u]; exact hpos u hu) δ hδ
        refine ⟨u, hu1, hu2, ?_⟩
        convert hu3 using 2
        exact hβeq w u)
    first
    | exact hA1
    | exact hA2
