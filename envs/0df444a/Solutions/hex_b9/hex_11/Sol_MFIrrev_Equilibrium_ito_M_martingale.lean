-- Prove2me | solution 1 for MFIrrev.Equilibrium.ito_M_martingale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:16:50.919253+00:00
-- url     : https://prove2.me/submissions/21afb661-5e82-4876-ba56-7960c25e190a

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevMQ
open MFIrrev.Equilibrium

/-- right grid point `(k+1)/(n+1)` -/
noncomputable def kk (n k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) + 1) / ((n : ℝ) + 1))

/-- grid index of `t` -/
noncomputable def fl (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

lemma kk_fl_bounds (n : ℕ) (t : ℝ) :
    ((t.toNNReal : ℝ≥0) : ℝ) < kk n (fl n t) ∧
      (kk n (fl n t) : ℝ) ≤ (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl : fl n t = ⌊((n : ℝ) + 1) * (t.toNNReal : ℝ)⌋₊ := by
    unfold fl
    rcases le_or_gt 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht]
    · rw [Real.toNNReal_of_nonpos ht.le, NNReal.coe_zero, mul_zero, Nat.floor_zero]
      exact Nat.floor_of_nonpos (by nlinarith)
  set u : ℝ := (t.toNNReal : ℝ) with hu
  have hu0 : 0 ≤ u := NNReal.coe_nonneg _
  have hpos : 0 ≤ (((fl n t : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  unfold kk
  rw [Real.coe_toNNReal _ hpos, hfl]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 := Nat.floor_le (mul_nonneg hn.le hu0)
  constructor
  · rw [lt_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]
    have : (u + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u + 1 := by
      field_simp
    rw [this]; linarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma eps_eventually (S : Setting Ω)
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (t : ℝ) (ω : Ω) :
    ∀ᶠ n : ℕ in atTop, S.ε (kk n (fl n t)) ω = S.ε t.toNNReal ω := by
  obtain ⟨h, hh, hc⟩ := hR ω t.toNNReal
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < h from hh)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨b1, b2⟩ := kk_fl_bounds n t
  apply hc
  · exact le_of_lt (by exact_mod_cast b1)
  · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have : (kk n (fl n t) : ℝ) < (t.toNNReal : ℝ) + (h : ℝ) := by linarith
    exact_mod_cast this

lemma epsG_meas (S : Setting Ω) (hA : ∀ t, Measurable[S.ℱ t] (S.ε t))
    (hR : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω => g (S.ε p.1.toNNReal p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => g (S.ε (kk n (fl n p.1)) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2)) (fun k => ?_)
      have hk : Measurable (S.ε (kk n k)) := (hA (kk n k)).mono (S.ℱ.le (kk n k)) le_rfl
      exact (measurable_of_countable g).comp hk
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => g (S.ε (kk n q.1) q.2))
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eps_eventually S hR p.1 p.2] with n hn
  simp [hn]

lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x

lemma M_meas (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable (S.M t) := by
  obtain ⟨hP, hcomp, hB, hchain, -, -, -, hito, -, -⟩ := hS
  have := hcomp
  obtain ⟨a, ha, -, -, hJ⟩ := hito.2 t
  have : AEMeasurable (S.M t) P := by
    refine hJ.aemeasurable (fun n => ?_)
    unfold EthierKurtz.itoStepSum
    refine Finset.aemeasurable_fun_sum _ (fun k hk => ?_)
    have hk' : k < 2 ^ n := Finset.mem_range.1 hk
    exact ((ha n k hk').mono (S.ℱ.le _) le_rfl).aemeasurable.mul
      ((hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _))
  exact aemeasurable_iff_measurable.1 this


section Part2
variable (m : Params) (P : Measure Ω) (S : Setting Ω)

/-- bundled regularity facts extracted from `IsSetting` -/
structure Reg : Prop where
  adapt : ∀ t, Measurable[S.ℱ t] (S.ε t)
  rc : ∀ (ω : Ω) (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → S.ε s ω = S.ε t ω
  Mmeas : ∀ t, Measurable (S.M t)
  Mcont : ∀ ω, Continuous fun t => S.M t ω

lemma reg_of (hS : IsSetting m P S) : Reg S :=
  ⟨hS.2.2.2.1.1, hS.2.2.2.1.2.1, M_meas m P S hS, hS.2.2.2.2.2.2.2.2.1⟩

variable {S}

lemma epsG_path (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable (fun t : ℝ => g (S.ε t.toNNReal ω)) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma epsG_bdd (g : Fin 2 → ℝ) (j : Fin 2) : |g j| ≤ |g 0| + |g 1| := by
  fin_cases j <;> simp [abs_nonneg]

lemma sigSq_ii (hR : Reg S) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => m.σ (S.ε s.toNNReal ω) ^ 2) volume a b :=
  intervalIntegrable_of_bdd (epsG_path hR (fun j => m.σ j ^ 2) ω) _
    (fun x => epsG_bdd (fun j => m.σ j ^ 2) _) a b

lemma sigSqInt_cont (hR : Reg S) (ω : Ω) : Continuous fun t : ℝ≥0 => sigSqInt m S t ω := by
  unfold sigSqInt
  exact (intervalIntegral.continuous_primitive (sigSq_ii m hR ω) 0).comp NNReal.continuous_coe

lemma sigSqInt_meas (hR : Reg S) (t : ℝ≥0) : Measurable fun ω => sigSqInt m S t ω := by
  unfold sigSqInt
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hsm : StronglyMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ) => m.σ (S.ε s.toNNReal ω) ^ 2) :=
    ((epsG_meas S hR.adapt hR.rc (fun j => m.σ j ^ 2)).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable


end Part2

lemma kk_tendsto (t : ℝ) :
    Tendsto (fun n => kk n (fl n t)) atTop (𝓝[≥] t.toNNReal) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => le_of_lt (by exact_mod_cast (kk_fl_bounds n t).1)⟩
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (t.toNNReal : ℝ) + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 ((t.toNNReal : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => le_of_lt (kk_fl_bounds n t).1) (fun n => (kk_fl_bounds n t).2)

/-- A right-continuous process with measurable sections is jointly measurable. -/
lemma ctrl_meas (K : ℝ≥0 → Ω → ℝ) (hK : ∀ t, Measurable (K t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s => K s ω) (Ici t) t) :
    Measurable (fun p : ℝ × Ω => K p.1.toNNReal p.2) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => K (kk n (fl n p.1)) p.2) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω => K (kk n q.1) q.2) :=
      measurable_from_prod_countable_right (f := fun q : ℕ × Ω => K (kk n q.1) q.2)
        (fun k => hK (kk n k))
    have h2 : Measurable (fun p : ℝ × Ω => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω => K (kk n q.1) q.2)
      (f := fun p : ℝ × Ω => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  exact (hrc p.2 p.1.toNNReal).tendsto.comp (kk_tendsto p.1)

section Main
variable (m : Params) {S : Setting Ω}

lemma Y_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Y m S x t ω := by
  unfold Y
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Y_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Y m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Y m S x t ω)
    (Y_cont m hR x) (fun t => by
      unfold Y
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

lemma Y_pos (x : ℝ) (hx : 0 < x) (t : ℝ≥0) (ω : Ω) : 0 < Y m S x t ω := by
  unfold Y; positivity

lemma X_eq (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    X m S x I t ω = Y m S x t ω * Real.exp (I t ω) := by
  unfold X Y; rw [mul_assoc, ← Real.exp_add]

end Main

section Growth
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma pcond_prob (hS : IsSetting m P S) (i : Fin 2) : IsProbabilityMeasure (Pcond P S i) := by
  haveI := hS.1
  exact cond_isProbabilityMeasure (hS.2.2.2.2.1 i).ne'

lemma Xbar_cont (hR : Reg S) (x : ℝ) (ω : Ω) : Continuous fun t : ℝ≥0 => Xbar m S x t ω := by
  unfold Xbar
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma Xbar_meas (hR : Reg S) (x : ℝ) : Measurable fun p : ℝ≥0 × Ω => Xbar m S x p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => Xbar m S x t ω)
    (Xbar_cont m hR x) (fun t => by
      unfold Xbar
      have := sigSqInt_meas m hR t
      have := hR.Mmeas t
      fun_prop)

noncomputable def smax : ℝ := max (m.σ 0 ^ 2) (m.σ 1 ^ 2)

lemma sig_le (j : Fin 2) : m.σ j ^ 2 ≤ smax m := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma sigSqInt_le (hR : Reg S) (t : ℝ≥0) (ω : Ω) : sigSqInt m S t ω ≤ smax m * t := by
  unfold sigSqInt
  have h := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t) (sigSq_ii m hR ω 0 t)
    (intervalIntegrable_const (c := smax m)) (fun s _ => sig_le m _)
  simpa [mul_comm] using h

lemma Xbar_split (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Xbar m S x t ω = x * Real.exp (S.M t ω - sigSqInt m S t ω / 2)
      * Real.exp (-(m.δ * t) + sigSqInt m S t ω) := by
  unfold Xbar
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring


end Growth

section WIN
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma smax_nonneg (m : Params) : 0 ≤ smax m := le_trans (sq_nonneg _) (sig_le m 0)

lemma sig_incr (m : Params) {S : Setting Ω} (hR : Reg S) (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    0 ≤ sigSqInt m S t ω - sigSqInt m S s ω ∧
      sigSqInt m S t ω - sigSqInt m S s ω ≤ smax m * ((t : ℝ) - s) := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have e : sigSqInt m S t ω - sigSqInt m S s ω =
      ∫ r in (s : ℝ)..(t : ℝ), m.σ (S.ε r.toNNReal ω) ^ 2 := by
    unfold sigSqInt
    exact intervalIntegral.integral_interval_sub_left (sigSq_ii m hR ω _ _) (sigSq_ii m hR ω _ _)
  rw [e]
  refine ⟨intervalIntegral.integral_nonneg hst' (fun r _ => sq_nonneg _), ?_⟩
  have h := intervalIntegral.integral_mono_on hst' (sigSq_ii m hR ω s t)
    (intervalIntegrable_const (c := smax m)) (fun r _ => sig_le m _)
  simpa [mul_comm] using h


lemma M_adapt (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable[S.ℱ t] (S.M t) := by
  have h1 := ((ito_exp_martingale m P S hS 1).1 t).measurable
  have h2 := ((ito_exp_martingale m P S hS 2).1 t).measurable
  have e : S.M t = fun ω => 2 * Real.log (Real.exp (1 * S.M t ω - 1 ^ 2 / 2 * sigSqInt m S t ω)) -
      Real.log (Real.exp (2 * S.M t ω - 2 ^ 2 / 2 * sigSqInt m S t ω)) / 2 := by
    funext ω; rw [Real.log_exp, Real.log_exp]; ring
  rw [e]
  exact (h1.log.const_mul 2).sub (h2.log.div_const 2)


lemma rexp_taylor (y : ℝ) (n : ℕ) :
    |Real.exp y - ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ)| ≤ |y| ^ n * Real.exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) n
  have e1 : Complex.exp (y : ℂ) - ∑ k ∈ Finset.range n, (y : ℂ) ^ k / (k.factorial : ℂ) =
      ((Real.exp y - ∑ k ∈ Finset.range n, y ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]; rfl
  rw [e1, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma R1_bd (y : ℝ) : |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
  have h := rexp_taylor y 2
  simp [Finset.sum_range_succ] at h
  rw [show Real.exp y - 1 - y = Real.exp y - (1 + y) by ring]; simpa [sq_abs] using h

lemma R2_bd (y : ℝ) : |Real.exp y - 1 - y - y ^ 2 / 2| ≤ |y| ^ 3 * Real.exp |y| := by
  have h := rexp_taylor y 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [show Real.exp y - 1 - y - y ^ 2 / 2 = Real.exp y - (1 + y + y ^ 2 / 2) by ring]; exact h

lemma exp2_abs (d : ℝ) : Real.exp (2 * |d|) ≤ Real.exp (2 * d) + Real.exp (-2 * d) := by
  rcases abs_choice d with h | h <;> rw [h]
  · linarith [Real.exp_pos (-2 * d)]
  · rw [show 2 * -d = -2 * d by ring]; linarith [Real.exp_pos (2 * d)]

lemma z_exp_bd (d a A0 : ℝ) (ha0 : 0 ≤ a) (haA : a ≤ A0) (k : ℕ) :
    (|d| + a) ^ k * Real.exp (|d| + a) ≤
      (k.factorial : ℝ) * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by
  have hz : 0 ≤ |d| + a := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hz k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (|d| + a) ^ k ≤ k.factorial * Real.exp (|d| + a) := by
    rw [div_le_iff₀ hf] at h1; linarith
  have h3 : Real.exp (|d| + a) * Real.exp (|d| + a) ≤ Real.exp (2 * A0) * Real.exp (2 * |d|) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  calc (|d| + a) ^ k * Real.exp (|d| + a)
      ≤ k.factorial * Real.exp (|d| + a) * Real.exp (|d| + a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = k.factorial * (Real.exp (|d| + a) * Real.exp (|d| + a)) := by ring
    _ ≤ k.factorial * (Real.exp (2 * A0) * Real.exp (2 * |d|)) := by gcongr
    _ ≤ k.factorial * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
        gcongr; exact exp2_abs d
    _ = _ := by ring

lemma y_bd (q d a : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (sgn : ℝ) (hs : |sgn| = 1) :
    |sgn * q * d - q ^ 2 / 2 * a| ≤ q * (|d| + a) ∧ |sgn * q * d - q ^ 2 / 2 * a| ≤ |d| + a := by
  have e1 : |sgn * q * d| = q * |d| := by
    rw [abs_mul, abs_mul, hs, abs_of_pos hq0, one_mul]
  have e2 : |q ^ 2 / 2 * a| = q ^ 2 / 2 * a := abs_of_nonneg (mul_nonneg (by positivity) ha0)
  have h1 : |sgn * q * d - q ^ 2 / 2 * a| ≤ q * |d| + q ^ 2 / 2 * a := by
    calc |sgn * q * d - q ^ 2 / 2 * a| ≤ |sgn * q * d| + |q ^ 2 / 2 * a| := abs_sub _ _
      _ = q * |d| + q ^ 2 / 2 * a := by rw [e1, e2]
  have hqq : q ^ 2 / 2 ≤ q := by nlinarith
  have h2 : q ^ 2 / 2 * a ≤ q * a := mul_le_mul_of_nonneg_right hqq ha0
  have hqa : q * |d| ≤ |d| := by nlinarith [abs_nonneg d]
  have hqa2 : q * a ≤ a := by nlinarith
  constructor
  · linarith
  · linarith

lemma pt1 (q d a A0 : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (haA : a ≤ A0) :
    |(Real.exp (q * d - q ^ 2 / 2 * a) - Real.exp ((-q) * d - (-q) ^ 2 / 2 * a)) - 2 * q * d| ≤
      4 * q ^ 2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by
  have e : (Real.exp (q * d - q ^ 2 / 2 * a) - Real.exp ((-q) * d - (-q) ^ 2 / 2 * a)) - 2 * q * d =
      (Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a)) -
      (Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a)) := by
    have h1 : (-q) * d - (-q) ^ 2 / 2 * a = (-1) * q * d - q ^ 2 / 2 * a := by ring
    have h2 : q * d - q ^ 2 / 2 * a = 1 * q * d - q ^ 2 / 2 * a := by ring
    rw [h1, h2]; ring
  rw [e]
  obtain ⟨hp1, hp2⟩ := y_bd q d a hq0 hq1 ha0 1 (by simp)
  obtain ⟨hm1, hm2⟩ := y_bd q d a hq0 hq1 ha0 (-1) (by simp)
  have hz : (|d| + a) ^ 2 * Real.exp (|d| + a) ≤
      2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by
    have := z_exp_bd d a A0 ha0 haA 2
    simpa [Nat.factorial] using this
  have hzz : 0 ≤ |d| + a := by positivity
  have key : ∀ y : ℝ, |y| ≤ q * (|d| + a) → |y| ≤ |d| + a →
      |Real.exp y - 1 - y| ≤ q ^ 2 * ((|d| + a) ^ 2 * Real.exp (|d| + a)) := by
    intro y h1 h2
    refine (R1_bd y).trans ?_
    have h3 : y ^ 2 ≤ (q * (|d| + a)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : Real.exp |y| ≤ Real.exp (|d| + a) := Real.exp_le_exp.2 h2
    calc y ^ 2 * Real.exp |y| ≤ (q * (|d| + a)) ^ 2 * Real.exp (|d| + a) :=
          mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have k1 := key _ hp1 hp2
  have k2 := key _ hm1 hm2
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  calc _ ≤ |Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a)| +
        |Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a)| :=
        abs_sub _ _
    _ ≤ q ^ 2 * ((|d| + a) ^ 2 * Real.exp (|d| + a)) +
        q ^ 2 * ((|d| + a) ^ 2 * Real.exp (|d| + a)) := add_le_add k1 k2
    _ ≤ q ^ 2 * (2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) +
        q ^ 2 * (2 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
        gcongr <;> exact hz
    _ = _ := by ring

lemma pt2 (q d a A0 : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) (haA : a ≤ A0) :
    |(Real.exp (q * d - q ^ 2 / 2 * a) + Real.exp ((-q) * d - (-q) ^ 2 / 2 * a) - 2) -
        q ^ 2 * (d ^ 2 - a)| ≤
      q ^ 3 * (A0 ^ 2 / 4 + 12 * Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
  have e : (Real.exp (q * d - q ^ 2 / 2 * a) + Real.exp ((-q) * d - (-q) ^ 2 / 2 * a) - 2) -
        q ^ 2 * (d ^ 2 - a) = q ^ 4 * a ^ 2 / 4 +
      (Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a) -
        (1 * q * d - q ^ 2 / 2 * a) ^ 2 / 2) +
      (Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a) -
        ((-1) * q * d - q ^ 2 / 2 * a) ^ 2 / 2) := by
    have h1 : (-q) * d - (-q) ^ 2 / 2 * a = (-1) * q * d - q ^ 2 / 2 * a := by ring
    have h2 : q * d - q ^ 2 / 2 * a = 1 * q * d - q ^ 2 / 2 * a := by ring
    rw [h1, h2]; ring
  rw [e]
  obtain ⟨hp1, hp2⟩ := y_bd q d a hq0 hq1 ha0 1 (by simp)
  obtain ⟨hm1, hm2⟩ := y_bd q d a hq0 hq1 ha0 (-1) (by simp)
  have hz : (|d| + a) ^ 3 * Real.exp (|d| + a) ≤
      6 * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d))) := by
    have := z_exp_bd d a A0 ha0 haA 3
    have e6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [e6] at this; linarith
  have key : ∀ y : ℝ, |y| ≤ q * (|d| + a) → |y| ≤ |d| + a →
      |Real.exp y - 1 - y - y ^ 2 / 2| ≤ q ^ 3 * ((|d| + a) ^ 3 * Real.exp (|d| + a)) := by
    intro y h1 h2
    refine (R2_bd y).trans ?_
    have h3 : |y| ^ 3 ≤ (q * (|d| + a)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
    have h4 : Real.exp |y| ≤ Real.exp (|d| + a) := Real.exp_le_exp.2 h2
    calc |y| ^ 3 * Real.exp |y| ≤ (q * (|d| + a)) ^ 3 * Real.exp (|d| + a) :=
          mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have k1 := key _ hp1 hp2
  have k2 := key _ hm1 hm2
  have hq3 : q ^ 3 ≤ q ^ 3 := le_rfl
  have hq4 : q ^ 4 ≤ q ^ 3 := by
    calc q ^ 4 = q ^ 3 * q := by ring
      _ ≤ q ^ 3 * 1 := by gcongr
      _ = q ^ 3 := mul_one _
  have ha2 : a ^ 2 ≤ A0 ^ 2 := pow_le_pow_left₀ ha0 haA 2
  have hE : 0 ≤ Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)) := by positivity
  have hzz : 0 ≤ (|d| + a) ^ 3 * Real.exp (|d| + a) := by positivity
  calc _ ≤ |q ^ 4 * a ^ 2 / 4| +
        |Real.exp (1 * q * d - q ^ 2 / 2 * a) - 1 - (1 * q * d - q ^ 2 / 2 * a) -
          (1 * q * d - q ^ 2 / 2 * a) ^ 2 / 2| +
        |Real.exp ((-1) * q * d - q ^ 2 / 2 * a) - 1 - ((-1) * q * d - q ^ 2 / 2 * a) -
          ((-1) * q * d - q ^ 2 / 2 * a) ^ 2 / 2| := abs_add_three _ _ _
    _ ≤ q ^ 4 * A0 ^ 2 / 4 + q ^ 3 * ((|d| + a) ^ 3 * Real.exp (|d| + a)) +
        q ^ 3 * ((|d| + a) ^ 3 * Real.exp (|d| + a)) := by
        gcongr
        rw [abs_of_nonneg (by positivity)]; gcongr
    _ ≤ q ^ 3 * A0 ^ 2 / 4 + q ^ 3 * (6 * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)))) +
        q ^ 3 * (6 * (Real.exp (2 * A0) * (Real.exp (2 * d) + Real.exp (-2 * d)))) := by
        have hA : 0 ≤ A0 ^ 2 := sq_nonneg _
        gcongr
        all_goals exact mul_le_mul hq3 hz hzz (by positivity)
    _ = _ := by ring

lemma zero_of_le (x C : ℝ) (hC : 0 ≤ C) (h : ∀ q : ℝ, 0 < q → q ≤ 1 → |x| ≤ q * C) : x = 0 := by
  by_contra hx
  have hx' : 0 < |x| := abs_pos.2 hx
  have hq : 0 < min 1 (|x| / (2 * (C + 1))) := lt_min one_pos (by positivity)
  have h1 := h _ hq (min_le_left _ _)
  have h2 : min 1 (|x| / (2 * (C + 1))) * C ≤ |x| / (2 * (C + 1)) * C :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hC
  have h3 : |x| / (2 * (C + 1)) * C < |x| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma exp_le_r (q x y A0 : ℝ) (hy : y ≤ A0) :
    Real.exp (q * x) ≤ Real.exp (q ^ 2 / 2 * A0) * Real.exp (q * x - q ^ 2 / 2 * y) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have : q ^ 2 / 2 * y ≤ q ^ 2 / 2 * A0 := mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

lemma abs_le_E (d : ℝ) : |d| ≤ Real.exp (2 * d) + Real.exp (-2 * d) := by
  have h1 := Real.add_one_le_exp (2 * |d|)
  have h2 := exp2_abs d
  have := abs_nonneg d
  linarith

lemma sq_le_E (d : ℝ) : d ^ 2 ≤ Real.exp (2 * d) + Real.exp (-2 * d) := by
  have h1 := Real.pow_div_factorial_le_exp _ (show 0 ≤ 2 * |d| by positivity) 2
  have h2 := exp2_abs d
  have e : (2 * |d|) ^ 2 / (Nat.factorial 2 : ℝ) = 2 * d ^ 2 := by
    rw [mul_pow, sq_abs]; norm_num [Nat.factorial]; ring
  rw [e] at h1
  nlinarith [sq_nonneg d]

lemma core_generic {P : Measure Ω} (V d a : Ω → ℝ) (A0 : ℝ)
    (hVm : Measurable V) (hdm : Measurable d) (ham : Measurable a)
    (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P)
    (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ A0)
    (hr : ∀ q : ℝ, Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω)) P ∧
      ∫ ω, V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) ∂P = ∫ ω, V ω ∂P) :
    Integrable (fun ω => V ω * d ω) P ∧ ∫ ω, V ω * d ω ∂P = 0 ∧
    Integrable (fun ω => V ω * (d ω ^ 2 - a ω)) P ∧ ∫ ω, V ω * (d ω ^ 2 - a ω) ∂P = 0 := by
  have hEm : Measurable fun ω => Real.exp (2 * d ω) + Real.exp (-2 * d ω) :=
    (Real.measurable_exp.comp (hdm.const_mul 2)).add (Real.measurable_exp.comp (hdm.const_mul (-2)))
  have hG : Integrable (fun ω => V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) P := by
    have h2 := (hr 2).1
    have hm2 := (hr (-2)).1
    refine ((h2.add hm2).const_mul (Real.exp ((2:ℝ) ^ 2 / 2 * A0))).mono'
      (hVm.mul hEm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have e1 := exp_le_r 2 (d ω) (a ω) A0 (ha ω).2
    have e2 := exp_le_r (-2) (d ω) (a ω) A0 (ha ω).2
    rw [neg_sq] at e2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (by positivity))]
    simp only [Pi.add_apply]
    have hv := hV0 ω
    nlinarith [mul_le_mul_of_nonneg_left e1 hv, mul_le_mul_of_nonneg_left e2 hv]
  have hVd : Integrable (fun ω => V ω * d ω) P := by
    refine hG.mono' (hVm.mul hdm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 ω)]
    exact mul_le_mul_of_nonneg_left (abs_le_E _) (hV0 ω)
  have hVd2 : Integrable (fun ω => V ω * (d ω ^ 2 - a ω)) P := by
    refine ((hVi.mul_const A0).add hG).mono' (hVm.mul ((hdm.pow_const 2).sub ham)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 ω)]
    have h1 : |d ω ^ 2 - a ω| ≤ A0 + (Real.exp (2 * d ω) + Real.exp (-2 * d ω)) := by
      rw [abs_le]; have := sq_le_E (d ω); have := (ha ω).1; have := (ha ω).2
      constructor <;> nlinarith [sq_nonneg (d ω)]
    calc V ω * |d ω ^ 2 - a ω| ≤ V ω * (A0 + (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) :=
          mul_le_mul_of_nonneg_left h1 (hV0 ω)
      _ = _ := by simp only [Pi.add_apply]; ring
  set IG := ∫ ω, V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω)) ∂P with hIG
  have hIG0 : 0 ≤ IG := integral_nonneg fun ω => mul_nonneg (hV0 ω) (by positivity)
  have hIV0 : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV0
  refine ⟨hVd, ?_, hVd2, ?_⟩
  · apply zero_of_le _ (2 * Real.exp (2 * A0) * IG) (by positivity)
    intro q hq0 hq1
    have hp := hr q
    have hm := hr (-q)
    have hint : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)) P :=
      (hp.1.sub hm.1).sub (hVd.const_mul (2 * q))
    have hval : ∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)) ∂P =
        -(2 * q * ∫ ω, V ω * d ω ∂P) := by
      have i1 : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
          V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω)) P := hp.1.sub hm.1
      have i2 : Integrable (fun ω => 2 * q * (V ω * d ω)) P := hVd.const_mul (2 * q)
      rw [integral_sub i1 i2, integral_sub hp.1 hm.1, hp.2, hm.2, integral_const_mul]; ring
    have hbd : ‖∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)) ∂P‖ ≤
        ∫ ω, 4 * q ^ 2 * Real.exp (2 * A0) * (V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) ∂P := by
      refine norm_integral_le_of_norm_le (hG.const_mul _) (ae_of_all _ fun ω => ?_)
      have := pt1 q (d ω) (a ω) A0 hq0 hq1 (ha ω).1 (ha ω).2
      rw [Real.norm_eq_abs]
      calc |V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
            V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * q * (V ω * d ω)|
          = V ω * |(Real.exp (q * d ω - q ^ 2 / 2 * a ω) -
            Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω)) - 2 * q * d ω| := by
            rw [← abs_of_nonneg (hV0 ω), ← abs_mul, abs_of_nonneg (hV0 ω)]; congr 1; ring
        _ ≤ V ω * (4 * q ^ 2 * Real.exp (2 * A0) * (Real.exp (2 * d ω) + Real.exp (-2 * d ω))) :=
            mul_le_mul_of_nonneg_left this (hV0 ω)
        _ = _ := by ring
    rw [hval, integral_const_mul, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * q)] at hbd
    by_contra hc
    push_neg at hc
    have : 2 * q * (q * (2 * Real.exp (2 * A0) * IG)) < 2 * q * |∫ ω, V ω * d ω ∂P| :=
      mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith
  · apply zero_of_le _ ((A0 ^ 2 / 4) * ∫ ω, V ω ∂P + 12 * Real.exp (2 * A0) * IG) (by positivity)
    intro q hq0 hq1
    have hp := hr q
    have hm := hr (-q)
    have hval : ∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω - q ^ 2 * (V ω * (d ω ^ 2 - a ω))) ∂P =
        -(q ^ 2 * ∫ ω, V ω * (d ω ^ 2 - a ω) ∂P) := by
      have i0 : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
          V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω)) P := hp.1.add hm.1
      have i1 : Integrable (fun ω => V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
          V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω) P := i0.sub (hVi.const_mul 2)
      have i2 : Integrable (fun ω => q ^ 2 * (V ω * (d ω ^ 2 - a ω))) P := hVd2.const_mul _
      have i3 : Integrable (fun ω => 2 * V ω) P := hVi.const_mul 2
      rw [integral_sub i1 i2, integral_sub i0 i3, integral_add hp.1 hm.1, hp.2, hm.2,
        integral_const_mul, integral_const_mul]; ring
    have hbd : ‖∫ ω, (V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
        V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω - q ^ 2 * (V ω * (d ω ^ 2 - a ω))) ∂P‖ ≤
        ∫ ω, q ^ 3 * ((A0 ^ 2 / 4) * V ω + 12 * Real.exp (2 * A0) *
          (V ω * (Real.exp (2 * d ω) + Real.exp (-2 * d ω)))) ∂P := by
      refine norm_integral_le_of_norm_le
        (((hVi.const_mul _).add (hG.const_mul _)).const_mul _) (ae_of_all _ fun ω => ?_)
      have := pt2 q (d ω) (a ω) A0 hq0 hq1 (ha ω).1 (ha ω).2
      rw [Real.norm_eq_abs]
      calc |V ω * Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
            V ω * Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2 * V ω - q ^ 2 * (V ω * (d ω ^ 2 - a ω))|
          = V ω * |(Real.exp (q * d ω - q ^ 2 / 2 * a ω) +
            Real.exp (-q * d ω - (-q) ^ 2 / 2 * a ω) - 2) - q ^ 2 * (d ω ^ 2 - a ω)| := by
            rw [← abs_of_nonneg (hV0 ω), ← abs_mul, abs_of_nonneg (hV0 ω)]; congr 1; ring
        _ ≤ V ω * (q ^ 3 * (A0 ^ 2 / 4 + 12 * Real.exp (2 * A0) *
              (Real.exp (2 * d ω) + Real.exp (-2 * d ω)))) :=
            mul_le_mul_of_nonneg_left this (hV0 ω)
        _ = _ := by ring
    rw [hval, integral_const_mul, integral_add (hVi.const_mul _) (hG.const_mul _), integral_const_mul,
      integral_const_mul, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < q ^ 2)] at hbd
    by_contra hc
    push_neg at hc
    have : q ^ 2 * (q * ((A0 ^ 2 / 4) * ∫ ω, V ω ∂P + 12 * Real.exp (2 * A0) * IG)) <
        q ^ 2 * |∫ ω, V ω * (d ω ^ 2 - a ω) ∂P| :=
      mul_lt_mul_of_pos_left hc (by positivity)
    nlinarith

lemma ratio_lint (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (q : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (U : Ω → ℝ≥0∞) (hU : Measurable[S.ℱ s] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ∂P = ∫⁻ ω, U ω ∂P := by
  have hEs : Measurable[S.ℱ s] (fun ω => Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) :=
    ((ito_exp_martingale m P S hS q).1 s).measurable
  have key := exp_mart_lintegral m P S hS q hst
    (fun ω => U ω * ENNReal.ofReal (1 / Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)))
    (hU.mul (ENNReal.measurable_ofReal.comp (hEs.const_div 1)))
  calc ∫⁻ ω, U ω * ENNReal.ofReal (Real.exp (q * (S.M t ω - S.M s ω) -
        q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ∂P
      = ∫⁻ ω, U ω * ENNReal.ofReal (1 / Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) *
          ENNReal.ofReal (Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    _ = ∫⁻ ω, U ω * ENNReal.ofReal (1 / Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) *
          ENNReal.ofReal (Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω)) ∂P := key
    _ = ∫⁻ ω, U ω ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
          inv_mul_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, mul_one]

lemma ratio_int (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (q : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) P ∧
    ∫ ω, V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω)) ∂P = ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  have hl := ratio_lint m hS q hst (fun ω => ENNReal.ofReal (V ω)) (ENNReal.measurable_ofReal.comp hVm)
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hmeas : Measurable (fun ω => V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) :=
    hVm'.mul (Real.measurable_exp.comp ((((hR.Mmeas t).sub (hR.Mmeas s)).const_mul q).sub
      (((sigSqInt_meas m hR t).sub (sigSqInt_meas m hR s)).const_mul _)))
  have hfin : ∫⁻ ω, ENNReal.ofReal (V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) ∂P = ∫⁻ ω, ENNReal.ofReal (V ω) ∂P := by
    simp_rw [ENNReal.ofReal_mul (hV0 _)]; exact hl
  have hnn : 0 ≤ᵐ[P] (fun ω => V ω * Real.exp (q * (S.M t ω - S.M s ω) -
      q ^ 2 / 2 * (sigSqInt m S t ω - sigSqInt m S s ω))) :=
    ae_of_all _ fun ω => mul_nonneg (hV0 ω) (Real.exp_pos _).le
  have hVfin : ∫⁻ ω, ENNReal.ofReal (V ω) ∂P < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0)).1 hVi.2
  refine ⟨⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (hfin ▸ hVfin)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV0) hVi.1, hfin]

lemma core_pos (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    {s t : ℝ≥0} (hst : s ≤ t) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVi : Integrable V P) :
    Integrable (fun ω => V ω * (S.M t ω - S.M s ω)) P ∧
    ∫ ω, V ω * (S.M t ω - S.M s ω) ∂P = 0 ∧
    Integrable (fun ω => V ω * ((S.M t ω - S.M s ω) ^ 2 -
      (sigSqInt m S t ω - sigSqInt m S s ω))) P ∧
    ∫ ω, V ω * ((S.M t ω - S.M s ω) ^ 2 - (sigSqInt m S t ω - sigSqInt m S s ω)) ∂P = 0 := by
  have hR := reg_of m P S hS
  exact core_generic V (fun ω => S.M t ω - S.M s ω) (fun ω => sigSqInt m S t ω - sigSqInt m S s ω)
    (smax m * ((t : ℝ) - s)) (hVm.mono (S.ℱ.le s) le_rfl) ((hR.Mmeas t).sub (hR.Mmeas s))
    ((sigSqInt_meas m hR t).sub (sigSqInt_meas m hR s)) hV0 hVi
    (fun ω => sig_incr m hR ω hst) (fun q => ratio_int m hS q hst V hVm hV0 hVi)

lemma core_signed (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    {s t : ℝ≥0} (hst : s ≤ t) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * (S.M t ω - S.M s ω)) P ∧
    ∫ ω, V ω * (S.M t ω - S.M s ω) ∂P = 0 := by
  have hp := core_pos m hS hst (fun ω => max (V ω) 0) (hVm.max measurable_const)
    (fun ω => le_max_right _ _) hVi.pos_part
  have hn := core_pos m hS hst (fun ω => max (-V ω) 0) (hVm.neg.max measurable_const)
    (fun ω => le_max_right _ _) hVi.neg_part
  have e : (fun ω => V ω * (S.M t ω - S.M s ω)) = fun ω =>
      max (V ω) 0 * (S.M t ω - S.M s ω) - max (-V ω) 0 * (S.M t ω - S.M s ω) := by
    funext ω
    rcases le_total 0 (V ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [e]
  exact ⟨hp.1.sub hn.1, by rw [integral_sub hp.1 hn.1, hp.2.1, hn.2.1, sub_zero]⟩

lemma sig_zero (m : Params) (S : Setting Ω) (ω : Ω) : sigSqInt m S 0 ω = 0 := by
  simp [sigSqInt]

lemma sig_adapt (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable[S.ℱ t] (fun ω => sigSqInt m S t ω) := by
  have h1 := ((ito_exp_martingale m P S hS 1).1 t).measurable
  have e : (fun ω => sigSqInt m S t ω) = fun ω =>
      2 * (S.M t ω - Real.log (Real.exp (1 * S.M t ω - 1 ^ 2 / 2 * sigSqInt m S t ω))) := by
    funext ω; rw [Real.log_exp]; ring
  rw [e]
  exact ((M_adapt m hS t).sub h1.log).const_mul 2

theorem mq_main (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) :
    Martingale S.M S.ℱ P ∧
      Martingale (fun t ω => S.M t ω ^ 2 - sigSqInt m S t ω) S.ℱ P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hM0 : ∀ ω, S.M 0 ω = 0 := hS.2.2.2.2.2.2.2.2.2
  -- integrability of M_t and M_t² − Σ_t (take s = 0, V = 1)
  have hone : ∀ t : ℝ≥0, Integrable (S.M t) P ∧
      Integrable (fun ω => S.M t ω ^ 2 - sigSqInt m S t ω) P := by
    intro t
    have h := core_pos m hS (show (0:ℝ≥0) ≤ t from bot_le) (fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one)
      (integrable_const _)
    refine ⟨?_, ?_⟩
    · have := h.1; simp only [hM0, sub_zero, one_mul] at this; exact this
    · have := h.2.2.1; simp only [hM0, sig_zero, sub_zero, one_mul] at this
      simpa [zero_pow two_ne_zero] using this
  have hind : ∀ {s : ℝ≥0} {A : Set Ω}, MeasurableSet[S.ℱ s] A →
      Measurable[S.ℱ s] (A.indicator fun _ => (1 : ℝ)) := fun hA => measurable_const.indicator hA
  have hindI : ∀ {s : ℝ≥0} {A : Set Ω}, MeasurableSet[S.ℱ s] A →
      Integrable (A.indicator fun _ => (1 : ℝ)) P := fun {s} {A} hA =>
    (integrable_const (1 : ℝ)).indicator (S.ℱ.le s _ hA)
  have hsetI : ∀ {s : ℝ≥0} {A : Set Ω} (f : Ω → ℝ), MeasurableSet[S.ℱ s] A →
      ∫ ω in A, f ω ∂P = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * f ω ∂P := by
    intro s A f hA
    rw [← integral_indicator (S.ℱ.le s _ hA)]
    congr 1; funext ω
    by_cases h : ω ∈ A <;> simp [h]
  refine ⟨⟨fun t => (M_adapt m hS t).stronglyMeasurable, fun s t hst => ?_⟩,
    ⟨fun t => ((M_adapt m hS t).pow_const 2 |>.sub (sig_adapt m hS t)).stronglyMeasurable,
      fun s t hst => ?_⟩⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (S.ℱ.le s) (hone t).1
      (fun A _ _ => (hone s).1.integrableOn) (fun A hA _ => ?_)
      (M_adapt m hS s).stronglyMeasurable.aestronglyMeasurable).symm
    have h := core_pos m hS hst _ (hind hA) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (hindI hA)
    rw [hsetI _ hA, hsetI _ hA]
    have e : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * S.M t ω ∂P =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω ∂P +
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (S.M t ω - S.M s ω) ∂P := by
      rw [← integral_add]
      · congr 1; funext ω; ring
      · exact (hone s).1.bdd_mul (c := 1) (hind hA |>.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            by_cases h : ω ∈ A <;> simp [h])
      · exact h.1
    rw [e, h.2.1, add_zero]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (S.ℱ.le s) (hone t).2
      (fun A _ _ => (hone s).2.integrableOn) (fun A hA _ => ?_)
      (((M_adapt m hS s).pow_const 2).sub (sig_adapt m hS s)).stronglyMeasurable.aestronglyMeasurable).symm
    have h := core_pos m hS hst _ (hind hA) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (hindI hA)
    -- the cross term 1_A M_s (M_t - M_s)
    have hX := core_signed m hS hst (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω)
      ((hind hA).mul (M_adapt m hS s))
      ((hone s).1.bdd_mul (c := 1) (hind hA |>.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => by by_cases h : ω ∈ A <;> simp [h]))
    have hI0 : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
        (S.M s ω ^ 2 - sigSqInt m S s ω)) P :=
      (hone s).2.bdd_mul (c := 1) (hind hA |>.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => by by_cases h : ω ∈ A <;> simp [h])
    rw [hsetI _ hA, hsetI _ hA]
    have e : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (S.M t ω ^ 2 - sigSqInt m S t ω) ∂P =
        ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * (S.M s ω ^ 2 - sigSqInt m S s ω) ∂P +
        (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * ((S.M t ω - S.M s ω) ^ 2 -
          (sigSqInt m S t ω - sigSqInt m S s ω)) ∂P +
        2 * ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω * (S.M t ω - S.M s ω) ∂P) := by
      have i1 : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * ((S.M t ω - S.M s ω) ^ 2 -
          (sigSqInt m S t ω - sigSqInt m S s ω))) P := h.2.2.1
      have i2 : Integrable (fun ω => 2 * (A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω *
          (S.M t ω - S.M s ω))) P := hX.1.const_mul 2
      have i3 : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω * ((S.M t ω - S.M s ω) ^ 2 -
          (sigSqInt m S t ω - sigSqInt m S s ω)) + 2 * (A.indicator (fun _ => (1 : ℝ)) ω * S.M s ω *
          (S.M t ω - S.M s ω))) P := i1.add i2
      rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add hI0 i3]
      congr 1; funext ω; ring
    rw [e, h.2.2.2, hX.2, mul_zero, add_zero, add_zero]
end WIN
end MFIrrevMQ

open MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) :
    Martingale S.M S.ℱ P ∧ Martingale (fun t ω => S.M t ω ^ 2 - sigSqInt m S t ω) S.ℱ P :=
  MFIrrevMQ.mq_main m hS
