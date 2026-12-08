-- Prove2me | solution 1 for MFIrrev.Equilibrium.control_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:18:22.669967+00:00
-- url     : https://prove2.me/submissions/58b99de5-f063-410f-be2a-48e0a1a5959e

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevOS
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

section AN

lemma C2_facts {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ContDiffOn ℝ 1 (deriv f) (Ioi 0) ∧ ContinuousOn (deriv (deriv f)) (Ioi 0) ∧
    DifferentiableOn ℝ f (Ioi 0) ∧ DifferentiableOn ℝ (deriv f) (Ioi 0) := by
  have h2 : ContDiffOn ℝ 2 f (Ioi 0) := hf.mono Ioi_subset_Ici_self
  have h1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := h2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h0 : ContDiffOn ℝ 0 (deriv (deriv f)) (Ioi 0) := h1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ⟨h1, h0.continuousOn, h2.differentiableOn (by norm_num), h1.differentiableOn (by norm_num)⟩

lemma d2_eq {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) {y : ℝ} (hy : 0 < y) :
    iteratedDerivWithin 2 f (Ici 0) y = deriv (deriv f) y := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (hf.contDiffAt (Ici_mem_nhds hy))
    (show y ∈ Ici (0 : ℝ) from hy.le), iteratedDeriv_eq_iterate]
  rfl

lemma d2_cont {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ContinuousOn (iteratedDerivWithin 2 f (Ici 0)) (Ici 0) :=
  hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0)

lemma d2_bdd {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (b : ℝ) :
    ∃ B, ∀ y ∈ Ioc 0 b, |deriv (deriv f) y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    ((d2_cont hf).mono Icc_subset_Ici_self)
  refine ⟨B, fun y hy => ?_⟩
  have := hB y ⟨hy.1.le, hy.2⟩
  rwa [d2_eq hf hy.1, Real.norm_eq_abs] at this

lemma d2_upper {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (A s2 : ℝ) (hs2 : 0 < s2)
    (h : ∀ y : ℝ, 0 < y → s2 * y ^ 2 * deriv (deriv f) y ≤ A * (1 + y ^ 2)) :
    ∃ B, 0 ≤ B ∧ ∀ y : ℝ, 0 < y → deriv (deriv f) y ≤ B := by
  obtain ⟨B1, hB1⟩ := d2_bdd hf 1
  refine ⟨max (max B1 0) (2 * |A| / s2), le_max_of_le_left (le_max_right _ _), fun y hy => ?_⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (le_abs_self _).trans ((hB1 y ⟨hy, hy1⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · have h1 := h y hy
    have hy2 : 0 < s2 * y ^ 2 := by positivity
    have h2 : deriv (deriv f) y ≤ A * (1 + y ^ 2) / (s2 * y ^ 2) := by
      rw [le_div_iff₀ hy2]; linarith
    have h3 : A * (1 + y ^ 2) / (s2 * y ^ 2) ≤ 2 * |A| / s2 := by
      rw [div_le_div_iff₀ hy2 hs2]
      have hA := le_abs_self A
      have hA0 := abs_nonneg A
      have hyy : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hyy hA0, mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ) ≤ 1 + y ^ 2)]
    linarith [le_max_right (max B1 0) (2 * |A| / s2)]

lemma d1_lower {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (K B : ℝ) (hB0 : 0 ≤ B)
    (hK : ∀ y : ℝ, 0 ≤ y → |f y| ≤ K * (1 + y ^ 2))
    (hB : ∀ y : ℝ, 0 < y → deriv (deriv f) y ≤ B) :
    ∀ y : ℝ, 0 < y → -(6 * K + B / 2) * (1 + y) ≤ deriv f y := by
  intro y hy
  obtain ⟨h1, -, hd0, hd1⟩ := C2_facts hf
  have hsub : Ici y ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le hy hu
  -- step 1: f'(u) - f'(y) ≤ B (u - y) for u ≥ y
  have step1 : ∀ u, y ≤ u → deriv f u - deriv f y ≤ B * (u - y) := by
    intro u hu
    refine (convex_Ici y).image_sub_le_mul_sub_of_deriv_le
      (h1.continuousOn.mono hsub) (hd1.mono (interior_subset.trans hsub)) (fun z hz => ?_)
      y (Set.mem_Ici.2 le_rfl) u hu hu
    exact hB z (hsub (interior_subset hz))
  -- step 2: g(u) = f u - f'(y) u - B/2 (u-y)^2 is nonincreasing on [y, ∞)
  set c := deriv f y
  have hg : ∀ u ∈ Ioi y, HasDerivAt (fun u => f u - c * u - B / 2 * (u - y) ^ 2)
      (deriv f u - c - B * (u - y)) u := by
    intro u hu
    have hfu : HasDerivAt f (deriv f u) u :=
      (hd0.differentiableAt (isOpen_Ioi.mem_nhds (hsub (Set.mem_Ici.2 (le_of_lt (Set.mem_Ioi.1 hu)))))).hasDerivAt
    have := (hfu.sub ((hasDerivAt_id' u).const_mul c)).sub
      ((((hasDerivAt_id' u).sub_const y).pow 2).const_mul (B / 2))
    refine this.congr_deriv ?_
    push_cast; ring
  have hgc : ContinuousOn (fun u => f u - c * u - B / 2 * (u - y) ^ 2) (Ici y) := by
    have : ContinuousOn f (Ici y) := hd0.continuousOn.mono hsub
    exact (this.sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have step2 := (convex_Ici y).image_sub_le_mul_sub_of_deriv_le hgc
    (fun u hu => by
      rw [interior_Ici] at hu
      exact (hg u hu).differentiableAt.differentiableWithinAt)
    (C := 0) (fun u hu => by
      rw [interior_Ici] at hu
      rw [(hg u hu).deriv]
      have := step1 u (le_of_lt hu); linarith)
    y (Set.mem_Ici.2 le_rfl) (y + (1 + y)) (by simp; linarith) (by linarith)
  simp only [zero_mul] at step2
  have hK1 := hK (y + (1 + y)) (by linarith)
  have hK2 := hK y hy.le
  have hK0 : 0 ≤ K := by
    have := hK 0 le_rfl; have := abs_nonneg (f 0); nlinarith
  rw [abs_le] at hK1 hK2
  have key : -(K * (1 + (y + (1 + y)) ^ 2) + K * (1 + y ^ 2) + B / 2 * (1 + y) ^ 2) ≤ c * (1 + y) := by
    nlinarith [hK1.1, hK2.2]
  have hy1 : 0 < 1 + y := by linarith
  have hb : K * (1 + (y + (1 + y)) ^ 2) + K * (1 + y ^ 2) + B / 2 * (1 + y) ^ 2 ≤
      (6 * K + B / 2) * (1 + y) ^ 2 := by nlinarith
  by_contra hc
  push Not at hc
  have : c * (1 + y) < -(6 * K + B / 2) * (1 + y) * (1 + y) := mul_lt_mul_of_pos_right hc hy1
  nlinarith

end AN

section MO

noncomputable def dM (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ := S.M (s + h) ω - S.M s ω
noncomputable def dA (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  sigSqInt m S (s + h) ω - sigSqInt m S s ω
/-- `Y_{s+h} / Y_s` -/
noncomputable def Rr (m : Params) (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(m.δ * h) - dA m S s h ω / 2 + dM S s h ω)

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma dA_bounds (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    0 ≤ dA m S s h ω ∧ dA m S s h ω ≤ smax m * h := by
  obtain ⟨h1, h2⟩ := sig_incr m hR ω (le_self_add : s ≤ s + h)
  refine ⟨h1, ?_⟩
  have e : ((s + h : ℝ≥0) : ℝ) - s = h := by push_cast; ring
  rw [e] at h2; exact h2

lemma dM_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (dM S s h) :=
  (hR.Mmeas (s + h)).sub (hR.Mmeas s)

lemma dA_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (dA m S s h) :=
  (sigSqInt_meas m hR (s + h)).sub (sigSqInt_meas m hR s)

lemma Rr_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (Rr m S s h) :=
  (((measurable_const.sub ((dA_meas m hR s h).div_const 2)).add (dM_meas hR s h))).exp

lemma Rr_pos (s h : ℝ≥0) (ω : Ω) : 0 < Rr m S s h ω := Real.exp_pos _

lemma ratio_h (hS : IsSetting m P S) (q : ℝ) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Real.exp (q * dM S s h ω - q ^ 2 / 2 * dA m S s h ω)) P ∧
    ∫ ω, V ω * Real.exp (q * dM S s h ω - q ^ 2 / 2 * dA m S s h ω) ∂P = ∫ ω, V ω ∂P :=
  ratio_int m hS q (le_self_add : s ≤ s + h) V hVm hV0 hVi

lemma mo_R (hS : IsSetting m P S) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Rr m S s h ω) P ∧
    ∫ ω, V ω * Rr m S s h ω ∂P = Real.exp (-(m.δ * h)) * ∫ ω, V ω ∂P := by
  have hr := ratio_h m hS 1 s h V hVm hV0 hVi
  have e : (fun ω => V ω * Rr m S s h ω) = fun ω => Real.exp (-(m.δ * h)) *
      (V ω * Real.exp (1 * dM S s h ω - 1 ^ 2 / 2 * dA m S s h ω)) := by
    funext ω; unfold Rr
    rw [show -(m.δ * h) - dA m S s h ω / 2 + dM S s h ω =
      -(m.δ * h) + (1 * dM S s h ω - 1 ^ 2 / 2 * dA m S s h ω) by ring, Real.exp_add]; ring
  rw [e]
  exact ⟨hr.1.const_mul _, by rw [integral_const_mul, hr.2]⟩

lemma exp_abs_le (c x : ℝ) : Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
  rcases abs_choice x with h | h <;> rw [h]
  · linarith [Real.exp_pos (-c * x)]
  · rw [show c * -x = -c * x by ring]; linarith [Real.exp_pos (c * x)]

lemma mo_expabs (hS : IsSetting m P S) (c : ℝ) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * Real.exp (c * |dM S s h ω|)) P ∧
    ∫ ω, V ω * Real.exp (c * |dM S s h ω|) ∂P ≤
      2 * Real.exp (c ^ 2 / 2 * (smax m * h)) * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  have hp := ratio_h m hS c s h V hVm hV0 hVi
  have hm := ratio_h m hS (-c) s h V hVm hV0 hVi
  set K := Real.exp (c ^ 2 / 2 * (smax m * h)) with hK
  have hKm : Real.exp ((-c) ^ 2 / 2 * (smax m * h)) = K := by rw [neg_sq]
  have hpt : ∀ ω, V ω * Real.exp (c * |dM S s h ω|) ≤
      K * (V ω * Real.exp (c * dM S s h ω - c ^ 2 / 2 * dA m S s h ω) +
        V ω * Real.exp (-c * dM S s h ω - (-c) ^ 2 / 2 * dA m S s h ω)) := by
    intro ω
    have ha := (dA_bounds m hR s h ω).2
    have e1 := exp_le_r c (dM S s h ω) (dA m S s h ω) _ ha
    have e2 := exp_le_r (-c) (dM S s h ω) (dA m S s h ω) _ ha
    rw [hKm] at e2
    have e3 := exp_abs_le c (dM S s h ω)
    have hv := hV0 ω
    nlinarith [mul_le_mul_of_nonneg_left e1 hv, mul_le_mul_of_nonneg_left e2 hv,
      mul_le_mul_of_nonneg_left e3 hv]
  have hmeas : Measurable fun ω => V ω * Real.exp (c * |dM S s h ω|) :=
    (hVm.mono (S.ℱ.le s) le_rfl).mul (((dM_meas hR s h).abs.const_mul c).exp)
  have hint : Integrable (fun ω => V ω * Real.exp (c * |dM S s h ω|)) P :=
    ((hp.1.add hm.1).const_mul K).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (Real.exp_pos _).le)]
        exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, V ω * Real.exp (c * |dM S s h ω|) ∂P
      ≤ ∫ ω, K * (V ω * Real.exp (c * dM S s h ω - c ^ 2 / 2 * dA m S s h ω) +
        V ω * Real.exp (-c * dM S s h ω - (-c) ^ 2 / 2 * dA m S s h ω)) ∂P :=
        integral_mono hint ((hp.1.add hm.1).const_mul K) hpt
    _ = 2 * K * ∫ ω, V ω ∂P := by
        rw [integral_const_mul, integral_add hp.1 hm.1, hp.2, hm.2]; ring

lemma pow_le_fact_exp (x r : ℝ) (hr : 0 < r) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * r ^ k * Real.exp (|x| / r) := by
  have h1 := Real.pow_div_factorial_le_exp _ (div_nonneg (abs_nonneg x) hr.le) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  calc |x| ^ k ≤ Real.exp (|x| / r) * (r ^ k * (k.factorial : ℝ)) := h1
    _ = _ := by ring

lemma mo_mom (hS : IsSetting m P S) (k : ℕ) (c0 : ℝ) (hc0 : 0 ≤ c0) (s h : ℝ≥0)
    (hh0 : 0 < (h : ℝ)) (hh1 : (h : ℝ) ≤ 1) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) P ∧
    ∫ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ∂P ≤
      (k.factorial : ℝ) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m)) * Real.sqrt h ^ k *
        ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  set r := Real.sqrt h with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hh0
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hh1
  have hrr : r ^ 2 = h := Real.sq_sqrt hh0.le
  set c := 1 / r + c0 with hc
  have hE := mo_expabs m hS c s h V hVm hV0 hVi
  have hpt : ∀ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ≤
      ((k.factorial : ℝ) * r ^ k) * (V ω * Real.exp (c * |dM S s h ω|)) := by
    intro ω
    have h1 := pow_le_fact_exp (dM S s h ω) r hr0 k
    have e : Real.exp (|dM S s h ω| / r) * Real.exp (c0 * |dM S s h ω|) =
        Real.exp (c * |dM S s h ω|) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; ring
    have hv := hV0 ω
    have he := Real.exp_pos (c0 * |dM S s h ω|)
    calc V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))
        ≤ V ω * ((k.factorial : ℝ) * r ^ k * Real.exp (|dM S s h ω| / r) *
            Real.exp (c0 * |dM S s h ω|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 he.le) hv
      _ = _ := by rw [mul_assoc ((k.factorial : ℝ) * r ^ k), e]; ring
  have hmeas : Measurable fun ω => V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) :=
    (hVm.mono (S.ℱ.le s) le_rfl).mul (((dM_meas hR s h).abs.pow_const k).mul
      (((dM_meas hR s h).abs.const_mul c0).exp))
  have hint : Integrable (fun ω => V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) P :=
    (hE.1.const_mul _).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (by positivity))]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  have hcK : Real.exp (c ^ 2 / 2 * (smax m * h)) ≤ Real.exp ((1 + c0) ^ 2 / 2 * smax m) := by
    apply Real.exp_le_exp.2
    have h1 : c ^ 2 * h = (1 + c0 * r) ^ 2 := by
      rw [← hrr, hc]; field_simp
    have h2 : (1 + c0 * r) ^ 2 ≤ (1 + c0) ^ 2 := by
      have : c0 * r ≤ c0 := by nlinarith
      have : 0 ≤ c0 * r := by positivity
      nlinarith
    have hs := smax_nonneg m
    calc c ^ 2 / 2 * (smax m * h) = (c ^ 2 * h) / 2 * smax m := by ring
      _ ≤ (1 + c0) ^ 2 / 2 * smax m := by rw [h1]; gcongr
  have hIV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV0
  calc ∫ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ∂P
      ≤ ∫ ω, ((k.factorial : ℝ) * r ^ k) * (V ω * Real.exp (c * |dM S s h ω|)) ∂P :=
        integral_mono hint (hE.1.const_mul _) hpt
    _ = ((k.factorial : ℝ) * r ^ k) * ∫ ω, V ω * Real.exp (c * |dM S s h ω|) ∂P :=
        integral_const_mul _ _
    _ ≤ ((k.factorial : ℝ) * r ^ k) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m) * ∫ ω, V ω ∂P) := by
        gcongr
        exact hE.2.trans (by gcongr)
    _ = _ := by ring

lemma mo_markov (hS : IsSetting m P S) (s h : ℝ≥0) (k : Fin 2) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hVi : Integrable V P) :
    ∫ ω, V ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω ∂P =
      ∫ ω, V ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k ∂P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  have hmk := hS.2.2.2.1.2.2.2 s h k
  set g := (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) with hg
  have hgm : Measurable g :=
    measurable_const.indicator ((hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl (measurableSet_singleton k))
  have hgb : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => by
    rw [hg]; by_cases hω : ω ∈ S.ε (s + h) ⁻¹' {k} <;> simp [hω]
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable
    (ae_of_all _ hgb)
  have hVg : Integrable (V * g) P := by
    have := hVi.bdd_mul (c := 1) hgm.aestronglyMeasurable (ae_of_all _ hgb)
    rw [mul_comm]; exact this
  calc ∫ ω, V ω * g ω ∂P = ∫ ω, (V * g) ω ∂P := rfl
    _ = ∫ ω, (P[V * g | S.ℱ s]) ω ∂P := (integral_condExp (S.ℱ.le s)).symm
    _ = ∫ ω, (V * P[g | S.ℱ s]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hVm.stronglyMeasurable hVg hgi)
    _ = ∫ ω, V ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k ∂P :=
        integral_congr_ae (hmk.mono fun ω hω => by simp only [Pi.mul_apply, hω])

end MO
section CMP

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma amgm_R (w r l : ℝ) (hw : 0 ≤ w) (hl : 0 < l) :
    w * r ≤ l / 2 * (w * r ^ 2) + 1 / (2 * l) * w := by
  have h1 : 0 ≤ (l * r - 1) ^ 2 := sq_nonneg _
  have h2 : 2 * l * r ≤ l ^ 2 * r ^ 2 + 1 := by nlinarith
  have h3 : w * (2 * l * r) ≤ w * (l ^ 2 * r ^ 2 + 1) := mul_le_mul_of_nonneg_left h2 hw
  have e : l / 2 * (w * r ^ 2) + 1 / (2 * l) * w = (w * (l ^ 2 * r ^ 2 + 1)) / (2 * l) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

lemma mo_R2_lower (hS : IsSetting m P S) (s h : ℝ≥0) (W : Ω → ℝ)
    (hWm : Measurable[S.ℱ s] W) (hW0 : ∀ ω, 0 ≤ W ω) (hWi : Integrable W P) :
    ENNReal.ofReal (Real.exp (-(2 * (m.δ * h))) * ∫ ω, W ω ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (W ω * Rr m S s h ω ^ 2) ∂P := by
  have hR := reg_of m P S hS
  obtain ⟨i1, e1⟩ := mo_R m hS s h W hWm hW0 hWi
  have hWm' : Measurable W := hWm.mono (S.ℱ.le s) le_rfl
  have hRm : Measurable (Rr m S s h) := Rr_meas m hR s h
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (W ω * Rr m S s h ω ^ 2) ∂P = ⊤
  · rw [hfin]; exact le_top
  have i2 : Integrable (fun ω => W ω * Rr m S s h ω ^ 2) P := by
    refine ⟨(hWm'.mul (hRm.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hW0 ω) (sq_nonneg _))]
    exact lt_top_iff_ne_top.2 hfin
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun ω => mul_nonneg (hW0 ω) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  set l := Real.exp (m.δ * h) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hpt : ∀ ω, W ω * Rr m S s h ω ≤ l / 2 * (W ω * Rr m S s h ω ^ 2) + 1 / (2 * l) * W ω :=
    fun ω => amgm_R (W ω) _ l (hW0 ω) hl0
  have i3 : Integrable (fun ω => l / 2 * (W ω * Rr m S s h ω ^ 2) + 1 / (2 * l) * W ω) P :=
    (i2.const_mul (l / 2)).add (hWi.const_mul (1 / (2 * l)))
  have hint := integral_mono i1 i3 hpt
  rw [integral_add (i2.const_mul (l / 2)) (hWi.const_mul (1 / (2 * l))), integral_const_mul,
    integral_const_mul, e1] at hint
  have hIW : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg hW0
  have el : Real.exp (-(m.δ * h)) = 1 / l := by rw [hl, Real.exp_neg, one_div]
  have e2 : Real.exp (-(2 * (m.δ * h))) = 1 / l ^ 2 := by
    rw [hl, ← Real.exp_nat_mul, Real.exp_neg, one_div]; push_cast; ring_nf
  rw [el] at hint
  rw [e2]
  set J := ∫ ω, W ω * Rr m S s h ω ^ 2 ∂P
  set I0 := ∫ ω, W ω ∂P
  have : 1 / l * I0 / 2 ≤ l / 2 * J := by
    have : 1 / (2 * l) * I0 = 1 / l * I0 / 2 := by field_simp
    linarith
  have h3 : 1 / l ^ 2 * I0 = (1 / l * I0 / 2) * (2 / l) := by field_simp
  rw [h3]
  calc (1 / l * I0 / 2) * (2 / l) ≤ (l / 2 * J) * (2 / l) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = J := by field_simp

lemma X_ratio (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (s h : ℝ≥0) (ω : Ω) :
    X m S x I (s + h) ω = X m S x I s ω * Rr m S s h ω * Real.exp (I (s + h) ω - I s ω) := by
  unfold X Rr dA dM
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

lemma X_adapt (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ)
    (hIa : ∀ t, Measurable[S.ℱ t] (I t)) (t : ℝ≥0) : Measurable[S.ℱ t] (X m S x I t) := by
  unfold X
  exact measurable_const.mul ((((measurable_const.add ((sig_adapt m hS t).div_const 2)).neg).add
    (M_adapt m hS t)).add (hIa t)).exp

lemma x2_comp (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ)
    (hIa : ∀ t, Measurable[S.ℱ t] (I t)) (hImono : ∀ ω, Monotone fun t => I t ω)
    (s h : ℝ≥0) (V : Ω → ℝ) (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) :
    ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
        ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by
  haveI := hS.1
  set U : Ω → ℝ := fun ω => V ω * X m S x I s ω ^ 2 with hU
  have hUm : Measurable[S.ℱ s] U := hVm.mul ((X_adapt m hS x I hIa s).pow_const 2)
  have hU0 : ∀ ω, 0 ≤ U ω := fun ω => mul_nonneg (hV0 ω) (sq_nonneg _)
  set W : ℕ → Ω → ℝ := fun n ω => min (U ω) n with hW
  have hWm : ∀ n, Measurable[S.ℱ s] (W n) := fun n => hUm.min measurable_const
  have hWm' : ∀ n, Measurable (W n) := fun n => (hWm n).mono (S.ℱ.le s) le_rfl
  have hW0 : ∀ n ω, 0 ≤ W n ω := fun n ω => le_min (hU0 ω) (Nat.cast_nonneg n)
  have hWi : ∀ n, Integrable (W n) P := fun n =>
    (integrable_const (n : ℝ)).mono' (hWm' n).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW0 n ω)]; exact min_le_right _ _)
  have key : ∀ n, ∫⁻ ω, ENNReal.ofReal (W n ω) ∂P ≤ ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
      ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by
    intro n
    have h1 := mo_R2_lower m hS s h (W n) (hWm n) (hW0 n) (hWi n)
    have h2 : ∫⁻ ω, ENNReal.ofReal (W n ω * Rr m S s h ω ^ 2) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I (s + h) ω ^ 2) ∂P := by
      refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
      have hr : 0 ≤ Rr m S s h ω ^ 2 := sq_nonneg _
      have a1 : W n ω * Rr m S s h ω ^ 2 ≤ U ω * Rr m S s h ω ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hr
      have hE : 1 ≤ Real.exp (I (s + h) ω - I s ω) ^ 2 := by
        have : 0 ≤ I (s + h) ω - I s ω := sub_nonneg.2 (hImono ω (le_add_of_nonneg_right h.2))
        have := Real.one_le_exp this
        nlinarith
      have a2 : U ω * Rr m S s h ω ^ 2 ≤
          U ω * Rr m S s h ω ^ 2 * Real.exp (I (s + h) ω - I s ω) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (hU0 ω) hr) hE
      have e : V ω * X m S x I (s + h) ω ^ 2 =
          U ω * Rr m S s h ω ^ 2 * Real.exp (I (s + h) ω - I s ω) ^ 2 := by
        rw [X_ratio]; simp only [hU]; ring
      rw [e]; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hWi n) (ae_of_all _ (hW0 n))]
    have e3 : ENNReal.ofReal (∫ ω, W n ω ∂P) = ENNReal.ofReal (Real.exp (2 * (m.δ * h))) *
        ENNReal.ofReal (Real.exp (-(2 * (m.δ * h))) * ∫ ω, W n ω ∂P) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]; simp
    rw [e3]
    gcongr
    exact h1.trans h2
  have hsup : ∀ ω, ENNReal.ofReal (U ω) = ⨆ n : ℕ, ENNReal.ofReal (W n ω) := by
    intro ω
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (U ω)
    exact le_iSup_of_le n (le_of_eq (by simp only [hW, min_eq_left hn]))
  show ∫⁻ ω, ENNReal.ofReal (U ω) ∂P ≤ _
  rw [lintegral_congr hsup, lintegral_iSup (fun n => (hWm' n).ennreal_ofReal)
    (fun a b hab ω => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hab)))]
  exact iSup_le key

end CMP
noncomputable def F (K : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ → ℝ := fun t => Real.exp (MFIrrev.Equilibrium.ext K ω t)

section Ctrl
variable {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ}

lemma ext_nonneg (hK : IsControl S K) (ω : Ω) (t : ℝ) : 0 ≤ MFIrrev.Equilibrium.ext K ω t := by
  unfold MFIrrev.Equilibrium.ext; split_ifs
  · exact le_rfl
  · exact hK.2.1 _ _

lemma F_mono (hK : IsControl S K) (ω : Ω) : Monotone (F K ω) := by
  intro s t hst
  unfold F MFIrrev.Equilibrium.ext
  apply Real.exp_le_exp.2
  by_cases ht : t < 0
  · have hs : s < 0 := lt_of_le_of_lt hst ht
    simp [hs, ht]
  · by_cases hs : s < 0
    · simp only [hs, ht, if_true, if_false]; exact hK.2.1 _ _
    · simp only [hs, ht, if_false]
      exact hK.2.2.1 ω (Real.toNNReal_le_toNNReal hst)

lemma path_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => K s.toNNReal ω) (Ici t) t := by
  have h := hK.2.2.2 ω t.toNNReal
  exact ContinuousWithinAt.comp (g := fun s => K s ω) (f := Real.toNNReal) h
    continuous_real_toNNReal.continuousWithinAt
    (fun s hs => Real.toNNReal_le_toNNReal hs)

lemma F_rc (hK : IsControl S K) (ω : Ω) (t : ℝ) : ContinuousWithinAt (F K ω) (Ioi t) t := by
  by_cases ht : t < 0
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [F, MFIrrev.Equilibrium.ext, show s < 0 from hs]
  · push Not at ht
    have h1 : ContinuousWithinAt (fun s : ℝ => Real.exp (K s.toNNReal ω)) (Ici t) t :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt (path_rc hK ω t)
    refine (h1.congr (fun s hs => ?_) ?_).mono Ioi_subset_Ici_self
    · have : ¬ s < 0 := not_lt.2 (le_trans ht hs)
      simp [F, MFIrrev.Equilibrium.ext, this]
    · have : ¬ t < 0 := not_lt.2 ht
      simp [F, MFIrrev.Equilibrium.ext, this]

lemma stieltjes_coe (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    (F_mono hK ω).stieltjesFunction t = F K ω t :=
  (F_mono hK ω).continuousWithinAt_Ioi_iff_rightLim_eq.1 (F_rc hK ω t)

lemma expMeasure_eq (hK : IsControl S K) (ω : Ω) :
    MFIrrev.Equilibrium.expMeasure K ω = (F_mono hK ω).stieltjesFunction.measure := by
  unfold MFIrrev.Equilibrium.expMeasure
  exact dif_pos (F_mono hK ω)

lemma F_neg (ω : Ω) {t : ℝ} (ht : t < 0) : F K ω t = 1 := by
  simp [F, MFIrrev.Equilibrium.ext, ht]

lemma expMeasure_Iic (hK : IsControl S K) (ω : Ω) (t : ℝ) :
    MFIrrev.Equilibrium.expMeasure K ω (Iic t) = ENNReal.ofReal (F K ω t - 1) := by
  rw [expMeasure_eq hK ω, StieltjesFunction.measure_Iic _ (l := 1), stieltjes_coe hK ω t]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
  rw [stieltjes_coe hK ω s, F_neg ω hs]

end Ctrl

section VRA

lemma wcomp_meas (w : ℝ → Fin 2 → ℝ) (hw : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    {f : Ω → ℝ} {e : Ω → Fin 2} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (he : Measurable e) :
    Measurable fun ω => w (f ω) (e ω) := by
  have h1 : Measurable (fun p : Fin 2 × ℝ => w (max p.2 0) p.1) := by
    refine measurable_from_prod_countable_right (fun j => ?_)
    exact ((hw j).comp_continuous (continuous_id.max continuous_const)
      (fun y => le_max_right y 0)).measurable
  have e1 : (fun ω => w (f ω) (e ω)) =
      (fun p : Fin 2 × ℝ => w (max p.2 0) p.1) ∘ (fun ω => (e ω, f ω)) := by
    funext ω; simp [max_eq_left (hf0 ω)]
  rw [e1]; exact h1.comp (he.prodMk hf)

lemma F_meas {K : ℝ≥0 → Ω → ℝ} (hK : ∀ t, Measurable (K t)) (t : ℝ) :
    Measurable fun ω => F K ω t := by
  unfold F MFIrrev.Equilibrium.ext
  by_cases ht : t < 0
  · simp only [ht, if_true]; exact measurable_const
  · simp only [ht, if_false]; exact (hK _).exp

lemma circT_meas {S : Setting Ω} {K : ℝ≥0 → Ω → ℝ} (hK : IsControl S K)
    (f : Ω × ℝ → ℝ≥0∞) (hf : Measurable f) (T : ℝ) :
    Measurable fun ω => ∫⁻ t in Icc (0 : ℝ) T, f (ω, t) ∂(MFIrrev.Equilibrium.expMeasure K ω) := by
  have hKm : ∀ t, Measurable (K t) := fun t => (hK.1 t).mono (S.ℱ.le t) le_rfl
  have hms_eq : ∀ ω, MFIrrev.Equilibrium.expMeasure K ω (Iic T) = ENNReal.ofReal (F K ω T - 1) :=
    fun ω => expMeasure_Iic hK ω T
  have hms_fin : ∀ ω, MFIrrev.Equilibrium.expMeasure K ω (Iic T) ≠ ⊤ := fun ω => by
    rw [hms_eq]; exact ENNReal.ofReal_ne_top
  have hms_m : Measurable fun ω => MFIrrev.Equilibrium.expMeasure K ω (Iic T) := by
    simp_rw [hms_eq]; exact ((F_meas hKm T).sub_const 1).ennreal_ofReal
  let ν : Ω → Measure ℝ := fun ω =>
    (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T))⁻¹ • (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic T)
  have hν_apply : ∀ ω (s : Set ℝ), ν ω s = (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T))⁻¹ *
      (MFIrrev.Equilibrium.expMeasure K ω).restrict (Iic T) s := fun ω s => by
    simp only [ν, Measure.smul_apply, smul_eq_mul]
  have hν_univ : ∀ ω, ν ω univ ≤ 1 := fun ω => by
    rw [hν_apply, Measure.restrict_apply_univ]
    rw [ENNReal.inv_mul_le_iff (by simp) (by simp [hms_fin ω])]
    simp
  haveI hνfin : ∀ ω, IsFiniteMeasure (ν ω) := fun ω =>
    ⟨(hν_univ ω).trans_lt ENNReal.one_lt_top⟩
  have hνm : Measurable ν := by
    refine Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
    · rintro s ⟨u, rfl⟩
      simp_rw [hν_apply, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
      refine ((measurable_const.add hms_m).inv).mul ?_
      simp_rw [expMeasure_Iic hK]
      exact ((F_meas hKm _).sub_const 1).ennreal_ofReal
    · simp_rw [hν_apply, Measure.restrict_apply_univ]
      exact ((measurable_const.add hms_m).inv).mul hms_m
  let κ : ProbabilityTheory.Kernel Ω ℝ := ⟨ν, hνm⟩
  haveI : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun ω => hν_univ ω⟩⟩
  have hint : Measurable fun ω => ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂κ ω := by
    refine Measurable.lintegral_kernel_prod_right (f := fun ω t =>
      (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t) ?_
    have : Function.uncurry (fun ω t => (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t) =
        fun p : Ω × ℝ => if p.2 ∈ Icc (0 : ℝ) T then f p else 0 := by
      funext p; simp [Function.uncurry, Set.indicator_apply]
    rw [this]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) hf measurable_const
  have heq : ∀ ω, ∫⁻ t in Icc (0 : ℝ) T, f (ω, t) ∂(MFIrrev.Equilibrium.expMeasure K ω) =
      (1 + MFIrrev.Equilibrium.expMeasure K ω (Iic T)) *
        ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂κ ω := by
    intro ω
    show _ = _ * ∫⁻ t, (Icc (0 : ℝ) T).indicator (fun t => f (ω, t)) t ∂ν ω
    simp only [ν]
    rw [lintegral_smul_measure, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 Icc_subset_Iic_self, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp [hms_fin ω]), one_mul]
  simp_rw [heq]
  exact (measurable_const.add hms_m).mul hint

end VRA
section CB

lemma grid_le (μ : Measure ℝ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ) (f : ℝ → ℝ≥0∞)
    (c : ℕ → ℝ≥0∞) (ε : ℝ≥0∞) (hc : ∀ k < N, ∀ t ∈ Ioc (s k) (s (k + 1)), c k ≤ f t + ε) :
    ∑ k ∈ Finset.range N, c k * μ (Ioc (s k) (s (k + 1))) ≤
      ∫⁻ t in Ioc (s 0) (s N), f t ∂μ + ε * μ (Ioc (s 0) (s N)) := by
  have h1 : ∀ k ∈ Finset.range N, c k * μ (Ioc (s k) (s (k + 1))) ≤
      ∫⁻ t in Ioc (s k) (s (k + 1)), (f t + ε) ∂μ := by
    intro k hk
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioc fun t ht => hc k (Finset.mem_range.1 hk) t ht
  refine (Finset.sum_le_sum h1).trans ?_
  have hd : Pairwise (Function.onFun Disjoint fun k => Ioc (s k) (s (k + 1))) := by
    have := hs.pairwise_disjoint_on_Ioc_succ
    simpa [Order.succ_eq_add_one] using this
  rw [← lintegral_biUnion_finset (t := fun k => Ioc (s k) (s (k + 1))) (fun a _ b _ hab => hd hab)
    (fun k _ => measurableSet_Ioc)]
  have hsub : (⋃ k ∈ Finset.range N, Ioc (s k) (s (k + 1))) ⊆ Ioc (s 0) (s N) := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_range] at ht
    obtain ⟨k, hk, h1, h2⟩ := ht
    exact ⟨lt_of_le_of_lt (hs (Nat.zero_le k)) h1, h2.trans (hs (Nat.succ_le_of_lt hk))⟩
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]

lemma rev_fatou_sq {P : Measure Ω} [IsFiniteMeasure P] (f : ℕ → Ω → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) (B : ℝ≥0∞) (hB : B ≠ ⊤) (hsq : ∀ j, ∫⁻ ω, f j ω ^ 2 ∂P ≤ B)
    (a : ℝ≥0∞) (ha : ∀ j, a ≤ ∫⁻ ω, f j ω ∂P) :
    a ≤ ∫⁻ ω, limsup (fun j => f j ω) atTop ∂P := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  set K : ℝ≥0∞ := B / ε + 1 with hK
  have hK0 : K ≠ 0 := by simp [hK]
  have hKt : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hB hε0, ENNReal.one_ne_top⟩
  have hBK : B / K ≤ ε := by
    apply ENNReal.div_le_of_le_mul
    calc B = ε * (B / ε) := (ENNReal.mul_div_cancel hε0 ENNReal.coe_ne_top).symm
      _ ≤ ε * K := by gcongr; exact le_self_add
  have hpt : ∀ j ω, f j ω ≤ min (f j ω) K + f j ω ^ 2 / K := by
    intro j ω
    by_cases h : f j ω ≤ K
    · rw [min_eq_left h]; exact le_self_add
    · push Not at h
      refine le_add_left ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), pow_two]
      gcongr
  have hint : ∀ j, a ≤ ∫⁻ ω, min (f j ω) K ∂P + B / K := by
    intro j
    refine (ha j).trans ?_
    calc ∫⁻ ω, f j ω ∂P ≤ ∫⁻ ω, (min (f j ω) K + f j ω ^ 2 / K) ∂P := lintegral_mono (hpt j)
      _ = ∫⁻ ω, min (f j ω) K ∂P + ∫⁻ ω, f j ω ^ 2 / K ∂P :=
          lintegral_add_right _ (((hf j).pow_const 2).div_const K)
      _ ≤ ∫⁻ ω, min (f j ω) K ∂P + B / K := by
          gcongr
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const _ ((hf j).pow_const 2)]
          gcongr
          exact hsq j
  have hfin : ∫⁻ _ : Ω, K ∂P ≠ ⊤ := by
    rw [lintegral_const]; exact ENNReal.mul_ne_top hKt (measure_ne_top P _)
  have hlim := limsup_lintegral_le (μ := P) (fun _ => K) (fun j => (hf j).min measurable_const)
    (fun j => ae_of_all _ fun ω => min_le_right _ _) hfin
  have h2 : a ≤ limsup (fun j => ∫⁻ ω, min (f j ω) K ∂P + B / K) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall hint)
  have h3 : limsup (fun j => ∫⁻ ω, min (f j ω) K ∂P + B / K) atTop ≤
      limsup (fun j => ∫⁻ ω, min (f j ω) K ∂P) atTop + B / K := by
    rw [limsup_add_const atTop (fun j => ∫⁻ ω, min (f j ω) K ∂P) (B / K) (by isBoundedDefault)
      (by isBoundedDefault)]
  have h4 : ∫⁻ ω, limsup (fun j => min (f j ω) K) atTop ∂P ≤
      ∫⁻ ω, limsup (fun j => f j ω) atTop ∂P :=
    lintegral_mono fun ω => limsup_le_limsup (Eventually.of_forall fun j => min_le_left _ _)
  calc a ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ ∫⁻ ω, limsup (fun j => f j ω) atTop ∂P + ε := by
        gcongr
        · exact hlim.trans h4

lemma sum_range_mul' (h : ℕ → ℝ) (N j : ℕ) :
    ∑ m ∈ Finset.range (N * j), h m = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range j, h (k * j + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (N + 1) * j = N * j + j by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma refine_le (T : ℝ) (φ G : ℝ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ t, 0 ≤ φ t) (hG : Monotone G)
    (hT : 0 ≤ T) (N j : ℕ) (hj : 0 < j) :
    ∑ k ∈ Finset.range N, φ (T * (k + 1) / N) * (G (T * (k + 1) / N) - G (T * k / N)) ≤
      ∑ m ∈ Finset.range (N * j), φ (T * (m + 1) / (N * j : ℕ)) *
        (G (T * (m + 1) / (N * j : ℕ)) - G (T * m / (N * j : ℕ))) := by
  rw [sum_range_mul']
  refine Finset.sum_le_sum fun k hk => ?_
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  set s : ℕ → ℝ := fun m => T * m / (N * j : ℕ) with hs
  have hsm : Monotone s := fun a b hab => by
    simp only [hs]; gcongr
  have e1 : ∀ i, s (k * j + i + 1) = T * ((k * j + i : ℕ) + 1) / (N * j : ℕ) := fun i => by
    simp only [hs]; push_cast; ring
  have e2 : ∀ i, s (k * j + i) = T * ((k * j + i : ℕ)) / (N * j : ℕ) := fun i => rfl
  have eL : s (k * j + j) = T * (k + 1) / N := by
    simp only [hs]
    by_cases hN : (N : ℝ) = 0
    · push_cast; simp [hN]
    · push_cast; field_simp
  have eR : s (k * j + 0) = T * k / N := by
    simp only [hs]
    by_cases hN : (N : ℝ) = 0
    · push_cast; simp [hN]
    · push_cast; field_simp; ring
  have tele : ∑ i ∈ Finset.range j, (G (s (k * j + i + 1)) - G (s (k * j + i))) =
      G (s (k * j + j)) - G (s (k * j + 0)) := by
    exact Finset.sum_range_sub (fun i => G (s (k * j + i))) j
  calc φ (T * (k + 1) / N) * (G (T * (k + 1) / N) - G (T * k / N))
      = ∑ i ∈ Finset.range j, φ (T * (k + 1) / N) * (G (s (k * j + i + 1)) - G (s (k * j + i))) := by
        rw [← Finset.mul_sum, tele, eL, eR]
    _ ≤ ∑ i ∈ Finset.range j, φ (s (k * j + i + 1)) * (G (s (k * j + i + 1)) - G (s (k * j + i))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hd : 0 ≤ G (s (k * j + i + 1)) - G (s (k * j + i)) :=
          sub_nonneg.2 (hG (hsm (Nat.le_succ _)))
        refine mul_le_mul_of_nonneg_right (hφ ?_) hd
        rw [← eL]; exact hsm (by have := Finset.mem_range.1 hi; omega)
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e1, e2]

end CB
section CB2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

/-- the exponential martingale `exp(q M_t − q²/2 ∫₀ᵗ σ²)` -/
noncomputable def Mq (S : Setting Ω) (q : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω)

lemma Mq_pos (q : ℝ) (t : ℝ≥0) (ω : Ω) : 0 < Mq m S q t ω := Real.exp_pos _

lemma Mq_meas (hR : Reg S) (q : ℝ) (t : ℝ≥0) : Measurable (Mq m S q t) :=
  ((measurable_const.mul (hR.Mmeas t)).sub (measurable_const.mul (sigSqInt_meas m hR t))).exp

lemma tower (hS : IsSetting m P S) (q : ℝ) {u T : ℝ≥0} (huT : u ≤ T) (U : Ω → ℝ≥0∞)
    (hU : Measurable[S.ℱ u] U) :
    ∫⁻ ω, U ω * ENNReal.ofReal (Mq m S q u ω) ∂P = ∫⁻ ω, U ω * ENNReal.ofReal (Mq m S q T ω) ∂P :=
  (exp_mart_lintegral m P S hS q huT U hU).symm

lemma EMq (hS : IsSetting m P S) (q : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Mq m S q T ω) ∂P = 1 := by
  haveI := hS.1
  have h := tower m hS q (zero_le : (0 : ℝ≥0) ≤ T) (fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [← h]
  have e : ∀ ω, Mq m S q 0 ω = 1 := fun ω => by
    simp [Mq, hS.2.2.2.2.2.2.2.2.2 ω, sig_zero]
  simp [e]

lemma M1_sq (hR : Reg S) {t T : ℝ≥0} (htT : t ≤ T) (ω : Ω) :
    Mq m S 1 t ω ^ 2 ≤ Mq m S 2 t ω * Real.exp (smax m * T) := by
  unfold Mq
  rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := sigSqInt_le m hR t ω
  have h2 : smax m * (t : ℝ) ≤ smax m * T :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast htT) (smax_nonneg m)
  linarith

lemma F_coe {I : ℝ≥0 → Ω → ℝ} (ω : Ω) (t : ℝ≥0) : F I ω (t : ℝ) = Real.exp (I t ω) := by
  simp [F, MFIrrev.Equilibrium.ext]

lemma F_ge_one {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (ω : Ω) (t : ℝ) : 1 ≤ F I ω t := by
  unfold F; exact Real.one_le_exp (ext_nonneg hI ω t)

lemma mu_Ioc {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (ω : Ω) (a b : ℝ) :
    expMeasure I ω (Ioc a b) = ENNReal.ofReal (F I ω b - F I ω a) := by
  rw [expMeasure_eq hI ω, StieltjesFunction.measure_Ioc, stieltjes_coe hI ω, stieltjes_coe hI ω]

lemma trunc_nonneg {a b : ℝ} (L : ℝ) (h : a ≤ b) : 0 ≤ min b L - min a L :=
  sub_nonneg.2 (min_le_min_right L h)

lemma trunc_le {a b : ℝ} (L : ℝ) (h : a ≤ b) : min b L - min a L ≤ b - a := by
  rcases min_cases b L with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases a L with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3] <;> linarith

lemma trunc_mono {a b L L' : ℝ} (h : a ≤ b) (hL : L ≤ L') :
    min b L - min a L ≤ min b L' - min a L' := by
  rcases min_cases b L with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases a L with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases b L' with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases min_cases a L' with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h1, h3, h5, h7] <;> linarith

lemma trunc_eq {a b L : ℝ} (hb : b ≤ L) (h : a ≤ b) : min b L - min a L = b - a := by
  rw [min_eq_left hb, min_eq_left (h.trans hb)]

lemma cs_sum (s : Finset ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 * b i) * ∑ i ∈ s, b i :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => mul_nonneg (sq_nonneg _) (hb i))
    (fun i _ => hb i) (fun i _ => le_of_eq (by ring))

/-- the integrand `e^{−(ρ+δ)t} M¹_t` -/
noncomputable def gfun (S : Setting Ω) (ω : Ω) (t : ℝ) : ℝ :=
  Real.exp (-((m.ρ + m.δ) * t)) * Mq m S 1 t.toNNReal ω

lemma gfun_cont (hR : Reg S) (ω : Ω) : Continuous (gfun m S ω) := by
  unfold gfun Mq
  have h1 := (hR.Mcont ω).comp continuous_real_toNNReal
  have h2 := (sigSqInt_cont m hR ω).comp continuous_real_toNNReal
  exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-((m.ρ + m.δ) * t))).mul
    (((continuous_const.mul h1).sub (continuous_const.mul h2)).rexp)

lemma gfun_unif (hR : Reg S) (ω : Ω) (T : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    ∃ j0 : ℕ, ∀ j, j0 ≤ j → ∀ k < N * (j + 1), ∀ t ∈ Ioc ((T : ℝ) * k / (N * (j + 1) : ℕ))
      ((T : ℝ) * (k + 1) / (N * (j + 1) : ℕ)),
      gfun m S ω ((T : ℝ) * (k + 1) / (N * (j + 1) : ℕ)) ≤ gfun m S ω t + ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) T)
    (gfun_cont m hR ω).continuousOn
  obtain ⟨δ, hδ, hδu⟩ := (Metric.uniformContinuousOn_iff_le.1 hu) ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_ge ((T : ℝ) / δ)
  refine ⟨j0, fun j hj k hk t ht => ?_⟩
  have hNj : (0 : ℝ) < (N * (j + 1) : ℕ) := by exact_mod_cast Nat.mul_pos hN (Nat.succ_pos j)
  have hT0 : (0 : ℝ) ≤ T := T.2
  set D : ℝ := ((N * (j + 1) : ℕ) : ℝ) with hD
  have hk' : (k : ℝ) + 1 ≤ D := by rw [hD]; exact_mod_cast hk
  have hs1 : 0 ≤ (T : ℝ) * (k + 1) / D := by positivity
  have hs2 : (T : ℝ) * (k + 1) / D ≤ T := by
    rw [div_le_iff₀ hNj]; nlinarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
  have hmesh : (T : ℝ) * (k + 1) / D - T * k / D ≤ δ := by
    rw [show (T : ℝ) * (k + 1) / D - T * k / D = T / D by ring, div_le_iff₀ hNj]
    have hD1 : (j0 : ℝ) + 1 ≤ D := by
      rw [hD]; push_cast
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have : (j0 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
    have : (T : ℝ) / δ ≤ D := hj0.trans (by linarith)
    rw [div_le_iff₀ hδ] at this; linarith
  have hd : dist ((T : ℝ) * (k + 1) / D) t ≤ δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have := hδu _ ⟨hs1, hs2⟩ t ⟨ht0, ht.2.trans hs2⟩ hd
  rw [Real.dist_eq] at this
  linarith [le_abs_self (gfun m S ω ((T : ℝ) * (k + 1) / D) - gfun m S ω t)]

end CB2
section CB3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma F_adapt {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) {t : ℝ} (ht : 0 ≤ t) {u : ℝ≥0}
    (hu : t.toNNReal ≤ u) : Measurable[S.ℱ u] fun ω => F I ω t := by
  have e : (fun ω => F I ω t) = fun ω => Real.exp (I t.toNNReal ω) := by
    funext ω; simp [F, MFIrrev.Equilibrium.ext, not_lt.2 ht]
  rw [e]; exact ((hI.1 _).mono (S.ℱ.mono hu) le_rfl).exp

lemma tower_sum (hS : IsSetting m P S) (q : ℝ) (T : ℝ≥0) (s : Finset ℕ) (u : ℕ → ℝ≥0)
    (hu : ∀ k ∈ s, u k ≤ T) (c : ℕ → Ω → ℝ) (hc0 : ∀ k ω, 0 ≤ c k ω)
    (hcm : ∀ k ∈ s, Measurable[S.ℱ (u k)] (c k)) :
    ∫⁻ ω, ENNReal.ofReal (∑ k ∈ s, c k ω * Mq m S q (u k) ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (∑ k ∈ s, c k ω * Mq m S q T ω) ∂P := by
  have hR := reg_of m P S hS
  have hcm' : ∀ k ∈ s, Measurable (c k) := fun k hk => (hcm k hk).mono (S.ℱ.le _) le_rfl
  have e1 : ∀ (v : ℕ → ℝ≥0) ω, ENNReal.ofReal (∑ k ∈ s, c k ω * Mq m S q (v k) ω) =
      ∑ k ∈ s, ENNReal.ofReal (c k ω) * ENNReal.ofReal (Mq m S q (v k) ω) := fun v ω => by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc0 k ω) (Mq_pos m q _ ω).le)]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hc0 k ω)
  simp_rw [e1 u, e1 (fun _ => T)]
  rw [lintegral_finset_sum (f := fun k ω => ENNReal.ofReal (c k ω) * ENNReal.ofReal (Mq m S q (u k) ω)) _
      (fun k hk => (hcm' k hk).ennreal_ofReal.mul (Mq_meas m hR q _).ennreal_ofReal),
    lintegral_finset_sum (f := fun k ω => ENNReal.ofReal (c k ω) * ENNReal.ofReal (Mq m S q T ω)) _
      (fun k hk => (hcm' k hk).ennreal_ofReal.mul (Mq_meas m hR q _).ennreal_ofReal)]
  exact Finset.sum_congr rfl fun k hk => tower m hS q (hu k hk) _ (hcm k hk).ennreal_ofReal

lemma trunc_sum_le (G : ℝ → ℝ) (hG : Monotone G) (hG0 : ∀ t, 0 ≤ G t) (T : ℝ) (n : ℕ) (L : ℝ)
    (hL : 0 ≤ L) :
    ∑ k ∈ Finset.range n, (min (G (T * (k + 1) / n)) L - min (G (T * k / n)) L) ≤ L := by
  have e : ∑ k ∈ Finset.range n, (min (G (T * (k + 1) / n)) L - min (G (T * k / n)) L) =
      ∑ k ∈ Finset.range n, (min (G (T * ((k + 1 : ℕ) : ℝ) / n)) L - min (G (T * (k : ℕ) / n)) L) := by
    refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
  rw [e, Finset.sum_range_sub (fun k => min (G (T * (k : ℕ) / n)) L)]
  have := le_min (hG0 (T * ((0 : ℕ) : ℝ) / n)) hL
  linarith [min_le_right (G (T * ((n : ℕ) : ℝ) / n)) L]

lemma sq_pt (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (s : Finset ℕ) (a b c : ℕ → ℝ) (L : ℝ)
    (hb : ∀ i, 0 ≤ b i) (ha0 : ∀ i, 0 ≤ a i) (hac : ∀ i ∈ s, a i ^ 2 ≤ c i) (hbL : ∑ i ∈ s, b i ≤ L) :
    (v * ∑ i ∈ s, a i * b i) ^ 2 ≤ L * ∑ i ∈ s, b i * c i := by
  have hS0 : 0 ≤ ∑ i ∈ s, a i * b i := Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (hb i)
  have h1 : (v * ∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i * b i) ^ 2 := by
    rw [mul_pow]
    have : v ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (∑ i ∈ s, a i * b i)]
  have h2 := cs_sum s a b hb
  have h3 : ∑ i ∈ s, a i ^ 2 * b i ≤ ∑ i ∈ s, b i * c i :=
    Finset.sum_le_sum fun i hi => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hac i hi) (hb i)
  have h4 : 0 ≤ ∑ i ∈ s, a i ^ 2 * b i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hb i)
  have hb0 : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i _ => hb i
  calc (v * ∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 * b i) * ∑ i ∈ s, b i := h1.trans h2
    _ ≤ (∑ i ∈ s, b i * c i) * L := mul_le_mul h3 hbL hb0 (h4.trans h3)
    _ = L * ∑ i ∈ s, b i * c i := by ring

end CB3
section CB4

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma grid_pts (T : ℝ) (hT : 0 ≤ T) (n k : ℕ) (hk : k < n) :
    0 ≤ T * k / n ∧ T * k / n ≤ T * (k + 1) / n ∧ T * (k + 1) / n ≤ T := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  refine ⟨by positivity, by gcongr; linarith, ?_⟩
  rw [div_le_iff₀ hn]; nlinarith

lemma ctrl_bd (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (hρδ : 0 ≤ m.ρ + m.δ) (T : ℝ≥0) (N : ℕ) (hN : 0 < N) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (V ω * Mq m S 1 T ω * ∑ k ∈ Finset.range N,
      Real.exp (-((m.ρ + m.δ) * ((T : ℝ) * (k + 1) / N))) *
        (F I ω ((T : ℝ) * (k + 1) / N) - F I ω ((T : ℝ) * k / N))) ∂P ≤
    ∫⁻ ω, ENNReal.ofReal (V ω) *
      ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (gfun m S ω t) ∂(expMeasure I ω) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  set φ : ℝ → ℝ := fun t => Real.exp (-((m.ρ + m.δ) * t)) with hφ
  have hφa : Antitone φ := fun a b hab => Real.exp_le_exp.2 (by nlinarith)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => (Real.exp_pos _).le
  have hφ1 : ∀ t, 0 ≤ t → φ t ≤ 1 := fun t ht => Real.exp_le_one_iff.2 (by nlinarith)
  have hIm : ∀ t, Measurable (I t) := fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl
  have hVm' : Measurable V := hVm.mono (S.ℱ.le 0) le_rfl
  have hFm : ∀ t, Measurable fun ω => F I ω t := F_meas hIm
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hFmono : ∀ ω, Monotone (F I ω) := F_mono hI
  -- adaptedness of the grid quantities
  have hVu : ∀ u : ℝ≥0, Measurable[S.ℱ u] V := fun u => hVm.mono (S.ℱ.mono zero_le) le_rfl
  have hadapt : ∀ (n k : ℕ), k < n → ∀ L : ℝ,
      Measurable[S.ℱ ((T : ℝ) * (k + 1) / n).toNNReal] (fun ω => V ω * φ ((T : ℝ) * (k + 1) / n) *
        (min (F I ω ((T : ℝ) * (k + 1) / n)) L - min (F I ω ((T : ℝ) * k / n)) L)) := by
    intro n k hk L
    obtain ⟨g0, g1, g2⟩ := grid_pts T hT0 n k hk
    have a1 := F_adapt hI (le_trans g0 g1) (le_refl (((T : ℝ) * (k + 1) / n).toNNReal))
    have a2 := F_adapt hI g0 (Real.toNNReal_le_toNNReal g1)
    exact ((hVu _).mul measurable_const).mul ((a1.min measurable_const).sub (a2.min measurable_const))
  have huT : ∀ (n k : ℕ), k < n → ((T : ℝ) * (k + 1) / n).toNNReal ≤ T := fun n k hk => by
    rw [Real.toNNReal_le_iff_le_coe]; exact (grid_pts T hT0 n k hk).2.2
  have htrunc0 : ∀ ω (n k : ℕ) (L : ℝ), 0 ≤ min (F I ω ((T : ℝ) * (k + 1) / n)) L -
      min (F I ω ((T : ℝ) * k / n)) L := fun ω n k L => by
    refine trunc_nonneg L (hFmono ω ?_)
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    · have : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
      gcongr; linarith
  ------------------------------------------------------------------
  -- Step 1: truncation
  set Gt : ℕ → Ω → ℝ≥0∞ := fun L ω => ENNReal.ofReal (V ω * Mq m S 1 T ω *
    ∑ k ∈ Finset.range N, φ ((T : ℝ) * (k + 1) / N) *
      (min (F I ω ((T : ℝ) * (k + 1) / N)) L - min (F I ω ((T : ℝ) * k / N)) L)) with hGt
  have hGtm : ∀ L, Measurable (Gt L) := fun L =>
    ((hVm'.mul (Mq_meas m hR 1 T)).mul (Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (((hFm _).min measurable_const).sub ((hFm _).min measurable_const)))).ennreal_ofReal
  have hGtmono : Monotone Gt := by
    intro L L' hLL' ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
      (mul_nonneg (hV0 ω) (Mq_pos m 1 T ω).le))
    refine mul_le_mul_of_nonneg_left (trunc_mono (hFmono ω ?_) (by exact_mod_cast hLL')) (hφ0 _)
    exact (grid_pts T hT0 N k (Finset.mem_range.1 hk)).2.1
  have step1 : ∫⁻ ω, ENNReal.ofReal (V ω * Mq m S 1 T ω * ∑ k ∈ Finset.range N,
      Real.exp (-((m.ρ + m.δ) * ((T : ℝ) * (k + 1) / N))) *
        (F I ω ((T : ℝ) * (k + 1) / N) - F I ω ((T : ℝ) * k / N))) ∂P ≤ ⨆ L, ∫⁻ ω, Gt L ω ∂P := by
    rw [← lintegral_iSup hGtm hGtmono]
    refine lintegral_mono fun ω => ?_
    obtain ⟨L0, hL0⟩ := exists_nat_ge (F I ω T)
    refine le_iSup_of_le L0 (le_of_eq ?_)
    simp only [hGt]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨g0, g1, g2⟩ := grid_pts T hT0 N k (Finset.mem_range.1 hk)
    rw [trunc_eq ((hFmono ω g2).trans hL0) (hFmono ω g1)]
  refine step1.trans (iSup_le fun L => ?_)
  ------------------------------------------------------------------
  -- Step 2: fixed truncation level
  set Lr : ℝ := (L : ℝ) with hLr
  have hLr0 : 0 ≤ Lr := Nat.cast_nonneg L
  set f : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (V ω * ∑ k ∈ Finset.range (N * (j + 1)),
      φ ((T : ℝ) * (k + 1) / (N * (j + 1) : ℕ)) *
        Mq m S 1 ((T : ℝ) * (k + 1) / (N * (j + 1) : ℕ)).toNNReal ω *
        (min (F I ω ((T : ℝ) * (k + 1) / (N * (j + 1) : ℕ))) Lr -
          min (F I ω ((T : ℝ) * k / (N * (j + 1) : ℕ))) Lr)) with hf
  have hfm : ∀ j, Measurable (f j) := fun j =>
    (hVm'.mul (Finset.measurable_sum _ fun k _ => ((measurable_const.mul (Mq_meas m hR 1 _)).mul
      (((hFm _).min measurable_const).sub ((hFm _).min measurable_const))))).ennreal_ofReal
  -- Claim A
  have claimA : ∀ j, ∫⁻ ω, Gt L ω ∂P ≤ ∫⁻ ω, f j ω ∂P := by
    intro j
    set n := N * (j + 1) with hn
    have hn0 : 0 < n := Nat.mul_pos hN (Nat.succ_pos j)
    have h1 : ∫⁻ ω, Gt L ω ∂P ≤ ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range n,
        (V ω * φ ((T : ℝ) * (k + 1) / (n : ℕ)) *
          (min (F I ω ((T : ℝ) * (k + 1) / (n : ℕ))) Lr - min (F I ω ((T : ℝ) * k / (n : ℕ))) Lr)) *
          Mq m S 1 T ω) ∂P := by
      refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
      have hr := refine_le (T : ℝ) φ (fun t => min (F I ω t) Lr) hφa hφ0
        (fun a b hab => min_le_min_right _ (hFmono ω hab)) hT0 N (j + 1) (Nat.succ_pos j)
      have e : ∑ k ∈ Finset.range n, (V ω * φ ((T : ℝ) * (k + 1) / (n : ℕ)) *
          (min (F I ω ((T : ℝ) * (k + 1) / (n : ℕ))) Lr - min (F I ω ((T : ℝ) * k / (n : ℕ))) Lr)) *
          Mq m S 1 T ω = V ω * Mq m S 1 T ω * ∑ k ∈ Finset.range n,
            φ ((T : ℝ) * (k + 1) / (n : ℕ)) *
            (min (F I ω ((T : ℝ) * (k + 1) / (n : ℕ))) Lr - min (F I ω ((T : ℝ) * k / (n : ℕ))) Lr) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hr (mul_nonneg (hV0 ω) (Mq_pos m 1 T ω).le)
    refine h1.trans (le_of_eq ?_)
    rw [← tower_sum m hS 1 T (Finset.range n) (fun k => ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal)
      (fun k hk => huT n k (Finset.mem_range.1 hk))
      (fun k ω => V ω * φ ((T : ℝ) * (k + 1) / (n : ℕ)) *
          (min (F I ω ((T : ℝ) * (k + 1) / (n : ℕ))) Lr - min (F I ω ((T : ℝ) * k / (n : ℕ))) Lr))
      (fun k ω => mul_nonneg (mul_nonneg (hV0 ω) (hφ0 _)) (htrunc0 ω n k Lr))]
    · refine lintegral_congr fun ω => ?_
      simp only [hf]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro k hk
      exact hadapt n k (Finset.mem_range.1 hk) Lr
  -- Claim B: L² bound
  have hadaptb : ∀ (n k : ℕ), k < n →
      Measurable[S.ℱ ((T : ℝ) * (k + 1) / n).toNNReal] (fun ω =>
        min (F I ω ((T : ℝ) * (k + 1) / n)) Lr - min (F I ω ((T : ℝ) * k / n)) Lr) := by
    intro n k hk
    obtain ⟨g0, g1, g2⟩ := grid_pts T hT0 n k hk
    have a1 := F_adapt hI (le_trans g0 g1) (le_refl (((T : ℝ) * (k + 1) / n).toNNReal))
    have a2 := F_adapt hI g0 (Real.toNNReal_le_toNNReal g1)
    exact (a1.min measurable_const).sub (a2.min measurable_const)
  have hB : ∀ j, ∫⁻ ω, f j ω ^ 2 ∂P ≤
      ENNReal.ofReal (Lr * Real.exp (smax m * T)) * ENNReal.ofReal Lr := by
    intro j
    set n := N * (j + 1) with hn
    set b : ℕ → Ω → ℝ := fun k ω => min (F I ω ((T : ℝ) * (k + 1) / (n : ℕ))) Lr -
      min (F I ω ((T : ℝ) * k / (n : ℕ))) Lr with hb
    have hpt : ∀ ω, f j ω ^ 2 ≤ ENNReal.ofReal (Lr * Real.exp (smax m * T)) *
        ENNReal.ofReal (∑ k ∈ Finset.range n, b k ω *
          Mq m S 2 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω) := by
      intro ω
      simp only [hf]
      rw [← ENNReal.ofReal_pow (mul_nonneg (hV0 ω) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (hφ0 _) (Mq_pos m 1 _ ω).le) (htrunc0 ω n k Lr))),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsq := sq_pt (V ω) (hV0 ω) (hV1 ω) (Finset.range n)
        (fun k => φ ((T : ℝ) * (k + 1) / (n : ℕ)) * Mq m S 1 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω)
        (fun k => b k ω)
        (fun k => Mq m S 2 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω * Real.exp (smax m * T)) Lr
        (fun k => htrunc0 ω n k Lr)
        (fun k => mul_nonneg (hφ0 _) (Mq_pos m 1 _ ω).le)
        (fun k hk => by
          have hk' := Finset.mem_range.1 hk
          have e1 := M1_sq m hR (huT n k hk') ω
          have e2 : φ ((T : ℝ) * (k + 1) / (n : ℕ)) ^ 2 ≤ 1 := by
            have := hφ1 _ ((grid_pts T hT0 n k hk').1.trans (grid_pts T hT0 n k hk').2.1)
            exact pow_le_one₀ (hφ0 _) this
          rw [mul_pow]
          calc φ ((T : ℝ) * (k + 1) / (n : ℕ)) ^ 2 * Mq m S 1 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω ^ 2
              ≤ 1 * Mq m S 1 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω ^ 2 :=
                mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact e1)
        (trunc_sum_le (fun t => F I ω t) (hFmono ω)
          (fun t => (zero_lt_one.trans_le (F_ge_one hI ω t)).le) T n Lr hLr0)
      refine hsq.trans (le_of_eq ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hbm : ∀ k ∈ Finset.range n, Measurable[S.ℱ ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal] (b k) :=
      fun k hk => hadaptb n k (Finset.mem_range.1 hk)
    have hbm' : ∀ k ∈ Finset.range n, Measurable (b k) := fun k hk => (hbm k hk).mono (S.ℱ.le _) le_rfl
    calc ∫⁻ ω, f j ω ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Lr * Real.exp (smax m * T)) *
          ENNReal.ofReal (∑ k ∈ Finset.range n, b k ω *
            Mq m S 2 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (Lr * Real.exp (smax m * T)) * ∫⁻ ω, ENNReal.ofReal
            (∑ k ∈ Finset.range n, b k ω * Mq m S 2 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω) ∂P := by
          refine lintegral_const_mul _ (Measurable.ennreal_ofReal ?_)
          exact Finset.measurable_sum _ fun k hk => (hbm' k hk).mul (Mq_meas m hR 2 _)
      _ = ENNReal.ofReal (Lr * Real.exp (smax m * T)) * ∫⁻ ω, ENNReal.ofReal
            (∑ k ∈ Finset.range n, b k ω * Mq m S 2 T ω) ∂P := by
          rw [tower_sum m hS 2 T (Finset.range n) (fun k => ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal)
            (fun k hk => huT n k (Finset.mem_range.1 hk)) b (fun k ω => htrunc0 ω n k Lr) hbm]
      _ ≤ ENNReal.ofReal (Lr * Real.exp (smax m * T)) * ∫⁻ ω, ENNReal.ofReal Lr *
            ENNReal.ofReal (Mq m S 2 T ω) ∂P := by
          gcongr with ω
          rw [← ENNReal.ofReal_mul hLr0, ← Finset.sum_mul]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Mq_pos m 2 T ω).le)
          exact trunc_sum_le (fun t => F I ω t) (hFmono ω)
            (fun t => (zero_lt_one.trans_le (F_ge_one hI ω t)).le) T n Lr hLr0
      _ = ENNReal.ofReal (Lr * Real.exp (smax m * T)) * ENNReal.ofReal Lr := by
          rw [lintegral_const_mul _ (Mq_meas m hR 2 T).ennreal_ofReal, EMq m hS 2 T, mul_one]
  -- Claim C: pathwise limsup
  have hlim : ∀ ω, limsup (fun j => f j ω) atTop ≤ ENNReal.ofReal (V ω) *
      ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (gfun m S ω t) ∂(expMeasure I ω) := by
    intro ω
    set X := ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (gfun m S ω t) ∂(expMeasure I ω) with hX
    set d := F I ω T - F I ω 0 with hd
    have hd0 : 0 ≤ d := sub_nonneg.2 (hFmono ω hT0)
    refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ => ?_
    set ε : ℝ := (ε' : ℝ) / (d + 1) with hε
    have hε0 : 0 < ε := div_pos (by exact_mod_cast hε') (by linarith)
    obtain ⟨j0, hj0⟩ := gfun_unif m hR ω T N hN ε hε0
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨j0, fun j hj => ?_⟩)
    set n := N * (j + 1) with hn
    have hn0 : 0 < n := Nat.mul_pos hN (Nat.succ_pos j)
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have h1 : f j ω ≤ ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range n,
        ENNReal.ofReal (gfun m S ω ((T : ℝ) * (k + 1) / (n : ℕ))) *
          expMeasure I ω (Ioc ((T : ℝ) * k / (n : ℕ)) ((T : ℝ) * (k + 1) / (n : ℕ))) := by
      simp only [hf, mu_Ioc hI ω]
      have hg0 : ∀ t, 0 ≤ gfun m S ω t := fun t => mul_nonneg (Real.exp_pos _).le (Mq_pos m 1 _ ω).le
      have hdF : ∀ k ∈ Finset.range n, 0 ≤ F I ω ((T : ℝ) * (k + 1) / (n : ℕ)) - F I ω ((T : ℝ) * k / (n : ℕ)) :=
        fun k hk => sub_nonneg.2 (hFmono ω (grid_pts T hT0 n k (Finset.mem_range.1 hk)).2.1)
      calc ENNReal.ofReal (V ω * ∑ k ∈ Finset.range n, φ ((T : ℝ) * (k + 1) / (n : ℕ)) *
            Mq m S 1 ((T : ℝ) * (k + 1) / (n : ℕ)).toNNReal ω *
            (min (F I ω ((T : ℝ) * (k + 1) / (n : ℕ))) Lr - min (F I ω ((T : ℝ) * k / (n : ℕ))) Lr))
          ≤ ENNReal.ofReal (V ω * ∑ k ∈ Finset.range n, gfun m S ω ((T : ℝ) * (k + 1) / (n : ℕ)) *
            (F I ω ((T : ℝ) * (k + 1) / (n : ℕ)) - F I ω ((T : ℝ) * k / (n : ℕ)))) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k hk => ?_) (hV0 ω))
            exact mul_le_mul_of_nonneg_left
              (trunc_le Lr (hFmono ω (grid_pts T hT0 n k (Finset.mem_range.1 hk)).2.1)) (hg0 _)
        _ = _ := by
            rw [ENNReal.ofReal_mul (hV0 ω), ENNReal.ofReal_sum_of_nonneg
              (fun k hk => mul_nonneg (hg0 _) (hdF k hk))]
            congr 1
            exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hg0 _)
    set s : ℕ → ℝ := fun k => (T : ℝ) * k / (n : ℕ) with hs
    have hsm : Monotone s := fun a b hab => by simp only [hs]; gcongr
    have es : ∀ k : ℕ, s (k + 1) = (T : ℝ) * (k + 1) / (n : ℕ) := fun k => by
      simp only [hs]; push_cast; ring
    have hgl := grid_le (expMeasure I ω) s hsm n (fun t => ENNReal.ofReal (gfun m S ω t))
      (fun k => ENNReal.ofReal (gfun m S ω ((T : ℝ) * (k + 1) / (n : ℕ)))) (ENNReal.ofReal ε)
      (fun k hk t ht => by
        rw [es] at ht
        exact (ENNReal.ofReal_le_ofReal (hj0 j hj k hk t ht)).trans ENNReal.ofReal_add_le)
    have es0 : s 0 = 0 := by simp [hs]
    have esn : s n = T := by simp only [hs]; field_simp
    simp only [es, es0, esn] at hgl
    rw [mu_Ioc hI ω, show F I ω (T : ℝ) - F I ω 0 = d from rfl] at hgl
    have hε'd : ENNReal.ofReal ε * ENNReal.ofReal d ≤ (ε' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [(ε'.2 : (0 : ℝ) ≤ ε')]
    have hV1' : ENNReal.ofReal (V ω) ≤ 1 := ENNReal.ofReal_le_one.2 (hV1 ω)
    calc f j ω ≤ ENNReal.ofReal (V ω) * (X + ENNReal.ofReal ε * ENNReal.ofReal d) :=
          h1.trans (by gcongr)
      _ = ENNReal.ofReal (V ω) * X + ENNReal.ofReal (V ω) * (ENNReal.ofReal ε * ENNReal.ofReal d) :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (V ω) * X + ε' := by
          gcongr
          exact (mul_le_of_le_one_left zero_le hV1').trans hε'd
  have hBne : ENNReal.ofReal (Lr * Real.exp (smax m * T)) * ENNReal.ofReal Lr ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact (rev_fatou_sq f hfm _ hBne hB _ claimA).trans (lintegral_mono hlim)

end CB4

section CB5

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma coe_grid1 (T : ℝ≥0) (k N : ℕ) : ((T * (k + 1) / N : ℝ≥0) : ℝ) = (T : ℝ) * (k + 1) / N := by
  push_cast; ring

lemma coe_grid0 (T : ℝ≥0) (k N : ℕ) : ((T * k / N : ℝ≥0) : ℝ) = (T : ℝ) * k / N := by
  push_cast; ring

lemma Y_disc (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    Real.exp (-m.ρ * t) * Y m S x t ω =
      x * (Real.exp (-((m.ρ + m.δ) * t)) * Mq m S 1 t ω) := by
  unfold Y Mq
  rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

lemma ctrl_bound_Y (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (hρδ : 0 ≤ m.ρ + m.δ) (x : ℝ) (hx : 0 ≤ x) (T : ℝ≥0) (N : ℕ) (hN : 0 < N) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P ≤
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P := by
  have hR := reg_of m P S hS
  have hT0 : (0 : ℝ) ≤ T := T.2
  set u : ℕ → ℝ≥0 := fun k => T * (k + 1) / N with hu
  set l : ℕ → ℝ≥0 := fun k => T * k / N with hl
  have hFu : ∀ ω (k : ℕ), F I ω ((T : ℝ) * (k + 1) / N) = Real.exp (I (u k) ω) := fun ω k => by
    rw [← coe_grid1, F_coe]
  have hFl : ∀ ω (k : ℕ), F I ω ((T : ℝ) * k / N) = Real.exp (I (l k) ω) := fun ω k => by
    rw [← coe_grid0, F_coe]
  have huT : ∀ k ∈ Finset.range N, u k ≤ T := fun k hk => by
    have hk' : (k : ℝ≥0) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    simp only [hu]
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    exact mul_le_mul_of_nonneg_left hk' zero_le
  have hlu : ∀ k, l k ≤ u k := fun k => by
    simp only [hu, hl]; gcongr; exact le_self_add
  have hImono := hI.2.2.1
  set c : ℕ → Ω → ℝ := fun k ω => V ω * Real.exp (-((m.ρ + m.δ) * (u k : ℝ))) *
    (Real.exp (I (u k) ω) - Real.exp (I (l k) ω)) with hc
  have hc0 : ∀ k ω, 0 ≤ c k ω := fun k ω =>
    mul_nonneg (mul_nonneg (hV0 ω) (Real.exp_pos _).le)
      (sub_nonneg.2 (Real.exp_le_exp.2 (hImono ω (hlu k))))
  have hcm : ∀ k ∈ Finset.range N, Measurable[S.ℱ (u k)] (c k) := fun k _ =>
    ((hVm.mono (S.ℱ.mono zero_le) le_rfl).mul measurable_const).mul
      (((hI.1 (u k)).exp).sub (((hI.1 (l k)).mono (S.ℱ.mono (hlu k)) le_rfl).exp))
  have hX : ∀ ω, ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) =
      ENNReal.ofReal x * ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (gfun m S ω t) ∂(expMeasure I ω) := by
    intro ω
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← ENNReal.ofReal_mul hx]
    congr 1
    have := Y_disc m (S := S) x t.toNNReal ω
    rw [Real.coe_toNNReal t ht.1.le] at this
    rw [this]; rfl
  calc ∫⁻ ω, ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
        Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P
      = ∫⁻ ω, ENNReal.ofReal x * ENNReal.ofReal (∑ k ∈ Finset.range N, c k ω * Mq m S 1 (u k) ω) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul hx]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := Y_disc m (S := S) x (u k) ω
        simp only [hu] at this
        rw [this]; simp only [hc, hu, hl]; ring
    _ = ENNReal.ofReal x * ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range N, c k ω * Mq m S 1 T ω) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          tower_sum m hS 1 T (Finset.range N) u huT c hc0 hcm]
    _ = ENNReal.ofReal x * ∫⁻ ω, ENNReal.ofReal (V ω * Mq m S 1 T ω * ∑ k ∈ Finset.range N,
          Real.exp (-((m.ρ + m.δ) * ((T : ℝ) * (k + 1) / N))) *
            (F I ω ((T : ℝ) * (k + 1) / N) - F I ω ((T : ℝ) * k / N))) ∂P := by
        congr 1
        refine lintegral_congr fun ω => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hFu, hFl]; simp only [hc]; rw [coe_grid1]; ring
    _ ≤ ENNReal.ofReal x * ∫⁻ ω, ENNReal.ofReal (V ω) *
          ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (gfun m S ω t) ∂(expMeasure I ω) ∂P := by
        exact mul_le_mul_of_nonneg_left (ctrl_bd m hS hI hρδ T N hN V hVm hV0 hV1) zero_le
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω => ?_
        rw [hX]; ring

end CB5
end MFIrrevOS

open MFIrrevOS MFIrrev.Equilibrium in
theorem solution (m : Params) (hρδ : 0 ≤ m.ρ + m.δ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 ≤ x) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I) (T : ℝ≥0) (N : ℕ) (hN : 0 < N)
    (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω) (hV1 : ∀ ω, V ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (V ω * ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P ≤
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P :=
  ctrl_bound_Y m hS hI hρδ x hx T N hN V hVm hV0 hV1
