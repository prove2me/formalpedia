-- Prove2me | solution 1 for MFIrrev.Equilibrium.barrier_err_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:39:47.026209+00:00
-- url     : https://prove2.me/submissions/b790b9dd-8b92-48ff-a5cd-c83e815809e9

import Mathlib
import Theorems.hex_69.hex_01.Thm_MFIrrev_Equilibrium_verif_discrete
import Theorems.hex_45.hex_02.Thm_MFIrrev_Equilibrium_control_bound
import Theorems.hex_65.hex_90.Thm_MFIrrev_Equilibrium_riemann_fatou_running
import Theorems.hex_1d.hex_e8.Thm_MFIrrev_Equilibrium_x_sq_riemann_upper
import Theorems.hex_64.hex_f9.Thm_MFIrrev_Equilibrium_tail_riemann_upper
import Theorems.hex_3a.hex_55.Thm_MFIrrev_Equilibrium_barrier_isControl
import Theorems.hex_5c.hex_4d.Thm_MFIrrev_Equilibrium_exp_sup_bound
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

section MO2

lemma pi_bounds (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) (j : Fin 2) :
    0 ≤ twoStatePi p j ∧ twoStatePi p j ≤ 1 := by
  have h0 := hp 0; have h1 := hp 1
  fin_cases j <;> simp [twoStatePi] <;> constructor <;>
    first | positivity | (rw [div_le_one (by linarith)]; linarith)

lemma trans_diag (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) {t : ℝ} (ht : 0 ≤ t) (j : Fin 2) :
    0 ≤ 1 - twoStateTrans p t j j ∧ 1 - twoStateTrans p t j j ≤ (p 0 + p 1) * t := by
  obtain ⟨hπ0, hπ1⟩ := pi_bounds p hp j
  have hl : 0 < p 0 + p 1 := by linarith [hp 0, hp 1]
  have he : Real.exp (-(p 0 + p 1) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have he2 : 1 - (p 0 + p 1) * t ≤ Real.exp (-(p 0 + p 1) * t) := by
    have := Real.add_one_le_exp (-(p 0 + p 1) * t); linarith
  have e : 1 - twoStateTrans p t j j = (1 - twoStatePi p j) * (1 - Real.exp (-(p 0 + p 1) * t)) := by
    unfold twoStateTrans; simp; ring
  rw [e]
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  calc (1 - twoStatePi p j) * (1 - Real.exp (-(p 0 + p 1) * t))
      ≤ 1 * (1 - Real.exp (-(p 0 + p 1) * t)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (p 0 + p 1) * t := by linarith

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma eps_joint (hR : Reg S) : Measurable (fun p : ℝ × Ω => S.ε p.1.toNNReal p.2) := by
  refine measurable_to_countable' (fun k => ?_)
  have hm := epsG_meas S hR.adapt hR.rc (fun j => if j = k then (1 : ℝ) else 0)
  have e : (fun p : ℝ × Ω => S.ε p.1.toNNReal p.2) ⁻¹' {k} =
      (fun p : ℝ × Ω => if S.ε p.1.toNNReal p.2 = k then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext p; simp
  rw [e]; exact hm (measurableSet_singleton 1)

/-- occupation time of `{ε_u ≠ ε_s}` during `[s, s+h]` -/
noncomputable def occ (S : Setting Ω) (s h : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in Icc (s : ℝ) (s + h), (if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1)

lemma occ_g_meas (hR : Reg S) (s : ℝ≥0) :
    Measurable (fun p : Ω × ℝ => if S.ε p.2.toNNReal p.1 = S.ε s p.1 then (0 : ℝ) else 1) := by
  have h1 : Measurable (fun p : Ω × ℝ => (S.ε p.2.toNNReal p.1, S.ε s p.1)) :=
    ((eps_joint hR).comp measurable_swap).prodMk
      (((hR.adapt s).mono (S.ℱ.le s) le_rfl).comp measurable_fst)
  have h2 : MeasurableSet {q : Fin 2 × Fin 2 | q.1 = q.2} := (Set.to_countable _).measurableSet
  exact Measurable.ite (h1 h2) measurable_const measurable_const

lemma occ_path_meas (hR : Reg S) (s : ℝ≥0) (ω : Ω) :
    Measurable (fun u : ℝ => if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1) :=
  (occ_g_meas hR s).comp (measurable_const.prodMk measurable_id)

lemma occ_bounds (hR : Reg S) (s h : ℝ≥0) (ω : Ω) : 0 ≤ occ S s h ω ∧ occ S s h ω ≤ h := by
  unfold occ
  constructor
  · exact setIntegral_nonneg measurableSet_Icc fun u _ => by split_ifs <;> norm_num
  · have hle : ∀ u, (if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1) ≤ 1 := fun u => by
      split_ifs <;> norm_num
    calc ∫ u in Icc (s : ℝ) (s + h), (if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1)
        ≤ ∫ u in Icc (s : ℝ) (s + h), (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc
            (fun u _ => hle u)
          refine Measure.integrableOn_of_bounded (M := 1) (by simp)
            (occ_path_meas hR s ω).aestronglyMeasurable ?_
          exact ae_of_all _ fun u => by
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num
      _ = h := by simp

lemma toNNReal_split (s : ℝ≥0) {u : ℝ} (hu : (s : ℝ) ≤ u) :
    Real.toNNReal u = s + Real.toNNReal (u - s) := by
  apply NNReal.coe_injective
  push_cast
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]; ring

lemma mo_jump (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    ∫ ω, V ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) ∂P ≤
      (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  have hεs : Measurable[S.ℱ s] (S.ε s) := hR.adapt s
  -- V_k
  set Vk : Fin 2 → Ω → ℝ := fun k ω => V ω * (if S.ε s ω = k then (1 : ℝ) else 0) with hVk
  have hVkm : ∀ k, Measurable[S.ℱ s] (Vk k) := fun k =>
    hVm.mul (Measurable.ite (hεs (measurableSet_singleton k)) measurable_const measurable_const)
  have hVk0 : ∀ k ω, 0 ≤ Vk k ω := fun k ω => mul_nonneg (hV0 ω) (by split_ifs <;> norm_num)
  have hVkb : ∀ k ω, ‖Vk k ω‖ ≤ ‖V ω‖ := fun k ω => by
    simp only [hVk, norm_mul]; split_ifs <;> simp
  have hVki : ∀ k, Integrable (Vk k) P := fun k =>
    hVi.norm.mono' ((hVkm k).mono (S.ℱ.le s) le_rfl).aestronglyMeasurable (ae_of_all _ (hVkb k))
  have hmk := fun k => mo_markov m hS s h k (Vk k) (hVkm k) (hVki k)
  have hind : ∀ k, Measurable ((S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ))) := fun k =>
    measurable_const.indicator ((hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl (measurableSet_singleton k))
  have hindb : ∀ k ω, ‖(S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := fun k ω => by
    by_cases hω : ω ∈ S.ε (s + h) ⁻¹' {k} <;> simp [hω]
  have hI1 : ∀ k, Integrable (fun ω => Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω) P :=
    fun k => by
      have := (hVki k).bdd_mul (c := 1) (hind k).aestronglyMeasurable (ae_of_all _ (hindb k))
      exact this.congr (ae_of_all _ fun ω => by ring)
  -- pointwise identities
  have hpt : ∀ ω, V ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) =
      ∑ k, (Vk k ω - Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω) := by
    intro ω
    simp only [Fin.sum_univ_two, hVk, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with h0 | h1
    · rw [h0]; split_ifs <;> simp_all
    · rw [h1]; split_ifs <;> simp_all
  have hpt2 : ∀ k ω, Vk k ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k =
      Vk k ω * twoStateTrans m.p (h : ℝ) k k := by
    intro k ω; simp only [hVk]; split_ifs with hh
    · rw [hh]
    · simp
  have hb : ∀ k ω, Vk k ω * (1 - twoStateTrans m.p (h : ℝ) k k) ≤ (m.p 0 + m.p 1) * h * Vk k ω :=
    fun k ω => by
      have := (trans_diag m.p hp (NNReal.coe_nonneg h) k).2
      nlinarith [hVk0 k ω]
  have hTi : ∀ k, Integrable (fun ω => Vk k ω * twoStateTrans m.p (h : ℝ) k k) P :=
    fun k => (hVki k).mul_const _
  calc ∫ ω, V ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) ∂P
      = ∑ k, (∫ ω, Vk k ω ∂P - ∫ ω, Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω ∂P) := by
        rw [integral_congr_ae (ae_of_all _ hpt)]
        have := integral_finsetSum (μ := P) Finset.univ
          (f := fun k ω => Vk k ω - Vk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω)
          (fun k _ => (hVki k).sub (hI1 k))
        rw [this]
        exact Finset.sum_congr rfl fun k _ => integral_sub (hVki k) (hI1 k)
    _ = ∑ k, ∫ ω, Vk k ω * (1 - twoStateTrans m.p (h : ℝ) k k) ∂P := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hmk k, integral_congr_ae (ae_of_all _ (hpt2 k))]
        have e : (fun ω => Vk k ω * (1 - twoStateTrans m.p (h : ℝ) k k)) =
            fun ω => Vk k ω - Vk k ω * twoStateTrans m.p (h : ℝ) k k := by funext ω; ring
        rw [e, integral_sub (hVki k) (hTi k)]
    _ ≤ ∑ k, ∫ ω, (m.p 0 + m.p 1) * h * Vk k ω ∂P := by
        refine Finset.sum_le_sum fun k _ => integral_mono ((hVki k).mul_const _)
          ((hVki k).const_mul _) (hb k)
    _ = (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P := by
        simp only [integral_const_mul, ← Finset.mul_sum]
        congr 1
        have := integral_finsetSum (μ := P) Finset.univ (f := fun k ω => Vk k ω) (fun k _ => hVki k)
        rw [← this]
        congr 1; funext ω
        simp only [Fin.sum_univ_two, hVk]
        rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp

lemma occ_meas (hR : Reg S) (s h : ℝ≥0) : Measurable (occ S s h) := by
  have := (occ_g_meas hR s).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (s : ℝ) (s + h)))
  exact this.measurable

lemma mo_occ (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) (s h : ℝ≥0) (V : Ω → ℝ)
    (hVm : Measurable[S.ℱ s] V) (hV0 : ∀ ω, 0 ≤ V ω) (hVi : Integrable V P) :
    Integrable (fun ω => V ω * occ S s h ω) P ∧
    ∫ ω, V ω * occ S s h ω ∂P ≤ (m.p 0 + m.p 1) * h ^ 2 * ∫ ω, V ω ∂P := by
  haveI : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  set g : Ω → ℝ → ℝ := fun ω u => if S.ε (Real.toNNReal u) ω = S.ε s ω then (0 : ℝ) else 1 with hg
  have hgm : Measurable (Function.uncurry g) := occ_g_meas hR s
  have hg01 : ∀ ω u, 0 ≤ g ω u ∧ g ω u ≤ 1 := fun ω u => by
    simp only [hg]; split_ifs <;> norm_num
  set ν := volume.restrict (Icc (s : ℝ) (s + h)) with hν
  haveI : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hint : Integrable V P ∧ Integrable (fun ω => V ω * occ S s h ω) P := by
    refine ⟨hVi, hVi.mul_bdd (c := h) (occ_meas hR s h).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_) |>.congr (ae_of_all _ fun ω => rfl)⟩
    obtain ⟨a, b⟩ := occ_bounds hR s h ω
    rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b
  refine ⟨hint.2, ?_⟩
  have hF : Integrable (Function.uncurry fun ω u => V ω * g ω u) (P.prod ν) := by
    have h1 : Integrable (fun z : Ω × ℝ => V z.1 * (1 : ℝ)) (P.prod ν) :=
      hVi.mul_prod (integrable_const (1 : ℝ))
    refine h1.mono' ((hVm'.comp measurable_fst).mul hgm).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [show (Function.uncurry fun ω u => V ω * g ω u) z = V z.1 * g z.1 z.2 from rfl]
    simp only [mul_one, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hV0 z.1), abs_of_nonneg (hg01 z.1 z.2).1]
    exact mul_le_of_le_one_right (hV0 z.1) (hg01 z.1 z.2).2
  have hswap := integral_integral_swap hF
  have e1 : ∫ ω, V ω * occ S s h ω ∂P = ∫ ω, ∫ u, V ω * g ω u ∂ν ∂P := by
    congr 1; funext ω; rw [integral_const_mul]; rfl
  rw [e1, hswap]
  have hb : ∀ u ∈ Icc (s : ℝ) (s + h), ∫ ω, V ω * g ω u ∂P ≤ (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P := by
    intro u hu
    have hs := toNNReal_split s hu.1
    have hj := mo_jump m hS hp s (Real.toNNReal (u - s)) V hVm hV0 hVi
    simp only [hg, hs]
    refine hj.trans ?_
    have hle : ((Real.toNNReal (u - s) : ℝ≥0) : ℝ) ≤ h := by
      rw [Real.coe_toNNReal _ (by linarith [hu.1])]; linarith [hu.2]
    have : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg (fun ω => hV0 ω)
    have hp0 : 0 ≤ m.p 0 + m.p 1 := by linarith [hp 0, hp 1]
    gcongr
  calc ∫ u, ∫ ω, V ω * g ω u ∂P ∂ν ≤ ∫ u, (m.p 0 + m.p 1) * h * ∫ ω, V ω ∂P ∂ν :=
        setIntegral_mono_on ?_ (integrable_const _) measurableSet_Icc hb
    _ = (m.p 0 + m.p 1) * h ^ 2 * ∫ ω, V ω ∂P := by
        rw [integral_const]; simp [hν, Measure.real]; ring
  exact MeasureTheory.Integrable.integral_prod_right hF

end MO2

section MO3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma R0_bd (y : ℝ) : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  have h := rexp_taylor y 1
  simpa using h

lemma pow_add_le2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha k]
    · rw [max_eq_left h]; linarith [pow_nonneg hb k]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by gcongr

noncomputable def cL (m : Params) : ℝ := |m.δ| + smax m

lemma cL_nonneg : 0 ≤ cL m := by unfold cL; linarith [abs_nonneg m.δ, smax_nonneg m]

lemma L_bd (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    |-(m.δ * h) - dA m S s h ω / 2 + dM S s h ω| ≤ cL m * h + |dM S s h ω| := by
  obtain ⟨a0, a1⟩ := dA_bounds m hR s h ω
  have hδ : |m.δ * h| = |m.δ| * h := by rw [abs_mul, NNReal.abs_eq]
  have e : -(m.δ * h) - dA m S s h ω / 2 + dM S s h ω =
      (-(m.δ * h)) + (-(dA m S s h ω / 2)) + dM S s h ω := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_neg, hδ, abs_of_nonneg (by linarith : 0 ≤ dA m S s h ω / 2)]
  have := smax_nonneg m
  unfold cL; nlinarith

lemma sqrt_ge_self {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : h ≤ Real.sqrt h := by
  have := Real.sqrt_le_one.2 h1
  have hs := Real.sq_sqrt h0
  have := Real.sqrt_nonneg h
  nlinarith

lemma mo_Rk (hS : IsSetting m P S) (k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 → ∀ V : Ω → ℝ, Measurable[S.ℱ s] V →
      (∀ ω, 0 ≤ V ω) → Integrable V P →
      Integrable (fun ω => V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j)) P ∧
      ∫ ω, V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) ∂P ≤
        C * Real.sqrt h ^ k * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  set c0 : ℝ := (k : ℝ) + j with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set K1 : ℝ := 2 ^ k * Real.exp (c0 * cL m) with hK1
  have hcl := cL_nonneg m
  have hsm := smax_nonneg m
  refine ⟨K1 * (cL m ^ k * (2 * Real.exp (c0 ^ 2 / 2 * smax m)) +
    (k.factorial : ℝ) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m))), by positivity, ?_⟩
  intro s h hh0 hh1 V hVm hV0 hVi
  set t := Real.sqrt h with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hht : (h : ℝ) ≤ t := sqrt_ge_self (NNReal.coe_nonneg h) hh1
  have hE := mo_expabs m hS c0 s h V hVm hV0 hVi
  have hM := mo_mom m hS k c0 hc00 s h hh0 hh1 V hVm hV0 hVi
  have hpt : ∀ ω, V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) ≤
      K1 * (cL m ^ k * t ^ k * (V ω * Real.exp (c0 * |dM S s h ω|)) +
        V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) := by
    intro ω
    set L := -(m.δ * h) - dA m S s h ω / 2 + dM S s h ω with hL
    set d := dM S s h ω with hd
    have hRL : Rr m S s h ω = Real.exp L := rfl
    have hLb := L_bd m hR s h ω
    have h1 : |Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j ≤ |L| ^ k * Real.exp (c0 * |L|) := by
      rw [hRL]
      have a := R0_bd L
      have b : Real.exp L ^ j ≤ Real.exp |L| ^ j :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_abs_self L)) j
      calc |Real.exp L - 1| ^ k * Real.exp L ^ j ≤ (|L| * Real.exp |L|) ^ k * Real.exp |L| ^ j := by
            gcongr
        _ = |L| ^ k * Real.exp (c0 * |L|) := by
            rw [mul_pow, mul_assoc, ← pow_add, ← Real.exp_nat_mul, hc0]; push_cast; ring_nf
    have h2 : |L| ^ k * Real.exp (c0 * |L|) ≤
        (cL m * h + |d|) ^ k * Real.exp (c0 * (cL m * h + |d|)) := by
      gcongr
    have h3 : (cL m * h + |d|) ^ k ≤ 2 ^ k * (cL m ^ k * t ^ k + |d| ^ k) := by
      refine (pow_add_le2 _ _ (by positivity) (abs_nonneg _) k).trans ?_
      gcongr
      rw [mul_pow]; gcongr
    have h4 : Real.exp (c0 * (cL m * h + |d|)) ≤ Real.exp (c0 * cL m) * Real.exp (c0 * |d|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have : c0 * (cL m * h) ≤ c0 * cL m := by
        apply mul_le_mul_of_nonneg_left _ hc00; nlinarith
      nlinarith
    have hv := hV0 ω
    have hall := h1.trans (h2.trans (mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)))
    calc V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j)
        ≤ V ω * (2 ^ k * (cL m ^ k * t ^ k + |d| ^ k) *
            (Real.exp (c0 * cL m) * Real.exp (c0 * |d|))) := mul_le_mul_of_nonneg_left hall hv
      _ = _ := by rw [hK1]; ring
  have hmeas : Measurable fun ω => V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) :=
    (hVm.mono (S.ℱ.le s) le_rfl).mul
      ((((Rr_meas m hR s h).sub_const 1).abs.pow_const k).mul ((Rr_meas m hR s h).pow_const j))
  have hbi : Integrable (fun ω => K1 * (cL m ^ k * t ^ k * (V ω * Real.exp (c0 * |dM S s h ω|)) +
        V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)))) P :=
    ((hE.1.const_mul _).add hM.1).const_mul _
  have hint : Integrable (fun ω => V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j)) P :=
    hbi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω)
        (mul_nonneg (by positivity) (pow_nonneg (Rr_pos m s h ω).le _)))]
      exact hpt ω)
  refine ⟨hint, ?_⟩
  have hIV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg (fun ω => hV0 ω)
  have hE2 : ∫ ω, V ω * Real.exp (c0 * |dM S s h ω|) ∂P ≤
      2 * Real.exp (c0 ^ 2 / 2 * smax m) * ∫ ω, V ω ∂P := by
    refine hE.2.trans ?_
    gcongr
    nlinarith
  calc ∫ ω, V ω * (|Rr m S s h ω - 1| ^ k * Rr m S s h ω ^ j) ∂P
      ≤ ∫ ω, K1 * (cL m ^ k * t ^ k * (V ω * Real.exp (c0 * |dM S s h ω|)) +
        V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|))) ∂P := integral_mono hint hbi hpt
    _ = K1 * (cL m ^ k * t ^ k * ∫ ω, V ω * Real.exp (c0 * |dM S s h ω|) ∂P +
        ∫ ω, V ω * (|dM S s h ω| ^ k * Real.exp (c0 * |dM S s h ω|)) ∂P) := by
        rw [integral_const_mul, integral_add (hE.1.const_mul _) hM.1, integral_const_mul]
    _ ≤ K1 * (cL m ^ k * t ^ k * (2 * Real.exp (c0 ^ 2 / 2 * smax m) * ∫ ω, V ω ∂P) +
        (k.factorial : ℝ) * (2 * Real.exp ((1 + c0) ^ 2 / 2 * smax m)) * t ^ k * ∫ ω, V ω ∂P) := by
        gcongr
        exact hM.2
    _ = _ := by ring

lemma dA_eq_int (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    dA m S s h ω = ∫ r in Ioc (s : ℝ) (s + h), m.σ (S.ε (Real.toNNReal r) ω) ^ 2 := by
  unfold dA sigSqInt
  rw [intervalIntegral.integral_interval_sub_left (sigSq_ii m hR ω _ _) (sigSq_ii m hR ω _ _),
    intervalIntegral.integral_of_le (by push_cast; linarith [NNReal.coe_nonneg h])]
  push_cast; rfl

lemma sig_diff_le (a b : Fin 2) :
    |m.σ a ^ 2 - m.σ b ^ 2| ≤ smax m * (if a = b then (0 : ℝ) else 1) := by
  split_ifs with hab
  · rw [hab]; simp
  · rw [mul_one, abs_sub_le_iff]
    have := sig_le m a; have := sig_le m b
    constructor <;> nlinarith [sq_nonneg (m.σ a), sq_nonneg (m.σ b)]

lemma dA_occ (hR : Reg S) (s h : ℝ≥0) (ω : Ω) :
    |dA m S s h ω - m.σ (S.ε s ω) ^ 2 * h| ≤ smax m * occ S s h ω := by
  rw [dA_eq_int m hR s h ω]
  have hii : IntegrableOn (fun r : ℝ => m.σ (S.ε (Real.toNNReal r) ω) ^ 2) (Ioc (s : ℝ) (s + h)) := by
    have := sigSq_ii m hR ω (s : ℝ) (s + h)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [NNReal.coe_nonneg h])).1 this
  have hc : m.σ (S.ε s ω) ^ 2 * h = ∫ r in Ioc (s : ℝ) (s + h), m.σ (S.ε s ω) ^ 2 := by
    rw [setIntegral_const]; simp [Measure.real]; ring
  have hgi : IntegrableOn (fun r : ℝ => if S.ε (Real.toNNReal r) ω = S.ε s ω then (0 : ℝ) else 1)
      (Ioc (s : ℝ) (s + h)) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp)
      (occ_path_meas hR s ω).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  rw [hc, ← integral_sub hii (integrableOn_const (by simp))]
  refine (abs_integral_le_integral_abs).trans ?_
  unfold occ
  rw [integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  refine setIntegral_mono_on (hii.sub (integrableOn_const (by simp))).abs (hgi.const_mul _)
    measurableSet_Ioc (fun r _ => sig_diff_le m _ _)

lemma exp_lip_ord {x y M : ℝ} (hxy : y ≤ x) (hx : x ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have a := R0_bd (x - y)
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at a
  have hpos : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.2 (Real.exp_le_exp.2 hxy)
  rw [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.2 hxy)]
  have h1 : Real.exp (x - y) - 1 ≤ (x - y) * Real.exp (x - y) := (le_abs_self _).trans a
  have e : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have e2 : Real.exp y * ((x - y) * Real.exp (x - y)) = (x - y) * Real.exp x := by
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  calc Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := e
    _ ≤ Real.exp y * ((x - y) * Real.exp (x - y)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (x - y) * Real.exp x := e2
    _ ≤ (x - y) * Real.exp M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) (by linarith)
    _ = _ := by ring

lemma exp_lip {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  rcases le_total y x with h | h
  · exact exp_lip_ord h hx
  · rw [abs_sub_comm, abs_sub_comm x y]; exact exp_lip_ord h hy

lemma taylor_quad (a δ h A : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ A) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |Real.exp (-(2 * (δ * h))) * Real.exp (a * h) - 2 * Real.exp (-(δ * h)) + 1 - h * a| ≤
      ((A + 2 * |δ|) ^ 2 * Real.exp (A + 2 * |δ|) + 2 * (δ ^ 2 * Real.exp |δ|)) * h ^ 2 := by
  set x1 := (a - 2 * δ) * h with hx1
  set x2 := -(δ * h) with hx2
  have e : Real.exp (-(2 * (δ * h))) * Real.exp (a * h) - 2 * Real.exp (-(δ * h)) + 1 - h * a =
      (Real.exp x1 - 1 - x1) - 2 * (Real.exp x2 - 1 - x2) := by
    rw [← Real.exp_add, hx1, hx2]; ring_nf
  rw [e]
  have b1 := R1_bd x1
  have b2 := R1_bd x2
  have hab : |a - 2 * δ| ≤ A + 2 * |δ| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha0, abs_mul, abs_two]; linarith
  have hx1a : |x1| ≤ A + 2 * |δ| := by
    rw [hx1, abs_mul, abs_of_nonneg hh0]
    have := abs_nonneg (a - 2 * δ)
    nlinarith
  have hx1s : x1 ^ 2 ≤ (A + 2 * |δ|) ^ 2 * h ^ 2 := by
    rw [hx1, mul_pow, ← sq_abs (a - 2 * δ)]
    gcongr
  have hx2a : |x2| ≤ |δ| := by
    rw [hx2, abs_neg, abs_mul, abs_of_nonneg hh0]
    have := abs_nonneg δ; nlinarith
  have hx2s : x2 ^ 2 = δ ^ 2 * h ^ 2 := by rw [hx2]; ring
  have c1 : |Real.exp x1 - 1 - x1| ≤ (A + 2 * |δ|) ^ 2 * Real.exp (A + 2 * |δ|) * h ^ 2 := by
    refine b1.trans ?_
    calc x1 ^ 2 * Real.exp |x1| ≤ ((A + 2 * |δ|) ^ 2 * h ^ 2) * Real.exp (A + 2 * |δ|) := by
          gcongr
      _ = _ := by ring
  have c2 : |Real.exp x2 - 1 - x2| ≤ δ ^ 2 * Real.exp |δ| * h ^ 2 := by
    refine b2.trans ?_
    rw [hx2s]
    calc δ ^ 2 * h ^ 2 * Real.exp |x2| ≤ δ ^ 2 * h ^ 2 * Real.exp |δ| := by gcongr
      _ = _ := by ring
  calc |(Real.exp x1 - 1 - x1) - 2 * (Real.exp x2 - 1 - x2)|
      ≤ |Real.exp x1 - 1 - x1| + 2 * |Real.exp x2 - 1 - x2| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_two]
    _ ≤ _ := by nlinarith

lemma amgm_occ (r o h t : ℝ) (hr : 0 ≤ r) (ho : 0 ≤ o) (hoh : o ≤ h) (ht : 0 < t) :
    r * o ≤ (h * t * r ^ 2 + o / t) / 2 := by
  have key : 0 ≤ t * r ^ 2 + 1 / t - 2 * r := by
    have e : t * r ^ 2 + 1 / t - 2 * r = (t * r - 1) ^ 2 / t := by field_simp; ring
    rw [e]; positivity
  have h1 : r * o ≤ (t * r ^ 2 * o + o / t) / 2 := by
    have := mul_nonneg ho key
    have e2 : o / t = o * (1 / t) := by ring
    rw [e2]; nlinarith
  have h2 : t * r ^ 2 * o ≤ h * t * r ^ 2 := by
    have : 0 ≤ t * r ^ 2 := by positivity
    nlinarith
  linarith

lemma mo_sq (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 → ∀ V : Ω → ℝ, Measurable[S.ℱ s] V →
      (∀ ω, 0 ≤ V ω) → Integrable V P →
      |∫ ω, V ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P| ≤
        C * Real.sqrt h ^ 3 * ∫ ω, V ω ∂P := by
  have hR := reg_of m P S hS
  set A := smax m with hA
  have hA0 : 0 ≤ A := smax_nonneg m
  set pb := m.p 0 + m.p 1 with hpb
  have hpb0 : 0 ≤ pb := by linarith [hp 0, hp 1]
  set C1 := (A + 2 * |m.δ|) ^ 2 * Real.exp (A + 2 * |m.δ|) + 2 * (m.δ ^ 2 * Real.exp |m.δ|) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set C2 := Real.exp (2 * |m.δ|) * (A * Real.exp A * ((Real.exp (4 * A) + pb) / 2)) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro s h hh0 hh1 V hVm hV0 hVi
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  set t := Real.sqrt h with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hh0
  have htt : t ^ 2 = h := Real.sq_sqrt hh0.le
  have hIV : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg (fun ω => hV0 ω)
  -- the F_s-measurable weight a = σ²_{ε_s}
  have ham : Measurable[S.ℱ s] (fun ω => m.σ (S.ε s ω) ^ 2) :=
    (Measurable.of_discrete (f := fun j : Fin 2 => m.σ j ^ 2)).comp (hR.adapt s)
  have ha0 : ∀ ω, 0 ≤ m.σ (S.ε s ω) ^ 2 := fun ω => sq_nonneg _
  have haA : ∀ ω, m.σ (S.ε s ω) ^ 2 ≤ A := fun ω => sig_le m _
  -- integrability facts
  have iVa : Integrable (fun ω => V ω * m.σ (S.ε s ω) ^ 2) P :=
    hVi.mul_bdd (c := A) (ham.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω)]; exact haA ω)
  set Vs : Ω → ℝ := fun ω => V ω * Real.exp (m.σ (S.ε s ω) ^ 2 * h) with hVs
  have hVsm : Measurable[S.ℱ s] Vs := hVm.mul ((ham.mul_const _).exp)
  have hVs0 : ∀ ω, 0 ≤ Vs ω := fun ω => mul_nonneg (hV0 ω) (Real.exp_pos _).le
  have iVs : Integrable Vs P :=
    hVi.mul_bdd (c := Real.exp A) ((ham.mono (S.ℱ.le s) le_rfl).mul_const _).exp.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.2
        have := haA ω; nlinarith [ha0 ω])
  have hrs := ratio_h m hS 2 s h Vs hVsm hVs0 iVs
  have hr2 := ratio_h m hS 2 s h V hVm hV0 hVi
  have hr4 := ratio_h m hS 4 s h V hVm hV0 hVi
  have hRR := mo_R m hS s h V hVm hV0 hVi
  have hocc := mo_occ m hS hp s h V hVm hV0 hVi
  have hdAm := dA_meas m hR s h
  have hdMm := dM_meas hR s h
  have hdA : ∀ ω, 0 ≤ dA m S s h ω ∧ dA m S s h ω ≤ A := fun ω => by
    obtain ⟨a, b⟩ := dA_bounds m hR s h ω
    exact ⟨a, b.trans (by nlinarith)⟩
  -- E = e^{dA} - e^{a h}
  set E : Ω → ℝ := fun ω => Real.exp (dA m S s h ω) - Real.exp (m.σ (S.ε s ω) ^ 2 * h) with hE
  have hEm : Measurable E :=
    hdAm.exp.sub ((ham.mono (S.ℱ.le s) le_rfl).mul_const _).exp
  have hEb : ∀ ω, |E ω| ≤ A * Real.exp A * occ S s h ω := by
    intro ω
    have hx : m.σ (S.ε s ω) ^ 2 * h ≤ A := by have := haA ω; nlinarith [ha0 ω]
    refine (exp_lip (hdA ω).2 hx).trans ?_
    have := dA_occ m hR s h ω
    calc Real.exp A * |dA m S s h ω - m.σ (S.ε s ω) ^ 2 * h| ≤ Real.exp A * (A * occ S s h ω) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = _ := by ring
  have hEb2 : ∀ ω, |E ω| ≤ Real.exp A := by
    intro ω
    have hx : m.σ (S.ε s ω) ^ 2 * h ≤ A := by have := haA ω; nlinarith [ha0 ω]
    have h1 : 1 ≤ Real.exp (dA m S s h ω) := Real.one_le_exp (hdA ω).1
    have h2 : 1 ≤ Real.exp (m.σ (S.ε s ω) ^ 2 * h) := Real.one_le_exp (by nlinarith [ha0 ω])
    have h3 := Real.exp_le_exp.2 (hdA ω).2
    have h4 := Real.exp_le_exp.2 hx
    rw [abs_le]; constructor <;> simp only [hE] <;> linarith
  set r2 : Ω → ℝ := fun ω => Real.exp (2 * dM S s h ω - 2 ^ 2 / 2 * dA m S s h ω) with hr2d
  have hr2m : Measurable r2 := ((hdMm.const_mul 2).sub (hdAm.const_mul _)).exp
  have iVr2E : Integrable (fun ω => V ω * r2 ω * E ω) P :=
    hr2.1.mul_bdd (c := Real.exp A) hEm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hEb2 ω)
  have iVsr2 : Integrable (fun ω => Vs ω * r2 ω) P := hrs.1
  have iVR : Integrable (fun ω => V ω * Rr m S s h ω) P := hRR.1
  -- pointwise expansion
  have hpt : ∀ ω, V ω * (Rr m S s h ω - 1) ^ 2 =
      Real.exp (-(2 * (m.δ * h))) * (Vs ω * r2 ω) + Real.exp (-(2 * (m.δ * h))) * (V ω * r2 ω * E ω)
        - 2 * (V ω * Rr m S s h ω) + V ω := by
    intro ω
    have eR2 : Rr m S s h ω ^ 2 = Real.exp (-(2 * (m.δ * h))) * r2 ω * Real.exp (dA m S s h ω) := by
      simp only [Rr, hr2d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have : V ω * (Rr m S s h ω - 1) ^ 2 = V ω * Rr m S s h ω ^ 2 - 2 * (V ω * Rr m S s h ω) + V ω := by
      ring
    rw [this, eR2]; simp only [hVs, hE]; ring
  set c2 := Real.exp (-(2 * (m.δ * h))) with hc2
  have j1 : Integrable (fun ω => c2 * (Vs ω * r2 ω)) P := iVsr2.const_mul _
  have j2 : Integrable (fun ω => c2 * (V ω * r2 ω * E ω)) P := iVr2E.const_mul _
  have j3 : Integrable (fun ω => 2 * (V ω * Rr m S s h ω)) P := iVR.const_mul _
  have j12 : Integrable (fun ω => c2 * (Vs ω * r2 ω) + c2 * (V ω * r2 ω * E ω)) P := j1.add j2
  have j123 : Integrable (fun ω => c2 * (Vs ω * r2 ω) + c2 * (V ω * r2 ω * E ω)
      - 2 * (V ω * Rr m S s h ω)) P := j12.sub j3
  have I1 : ∫ ω, V ω * (Rr m S s h ω - 1) ^ 2 ∂P =
      Real.exp (-(2 * (m.δ * h))) * ∫ ω, Vs ω ∂P +
        Real.exp (-(2 * (m.δ * h))) * ∫ ω, V ω * r2 ω * E ω ∂P
        - 2 * (Real.exp (-(m.δ * h)) * ∫ ω, V ω ∂P) + ∫ ω, V ω ∂P := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add j123 hVi, integral_sub j12 j3,
      integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, hRR.2,
      show (∫ ω, Vs ω * r2 ω ∂P) = ∫ ω, Vs ω ∂P from hrs.2]
  -- Taylor term
  set T1 := ∫ ω, V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
      - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2) ∂P with hT1
  have hT1e : T1 = Real.exp (-(2 * (m.δ * h))) * ∫ ω, Vs ω ∂P
      - 2 * (Real.exp (-(m.δ * h)) * ∫ ω, V ω ∂P) + ∫ ω, V ω ∂P
      - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P := by
    have e : (fun ω => V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
        - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2)) =
        fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω - 2 * Real.exp (-(m.δ * h)) * V ω + V ω
          - h * (V ω * m.σ (S.ε s ω) ^ 2) := by
      funext ω; simp only [hVs]; ring
    have k1 : Integrable (fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω) P := iVs.const_mul _
    have k2 : Integrable (fun ω => 2 * Real.exp (-(m.δ * h)) * V ω) P := hVi.const_mul _
    have k12 : Integrable (fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω
        - 2 * Real.exp (-(m.δ * h)) * V ω) P := k1.sub k2
    have k123 : Integrable (fun ω => Real.exp (-(2 * (m.δ * h))) * Vs ω
        - 2 * Real.exp (-(m.δ * h)) * V ω + V ω) P := k12.add hVi
    have k4 : Integrable (fun ω => (h : ℝ) * (V ω * m.σ (S.ε s ω) ^ 2)) P := iVa.const_mul _
    rw [hT1, e, integral_sub k123 k4, integral_add k12 hVi, integral_sub k1 k2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hT1b : |T1| ≤ C1 * h ^ 2 * ∫ ω, V ω ∂P := by
    have hpw : ∀ ω, |V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
        - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2)| ≤ C1 * h ^ 2 * V ω := by
      intro ω
      rw [abs_mul, abs_of_nonneg (hV0 ω)]
      have := taylor_quad (m.σ (S.ε s ω) ^ 2) m.δ h A (ha0 ω) (haA ω) hh0.le hh1
      calc V ω * _ ≤ V ω * (C1 * h ^ 2) := mul_le_mul_of_nonneg_left this (hV0 ω)
        _ = _ := by ring
    calc |T1| ≤ ∫ ω, |V ω * (Real.exp (-(2 * (m.δ * h))) * Real.exp (m.σ (S.ε s ω) ^ 2 * h)
        - 2 * Real.exp (-(m.δ * h)) + 1 - h * m.σ (S.ε s ω) ^ 2)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C1 * h ^ 2 * V ω ∂P := integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          (hVi.const_mul _) (ae_of_all _ hpw)
      _ = _ := integral_const_mul _ _
  -- error term
  have iVocc : Integrable (fun ω => V ω * occ S s h ω) P := hocc.1
  have iVr2sq : Integrable (fun ω => V ω * r2 ω ^ 2) P := by
    refine (hr4.1.const_mul (Real.exp (4 * A))).mono'
      (hVm'.mul (hr2m.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 ω) (sq_nonneg _))]
    have e : r2 ω ^ 2 = Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) *
        Real.exp (4 * dA m S s h ω) := by
      simp only [hr2d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    have h4 : Real.exp (4 * dA m S s h ω) ≤ Real.exp (4 * A) :=
      Real.exp_le_exp.2 (by linarith [(hdA ω).2])
    have hv := hV0 ω
    have hp4 := Real.exp_pos (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω)
    calc V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * dA m S s h ω))
        ≤ V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * A)) := by
          gcongr
      _ = _ := by ring
  have hr2sq : ∫ ω, V ω * r2 ω ^ 2 ∂P ≤ Real.exp (4 * A) * ∫ ω, V ω ∂P := by
    rw [← hr4.2, ← integral_const_mul]
    refine integral_mono iVr2sq (hr4.1.const_mul _) (fun ω => ?_)
    have e : r2 ω ^ 2 = Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) *
        Real.exp (4 * dA m S s h ω) := by
      simp only [hr2d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    simp only
    rw [e]
    have h4 : Real.exp (4 * dA m S s h ω) ≤ Real.exp (4 * A) :=
      Real.exp_le_exp.2 (by linarith [(hdA ω).2])
    have hv := hV0 ω
    have hp4 := Real.exp_pos (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω)
    calc V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * dA m S s h ω))
        ≤ V ω * (Real.exp (4 * dM S s h ω - 4 ^ 2 / 2 * dA m S s h ω) * Real.exp (4 * A)) := by
          gcongr
      _ = _ := by ring
  have hErr : |∫ ω, V ω * r2 ω * E ω ∂P| ≤ A * Real.exp A * ((Real.exp (4 * A) + pb) / 2) *
      t ^ 3 * ∫ ω, V ω ∂P := by
    have hpw : ∀ ω, |V ω * r2 ω * E ω| ≤ A * Real.exp A *
        ((h * t * (V ω * r2 ω ^ 2) + (V ω * occ S s h ω) / t) / 2) := by
      intro ω
      have hv := hV0 ω
      have hr := (Real.exp_pos (2 * dM S s h ω - 2 ^ 2 / 2 * dA m S s h ω)).le
      obtain ⟨o0, o1⟩ := occ_bounds hR s h ω
      have am := amgm_occ (r2 ω) (occ S s h ω) h t hr o0 o1 ht0
      rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hr]
      have hAe : 0 ≤ A * Real.exp A := by positivity
      calc V ω * r2 ω * |E ω| ≤ V ω * r2 ω * (A * Real.exp A * occ S s h ω) :=
            mul_le_mul_of_nonneg_left (hEb ω) (by positivity)
        _ = A * Real.exp A * (V ω * (r2 ω * occ S s h ω)) := by ring
        _ ≤ A * Real.exp A * (V ω * ((h * t * r2 ω ^ 2 + occ S s h ω / t) / 2)) := by gcongr
        _ = _ := by ring
    have ib : Integrable (fun ω => A * Real.exp A *
        ((h * t * (V ω * r2 ω ^ 2) + (V ω * occ S s h ω) / t) / 2)) P :=
      (((iVr2sq.const_mul _).add (iVocc.div_const _)).div_const _).const_mul _
    calc |∫ ω, V ω * r2 ω * E ω ∂P| ≤ ∫ ω, |V ω * r2 ω * E ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, A * Real.exp A * ((h * t * (V ω * r2 ω ^ 2) + (V ω * occ S s h ω) / t) / 2) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) ib (ae_of_all _ hpw)
      _ = A * Real.exp A * ((h * t * ∫ ω, V ω * r2 ω ^ 2 ∂P + (∫ ω, V ω * occ S s h ω ∂P) / t) / 2) := by
          rw [integral_const_mul, integral_div, integral_add (iVr2sq.const_mul _) (iVocc.div_const _),
            integral_const_mul, integral_div]
      _ ≤ A * Real.exp A * ((h * t * (Real.exp (4 * A) * ∫ ω, V ω ∂P) +
            (pb * h ^ 2 * ∫ ω, V ω ∂P) / t) / 2) := by
          have hAe : 0 ≤ A * Real.exp A := by positivity
          have hht : 0 ≤ (h : ℝ) * t := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hAe
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_left hr2sq hht)
            (div_le_div_of_nonneg_right hocc.2 ht0.le)
      _ = _ := by
          have e : pb * (h : ℝ) ^ 2 * (∫ ω, V ω ∂P) / t = pb * t ^ 3 * ∫ ω, V ω ∂P := by
            rw [div_eq_iff ht0.ne', ← htt]; ring
          rw [e, ← htt]; ring
  -- combine
  have hδe : Real.exp (-(2 * (m.δ * h))) ≤ Real.exp (2 * |m.δ|) := by
    apply Real.exp_le_exp.2
    have h1 : |m.δ * h| ≤ |m.δ| := by
      rw [abs_mul, NNReal.abs_eq]; exact mul_le_of_le_one_right (abs_nonneg _) hh1
    have h2 := neg_abs_le (m.δ * h)
    linarith only [h1, h2]
  have hkey : ∫ ω, V ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P =
      T1 + Real.exp (-(2 * (m.δ * h))) * ∫ ω, V ω * r2 ω * E ω ∂P := by
    rw [I1, hT1e]; ring
  rw [hkey]
  have hh2 : h ^ 2 ≤ t ^ 3 := by
    rw [← htt]
    have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hh1
    calc (t ^ 2) ^ 2 = t ^ 3 * t := by ring
      _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = t ^ 3 := mul_one _
  calc |T1 + Real.exp (-(2 * (m.δ * h))) * ∫ ω, V ω * r2 ω * E ω ∂P|
      ≤ |T1| + Real.exp (-(2 * (m.δ * h))) * |∫ ω, V ω * r2 ω * E ω ∂P| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    _ ≤ C1 * h ^ 2 * ∫ ω, V ω ∂P + Real.exp (2 * |m.δ|) *
          (A * Real.exp A * ((Real.exp (4 * A) + pb) / 2) * t ^ 3 * ∫ ω, V ω ∂P) :=
        add_le_add hT1b (mul_le_mul hδe hErr (abs_nonneg _) (Real.exp_pos _).le)
    _ ≤ C1 * t ^ 3 * ∫ ω, V ω ∂P + Real.exp (2 * |m.δ|) *
          (A * Real.exp A * ((Real.exp (4 * A) + pb) / 2) * t ^ 3 * ∫ ω, V ω ∂P) :=
        add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 hC10) hIV) _
    _ = (C1 + C2) * t ^ 3 * ∫ ω, V ω ∂P := by rw [hC2]; ring

end MO3

section ST

/-- one-sided second order Taylor bound on `(0,∞)` -/
lemma taylor2_le {f f' f'' : ℝ → ℝ} (hd : ∀ u, 0 < u → HasDerivAt f (f' u) u)
    (hd2 : ∀ u, 0 < u → HasDerivAt f' (f'' u) u) {y y' B : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (hB : ∀ u, min y y' ≤ u → u ≤ max y y' → f'' u ≤ B) :
    f y' - f y - f' y * (y' - y) ≤ B / 2 * (y' - y) ^ 2 := by
  set g : ℝ → ℝ := fun t => f t - f' y * t - B / 2 * (t - y) ^ 2 with hg
  have hgd : ∀ t, 0 < t → HasDerivAt g (f' t - f' y - B * (t - y)) t := by
    intro t ht
    have := ((hd t ht).sub ((hasDerivAt_id' t).const_mul (f' y))).sub
      ((((hasDerivAt_id' t).sub_const y).pow 2).const_mul (B / 2))
    refine this.congr_deriv ?_
    push_cast; ring
  -- f'(t) - f'(y) vs B (t - y) on the segment
  have hfd' : ∀ a b, 0 < a → a ≤ b → (∀ u, a ≤ u → u ≤ b → f'' u ≤ B) →
      f' b - f' a ≤ B * (b - a) := by
    intro a b ha hab hu
    have hc : ContinuousOn f' (Icc a b) := fun u hu' =>
      (hd2 u (lt_of_lt_of_le ha hu'.1)).continuousAt.continuousWithinAt
    have := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc
      (fun u hu' => by
        rw [interior_Icc] at hu'
        exact (hd2 u (lt_of_lt_of_le ha hu'.1.le)).differentiableAt.differentiableWithinAt)
      (fun u hu' => by
        rw [interior_Icc] at hu'
        rw [(hd2 u (lt_of_lt_of_le ha hu'.1.le)).deriv]
        exact hu u hu'.1.le hu'.2.le)
      a (Set.left_mem_Icc.2 hab) b (Set.right_mem_Icc.2 hab) hab
    linarith
  have hgc : ∀ a b, 0 < a → ContinuousOn g (Icc a b) := fun a b ha u hu =>
    (hgd u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
  rcases le_total y y' with hyy | hyy
  · -- g nonincreasing on [y, y']
    have := (convex_Icc y y').image_sub_le_mul_sub_of_deriv_le (hgc y y' hy)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hgd u (lt_of_lt_of_le hy hu.1.le)).differentiableAt.differentiableWithinAt)
      (C := 0) (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hgd u (lt_of_lt_of_le hy hu.1.le)).deriv]
        have := hfd' y u hy hu.1.le (fun v hv1 hv2 => hB v (by rw [min_eq_left hyy]; exact hv1)
          (by rw [max_eq_right hyy]; linarith [hu.2]))
        linarith)
      y (Set.left_mem_Icc.2 hyy) y' (Set.right_mem_Icc.2 hyy) hyy
    simp only [zero_mul, hg] at this
    nlinarith
  · -- g nondecreasing on [y', y]: g y' ≤ g y
    have := (convex_Icc y' y).mul_sub_le_image_sub_of_le_deriv (hgc y' y hy')
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (hgd u (lt_of_lt_of_le hy' hu.1.le)).differentiableAt.differentiableWithinAt)
      (C := 0) (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hgd u (lt_of_lt_of_le hy' hu.1.le)).deriv]
        have := hfd' u y (lt_of_lt_of_le hy' hu.1.le) hu.2.le (fun v hv1 hv2 =>
          hB v (by rw [min_eq_right hyy]; linarith [hu.1]) (by rw [max_eq_left hyy]; exact hv2))
        linarith)
      y' (Set.left_mem_Icc.2 hyy) y (Set.right_mem_Icc.2 hyy) hyy
    simp only [zero_mul, hg] at this
    nlinarith

lemma taylor2_ge {f f' f'' : ℝ → ℝ} (hd : ∀ u, 0 < u → HasDerivAt f (f' u) u)
    (hd2 : ∀ u, 0 < u → HasDerivAt f' (f'' u) u) {y y' b : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (hb : ∀ u, min y y' ≤ u → u ≤ max y y' → b ≤ f'' u) :
    b / 2 * (y' - y) ^ 2 ≤ f y' - f y - f' y * (y' - y) := by
  have := taylor2_le (f := fun t => -f t) (f' := fun t => -f' t) (f'' := fun t => -f'' t)
    (fun u hu => (hd u hu).neg) (fun u hu => (hd2 u hu).neg) hy hy' (B := -b)
    (fun u h1 h2 => by have := hb u h1 h2; linarith)
  linarith

/-- Lipschitz-type bound from a linear growth bound on the derivative -/
lemma lip_lin {f f' : ℝ → ℝ} (hd : ∀ u, 0 < u → HasDerivAt f (f' u) u) {C : ℝ}
    (hC : ∀ u, 0 < u → |f' u| ≤ C * (1 + u)) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    |f y' - f y| ≤ C * (1 + y + y') * |y' - y| := by
  have hC0 : 0 ≤ C := by
    have := hC y hy
    have h1 : 0 < 1 + y := by linarith
    by_contra hneg; push Not at hneg
    have : C * (1 + y) < 0 := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (f' y)]
  have key : ∀ a b, 0 < a → a ≤ b → |f b - f a| ≤ C * (1 + a + b) * (b - a) := by
    intro a b ha hab
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (C := C * (1 + a + b))
      (fun u hu => (hd u (lt_of_lt_of_le ha hu.1)).hasDerivWithinAt)
      (fun u hu => by
        rw [Real.norm_eq_abs]
        refine (hC u (lt_of_lt_of_le ha hu.1)).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC0; linarith [hu.2])
      (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
  rcases le_total y y' with h | h
  · have := key y y' hy h
    rwa [abs_of_nonneg (sub_nonneg.2 h)]
  · have := key y' y hy' h
    rw [abs_sub_comm, abs_sub_comm y' y, abs_of_nonneg (sub_nonneg.2 h)]
    calc |f y - f y'| ≤ C * (1 + y' + y) * (y - y') := this
      _ = C * (1 + y + y') * (y - y') := by ring

end ST

section WF

lemma C2_hasDeriv {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    (∀ u, 0 < u → HasDerivAt f (deriv f u) u) ∧
    (∀ u, 0 < u → HasDerivAt (deriv f) (deriv (deriv f) u) u) := by
  obtain ⟨-, -, hd0, hd1⟩ := C2_facts hf
  exact ⟨fun u hu => (hd0.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt,
    fun u hu => (hd1.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt⟩

lemma genMat_sum (m : Params) (w : ℝ → Fin 2 → ℝ) (y : ℝ) (j : Fin 2) :
    ∑ k, genMat m j k * w y k = m.p j * (w y (1 - j) - w y j) := by
  fin_cases j <;> simp [genMat, Fin.sum_univ_two] <;> ring

lemma w_facts (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (hw_hjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0) :
    ∃ K B C1 : ℝ, 0 < K ∧ 0 ≤ B ∧ 0 ≤ C1 ∧ ∀ j : Fin 2,
      (∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2)) ∧
      (∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B) ∧
      (∀ y : ℝ, 0 < y → |deriv (fun z => w z j) y| ≤ C1 * (1 + y)) := by
  obtain ⟨K, hK0, hK⟩ := hw_growth
  have hK' : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2) := fun j y hy => by
    have := hK j y hy; rwa [sq_abs] at this
  set A := m.δ * m.κ + 2 * (m.p 0 + m.p 1) * K + m.ρ * K + |eta m Q 0| + |eta m Q 1| + m.c with hA
  have hB : ∀ j, ∃ B, 0 ≤ B ∧ ∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B := by
    intro j
    refine d2_upper (hw_smooth j) A (m.σ j ^ 2 / 2) (by have := hσ j; positivity) (fun y hy => ?_)
    have h1 := hw_hjb j y hy
    unfold genL at h1
    rw [genMat_sum] at h1
    have hd := hw_deriv j y hy
    have hw1 := hK' j y hy.le
    have hw2 := hK' (1 - j) y hy.le
    rw [abs_le] at hw1 hw2
    have hη : |eta m Q j| ≤ |eta m Q 0| + |eta m Q 1| := by
      fin_cases j <;> simp [abs_nonneg]
    have hpj : m.p j ≤ m.p 0 + m.p 1 := by
      fin_cases j <;> simp <;> linarith [hp 0, hp 1]
    have hpj0 := hp j
    have hy1 : y ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
    have e1 : m.δ * y * deriv (fun z => w z j) y ≤ m.δ * m.κ * (1 + y ^ 2) := by
      have : m.δ * y * deriv (fun z => w z j) y ≤ m.δ * y * m.κ :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      have h2 := mul_nonneg (mul_nonneg hδ.le hκ.le) (by nlinarith : (0:ℝ) ≤ 1 + y ^ 2 - y)
      nlinarith
    have e2 : -(m.p j * (w y (1 - j) - w y j)) ≤ 2 * (m.p 0 + m.p 1) * K * (1 + y ^ 2) := by
      have : |w y (1 - j) - w y j| ≤ 2 * K * (1 + y ^ 2) := by
        rw [abs_le]; constructor <;> linarith
      have h3 : |m.p j * (w y (1 - j) - w y j)| ≤ (m.p 0 + m.p 1) * (2 * K * (1 + y ^ 2)) := by
        rw [abs_mul, abs_of_pos hpj0]
        exact mul_le_mul hpj this (abs_nonneg _) (by linarith)
      have := neg_abs_le (m.p j * (w y (1 - j) - w y j))
      nlinarith
    have e3 : m.ρ * w y j ≤ m.ρ * K * (1 + y ^ 2) := by nlinarith
    have e4 : -(eta m Q j * y) ≤ (|eta m Q 0| + |eta m Q 1|) * (1 + y ^ 2) := by
      have : -(eta m Q j * y) ≤ |eta m Q j| * y := by
        have := neg_abs_le (eta m Q j); nlinarith
      nlinarith [abs_nonneg (eta m Q j)]
    have e5 : m.c * y ^ 2 ≤ m.c * (1 + y ^ 2) := by nlinarith
    have : m.σ j ^ 2 / 2 * y ^ 2 * deriv (deriv fun z => w z j) y ≤
        m.δ * y * deriv (fun z => w z j) y - m.p j * (w y (1 - j) - w y j) + m.ρ * w y j
          - eta m Q j * y + m.c * y ^ 2 := by linarith
    calc m.σ j ^ 2 / 2 * y ^ 2 * deriv (deriv fun z => w z j) y ≤ _ := this
      _ ≤ A * (1 + y ^ 2) := by rw [hA]; nlinarith
  obtain ⟨B0, hB00, hB0⟩ := hB 0
  obtain ⟨B1, hB10, hB1⟩ := hB 1
  set B := max B0 B1 with hBdef
  have hBj : ∀ j : Fin 2, ∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B := by
    intro j y hy
    fin_cases j
    · exact (hB0 y hy).trans (le_max_left _ _)
    · exact (hB1 y hy).trans (le_max_right _ _)
  have hB0' : 0 ≤ B := hB00.trans (le_max_left _ _)
  set C1 := max m.κ (6 * K + B / 2) with hC1
  refine ⟨K, B, C1, hK0, hB0', le_max_of_le_left hκ.le, fun j => ⟨hK' j, hBj j, fun y hy => ?_⟩⟩
  have hl := d1_lower (hw_smooth j) K B hB0' (hK' j) (hBj j) y hy
  have hu := hw_deriv j y hy
  rw [abs_le]
  have hy1 : 0 < 1 + y := by linarith
  constructor
  · have : (6 * K + B / 2) * (1 + y) ≤ C1 * (1 + y) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hy1.le
    linarith
  · have : m.κ * 1 ≤ C1 * (1 + y) :=
      mul_le_mul (le_max_left _ _) (by linarith) (by norm_num) (le_max_of_le_left hκ.le)
    linarith

end WF

section HLP

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma meas_zj {mΩ' : MeasurableSpace Ω} {Z : Ω → ℝ} {e : Ω → Fin 2}
    (hZ : Measurable[mΩ'] Z) (he : Measurable[mΩ'] e) (g : ℝ → Fin 2 → ℝ)
    (hg : ∀ j, Measurable fun y => g y j) : Measurable[mΩ'] fun ω => g (Z ω) (e ω) := by
  have h : Measurable (fun p : ℝ × Fin 2 => g p.1 p.2) :=
    measurable_from_prod_countable_left (fun j => hg j)
  exact h.comp (hZ.prodMk he)

lemma meas_pos_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Measurable fun y => f (max y 0) := by
  have : Continuous fun y => f (max y 0) :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  exact this.measurable

lemma posPart_decomp (W : Ω → ℝ) (ω : Ω) : W ω = max (W ω) 0 - max (-W ω) 0 := by
  rcases le_total (W ω) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma mo_R_signed (hS : IsSetting m P S) (s h : ℝ≥0) (W : Ω → ℝ)
    (hWm : Measurable[S.ℱ s] W) (hWi : Integrable W P) :
    Integrable (fun ω => W ω * Rr m S s h ω) P ∧
    ∫ ω, W ω * Rr m S s h ω ∂P = Real.exp (-(m.δ * h)) * ∫ ω, W ω ∂P := by
  have h1 := mo_R m hS s h (fun ω => max (W ω) 0) (hWm.max measurable_const)
    (fun ω => le_max_right _ _) hWi.pos_part
  have h2 := mo_R m hS s h (fun ω => max (-W ω) 0) (hWm.neg.max measurable_const)
    (fun ω => le_max_right _ _) hWi.neg.pos_part
  have e : (fun ω => W ω * Rr m S s h ω) =
      fun ω => max (W ω) 0 * Rr m S s h ω - max (-W ω) 0 * Rr m S s h ω := by
    funext ω; rw [← sub_mul, ← posPart_decomp]
  have e2 : (fun ω => W ω) = fun ω => max (W ω) 0 - max (-W ω) 0 := by
    funext ω; exact posPart_decomp W ω
  refine ⟨by rw [e]; exact h1.1.sub h2.1, ?_⟩
  have hp1 : Integrable (fun ω => max (W ω) 0) P := hWi.pos_part
  have hp2 : Integrable (fun ω => max (-W ω) 0) P := hWi.neg.pos_part
  rw [e, integral_sub h1.1 h2.1, h1.2, h2.2, ← mul_sub, ← integral_sub hp1 hp2]
  congr 2; funext ω; exact (posPart_decomp W ω).symm

lemma ind_trick (b x θ : ℝ) (hb : b = 0 ∨ b = 1) (hx : 0 ≤ x) (hθ : 0 < θ) :
    b * x ≤ θ * b + x ^ 4 / θ ^ 3 := by
  rcases hb with hb | hb
  · subst hb; simp; positivity
  · subst hb
    rcases le_total x θ with h | h
    · have : 0 ≤ x ^ 4 / θ ^ 3 := by positivity
      linarith
    · have h3 : θ ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hθ.le h 3
      have : x = x ^ 4 / x ^ 3 := by
        rcases eq_or_lt_of_le hx with h0 | h0
        · rw [← h0]; simp
        · field_simp
      have h4 : x ^ 4 / x ^ 3 ≤ x ^ 4 / θ ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3
      nlinarith

end HLP

section TAIL

lemma exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-x)
  constructor <;> linarith

lemma tail_pt (w : ℝ → Fin 2 → ℝ) (K B : ℝ) (hB0 : 0 ≤ B)
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2))
    (hwB : ∀ j, ∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B)
    (hd : ∀ j, ∀ u, 0 < u → HasDerivAt (fun z => w z j) (deriv (fun z => w z j) u) u)
    (hd2 : ∀ j, ∀ u, 0 < u → HasDerivAt (deriv fun z => w z j) (deriv (deriv fun z => w z j) u) u)
    (ρh : ℝ) (hρh : 0 ≤ ρh) {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (i i' : Fin 2) :
    Real.exp (-ρh) * w (z * r) i' - w z i ≤
      (if i' = i then (0 : ℝ) else 1) * (2 * K * (1 + z ^ 2 * r ^ 2)) +
      Real.exp (-ρh) * (deriv (fun y => w y i) z * z * (r - 1)) +
      B / 2 * (z ^ 2 * (r - 1) ^ 2) + ρh * (K * (1 + z ^ 2)) := by
  obtain ⟨e0, e1⟩ := exp_neg_bounds hρh
  have hep := Real.exp_pos (-ρh)
  have hzr : 0 < z * r := mul_pos hz hr
  have t1 : Real.exp (-ρh) * (w (z * r) i' - w (z * r) i) ≤
      (if i' = i then (0 : ℝ) else 1) * (2 * K * (1 + z ^ 2 * r ^ 2)) := by
    split_ifs with hii
    · rw [hii]; simp
    · have a1 := hwK i' (z * r) hzr.le
      have a2 := hwK i (z * r) hzr.le
      have hK : 0 ≤ K * (1 + (z * r) ^ 2) := (abs_nonneg _).trans a1
      have : |w (z * r) i' - w (z * r) i| ≤ 2 * K * (1 + z ^ 2 * r ^ 2) := by
        refine (abs_sub _ _).trans ?_
        have e : (z * r) ^ 2 = z ^ 2 * r ^ 2 := by ring
        rw [e] at a1 a2; linarith
      have h3 : Real.exp (-ρh) * (w (z * r) i' - w (z * r) i) ≤ |w (z * r) i' - w (z * r) i| := by
        calc Real.exp (-ρh) * (w (z * r) i' - w (z * r) i)
            ≤ Real.exp (-ρh) * |w (z * r) i' - w (z * r) i| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hep.le
          _ ≤ 1 * |w (z * r) i' - w (z * r) i| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = _ := one_mul _
      linarith
  have t2 := taylor2_le (hd i) (hd2 i) hz hzr (B := B) (fun u h1 h2 =>
    hwB i u (lt_of_lt_of_le (lt_min hz hzr) h1))
  have t2' : Real.exp (-ρh) * (w (z * r) i - w z i) ≤
      Real.exp (-ρh) * (deriv (fun y => w y i) z * z * (r - 1)) + B / 2 * (z ^ 2 * (r - 1) ^ 2) := by
    have e : z * r - z = z * (r - 1) := by ring
    rw [e] at t2
    have hq : 0 ≤ B / 2 * (z ^ 2 * (r - 1) ^ 2) := by positivity
    have h4 : Real.exp (-ρh) * (B / 2 * (z ^ 2 * (r - 1) ^ 2)) ≤ B / 2 * (z ^ 2 * (r - 1) ^ 2) := by
      nlinarith
    have h5 : Real.exp (-ρh) * (w (z * r) i - w z i) ≤
        Real.exp (-ρh) * (deriv (fun y => w y i) z * (z * (r - 1)) + B / 2 * (z * (r - 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hep.le
    have e2 : Real.exp (-ρh) * (deriv (fun y => w y i) z * (z * (r - 1)) + B / 2 * (z * (r - 1)) ^ 2)
        = Real.exp (-ρh) * (deriv (fun y => w y i) z * z * (r - 1)) +
          Real.exp (-ρh) * (B / 2 * (z ^ 2 * (r - 1) ^ 2)) := by ring
    linarith
  have t3 : (Real.exp (-ρh) - 1) * w z i ≤ ρh * (K * (1 + z ^ 2)) := by
    have a := hwK i z hz.le
    have h6 : (Real.exp (-ρh) - 1) * w z i ≤ |Real.exp (-ρh) - 1| * |w z i| := by
      rw [← abs_mul]; exact le_abs_self _
    have h7 : |Real.exp (-ρh) - 1| ≤ ρh := by rw [abs_le]; constructor <;> linarith
    have h8 : |Real.exp (-ρh) - 1| * |w z i| ≤ ρh * (K * (1 + z ^ 2)) :=
      mul_le_mul h7 a (abs_nonneg _) hρh
    linarith
  have e : Real.exp (-ρh) * w (z * r) i' - w z i = Real.exp (-ρh) * (w (z * r) i' - w (z * r) i) +
      Real.exp (-ρh) * (w (z * r) i - w z i) + (Real.exp (-ρh) - 1) * w z i := by ring
  rw [e]; linarith

lemma bJ_R2 (b r : ℝ) (hb : b = 0 ∨ b = 1) (hr : 0 < r) :
    b * r ^ 2 ≤ 2 * b + 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) := by
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> rw [h] <;> norm_num
  have h1 := ind_trick b |r ^ 2 - 1| 1 hb (abs_nonneg _) one_pos
  have h2 : r ^ 2 ≤ 1 + |r ^ 2 - 1| := by linarith [le_abs_self (r ^ 2 - 1)]
  have h3 : b * r ^ 2 ≤ b + b * |r ^ 2 - 1| := by nlinarith
  have h4 : |r ^ 2 - 1| ^ 4 ≤ 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) := by
    have e : |r ^ 2 - 1| = |r - 1| * (r + 1) := by
      rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < r + 1)]
    rw [e, mul_pow, pow_zero, mul_one]
    have := pow_add_le2 r 1 hr.le zero_le_one 4
    have ha := pow_nonneg (abs_nonneg (r - 1)) 4
    norm_num at this
    nlinarith
  simp only [one_pow, div_one, one_mul] at h1
  linarith

lemma delta_pt (K e a b z r v : ℝ) (hK : 0 ≤ K) (he0 : 0 < e) (he1 : e ≤ 1)
    (ha : |a| ≤ K * (1 + (z * r) ^ 2)) (hb : |b| ≤ K * (1 + z ^ 2)) (hv : 0 ≤ v) :
    |v * (e * a - b)| ≤ K * (2 * (v * (1 + z ^ 2)) + v * z ^ 2 * (|r - 1| ^ 0 * r ^ 2)) := by
  have h1 : |e * a - b| ≤ K * (1 + (z * r) ^ 2) + K * (1 + z ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos he0]
    have : e * |a| ≤ |a| := by nlinarith [abs_nonneg a]
    linarith
  rw [abs_mul, abs_of_nonneg hv, pow_zero, one_mul]
  have h2 : v * |e * a - b| ≤ v * (K * (1 + (z * r) ^ 2) + K * (1 + z ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 hv
  have h3 : 0 ≤ K * (v * z ^ 2) := mul_nonneg hK (mul_nonneg hv (sq_nonneg z))
  have e : v * (K * (1 + (z * r) ^ 2) + K * (1 + z ^ 2)) + K * (v * z ^ 2) =
      K * (2 * (v * (1 + z ^ 2)) + v * z ^ 2 * r ^ 2) := by ring
  linarith

lemma vF_abs (v z η c eb : ℝ) (hv : 0 ≤ v) (hz : 0 ≤ z) (hc : 0 ≤ c) (he : |η| ≤ eb) :
    |v * (η * z - c * z ^ 2)| ≤ (eb + c) * (v * (1 + z ^ 2)) := by
  rw [abs_mul, abs_of_nonneg hv]
  have h1 : |η * z - c * z ^ 2| ≤ eb * (1 + z ^ 2) + c * (1 + z ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg hc, abs_of_nonneg (sq_nonneg z)]
    have hz1 : z ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
    have := abs_nonneg η
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 hv
  nlinarith

lemma vF_le (v z η c eb : ℝ) (hv : 0 ≤ v) (hz : 0 ≤ z) (hc : 0 ≤ c) (he : |η| ≤ eb) :
    v * (η * z - c * z ^ 2) ≤ eb * (v * (1 + z ^ 2)) := by
  have := vF_abs v z η c eb hv hz hc he
  have h2 : (eb + c) * (v * (1 + z ^ 2)) = eb * (v * (1 + z ^ 2)) + c * (v * (1 + z ^ 2)) := by ring
  have h3 : v * (η * z - c * z ^ 2) ≤ eb * (v * (1 + z ^ 2)) := by
    have hz1 : z ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
    have a : η * z ≤ eb * (1 + z ^ 2) := by
      have := le_abs_self η
      have := abs_nonneg η
      nlinarith
    have b : 0 ≤ c * z ^ 2 := by positivity
    have : η * z - c * z ^ 2 ≤ eb * (1 + z ^ 2) := by linarith
    nlinarith
  exact h3

lemma tail_mult (v z r b d e K B ρh L : ℝ) (hv : 0 ≤ v) (hr : 0 < r) (hb : b = 0 ∨ b = 1)
    (hK : 0 ≤ K)
    (hL : L ≤ b * (2 * K * (1 + z ^ 2 * r ^ 2)) + e * (d * z * (r - 1)) +
      B / 2 * (z ^ 2 * (r - 1) ^ 2) + ρh * (K * (1 + z ^ 2))) :
    v * L ≤ 2 * K * (v * (1 + z ^ 2) * b) +
      2 * K * (2 * (v * z ^ 2 * b) + 16 * (v * z ^ 2 * (|r - 1| ^ 4 * r ^ 0) +
        v * z ^ 2 * (|r - 1| ^ 4 * r ^ 4))) +
      e * (v * (d * z) * r - v * (d * z)) + B / 2 * (v * z ^ 2 * (|r - 1| ^ 2 * r ^ 0)) +
      ρh * K * (v * (1 + z ^ 2)) := by
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> rw [h] <;> norm_num
  have h1 := mul_le_mul_of_nonneg_left hL hv
  have h2 := bJ_R2 b r hb hr
  have hvz : 0 ≤ v * z ^ 2 := mul_nonneg hv (sq_nonneg z)
  have h3 : v * z ^ 2 * (b * r ^ 2) ≤ v * z ^ 2 * (2 * b + 16 * (|r - 1| ^ 4 * r ^ 0 +
      |r - 1| ^ 4 * r ^ 4)) := mul_le_mul_of_nonneg_left h2 hvz
  have h4 : 0 ≤ v * b := mul_nonneg hv hb0
  have e1 : |r - 1| ^ 2 * r ^ 0 = (r - 1) ^ 2 := by rw [sq_abs, pow_zero, mul_one]
  rw [e1]
  have e2 : v * (b * (2 * K * (1 + z ^ 2 * r ^ 2)) + e * (d * z * (r - 1)) +
      B / 2 * (z ^ 2 * (r - 1) ^ 2) + ρh * (K * (1 + z ^ 2))) =
      2 * K * (v * b) + 2 * K * (v * z ^ 2 * (b * r ^ 2)) + e * (v * (d * z) * r - v * (d * z)) +
      B / 2 * (v * z ^ 2 * (r - 1) ^ 2) + ρh * K * (v * (1 + z ^ 2)) := by ring
  have e3 : 2 * K * (v * (1 + z ^ 2) * b) = 2 * K * (v * b) + 2 * K * (v * z ^ 2 * b) := by ring
  have h5 : 0 ≤ 2 * K * (v * z ^ 2 * b) := by positivity
  have h6 : 2 * K * (v * z ^ 2 * (b * r ^ 2)) ≤ 2 * K * (2 * (v * z ^ 2 * b) +
      16 * (v * z ^ 2 * (|r - 1| ^ 4 * r ^ 0) + v * z ^ 2 * (|r - 1| ^ 4 * r ^ 4))) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * K)
    linarith
  linarith

lemma tail_b2 {P : Measure Ω} (V2 bJ g1 g2 : Ω → ℝ)
    (iV2b : Integrable (fun ω => V2 ω * bJ ω) P) (i1 : Integrable g1 P) (i2 : Integrable g2 P)
    (K pb C40 C44 h IV1 IV2 : ℝ) (hK : 0 ≤ K) (hpb : 0 ≤ pb) (hC40 : 0 ≤ C40) (hC44 : 0 ≤ C44)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hIV2 : 0 ≤ IV2) (hV21 : IV2 ≤ IV1)
    (q1 : ∫ ω, V2 ω * bJ ω ∂P ≤ pb * h * IV2) (q2 : ∫ ω, g1 ω ∂P ≤ C40 * h ^ 2 * IV2)
    (q3 : ∫ ω, g2 ω ∂P ≤ C44 * h ^ 2 * IV2) :
    ∫ ω, 2 * K * (2 * (V2 ω * bJ ω) + 16 * (g1 ω + g2 ω)) ∂P ≤
      2 * K * (2 * pb + 16 * (C40 + C44)) * h * IV1 := by
  have j1 : Integrable (fun ω => 2 * (V2 ω * bJ ω)) P := iV2b.const_mul 2
  have j2 : Integrable (fun ω => g1 ω + g2 ω) P := i1.add i2
  have j3 : Integrable (fun ω => 16 * (g1 ω + g2 ω)) P := j2.const_mul 16
  rw [integral_const_mul, integral_add j1 j3, integral_const_mul, integral_const_mul,
    integral_add i1 i2]
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have r1 : C40 * h ^ 2 * IV2 ≤ C40 * h * IV1 := by
    have := mul_le_mul hh2 hV21 hIV2 hh0
    nlinarith
  have r2 : C44 * h ^ 2 * IV2 ≤ C44 * h * IV1 := by
    have := mul_le_mul hh2 hV21 hIV2 hh0
    nlinarith
  have r3 : pb * h * IV2 ≤ pb * h * IV1 := mul_le_mul_of_nonneg_left hV21 (by positivity)
  have : 2 * (∫ ω, V2 ω * bJ ω ∂P) + 16 * ((∫ ω, g1 ω ∂P) + ∫ ω, g2 ω ∂P) ≤
      (2 * pb + 16 * (C40 + C44)) * h * IV1 := by nlinarith
  calc 2 * K * (2 * (∫ ω, V2 ω * bJ ω ∂P) + 16 * ((∫ ω, g1 ω ∂P) + ∫ ω, g2 ω ∂P))
      ≤ 2 * K * ((2 * pb + 16 * (C40 + C44)) * h * IV1) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma tail_b3 (e δh IW IV1 C1 : ℝ) (he0 : 0 < e) (he1 : e ≤ 1) (hδh : 0 ≤ δh)
    (hW1 : |IW| ≤ 2 * C1 * IV1) :
    e * (Real.exp (-δh) * IW - IW) ≤ δh * (2 * C1 * IV1) := by
  obtain ⟨d0, d1⟩ := exp_neg_bounds hδh
  have hx : e * (Real.exp (-δh) * IW - IW) = -(e * (1 - Real.exp (-δh))) * IW := by ring
  rw [hx]
  have hc0 : 0 ≤ e * (1 - Real.exp (-δh)) := mul_nonneg he0.le d0
  have hc1 : e * (1 - Real.exp (-δh)) ≤ δh := by nlinarith
  have h0 : 0 ≤ 2 * C1 * IV1 := (abs_nonneg _).trans hW1
  calc -(e * (1 - Real.exp (-δh))) * IW ≤ (e * (1 - Real.exp (-δh))) * |IW| := by
        have := neg_abs_le IW; nlinarith
    _ ≤ δh * (2 * C1 * IV1) := mul_le_mul hc1 hW1 (abs_nonneg _) hδh

lemma one_step_tail (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    (hp : ∀ j, 0 < m.p j) (hδ : 0 < m.δ) (hρ : 0 < m.ρ) (hc : 0 < m.c) (Q : Fin 2 → ℝ)
    (w : ℝ → Fin 2 → ℝ) (K B C1 : ℝ) (hK0 : 0 < K) (hB0 : 0 ≤ B) (hC10 : 0 ≤ C1)
    (hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2))
    (hwB : ∀ j, ∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B)
    (hwC : ∀ j, ∀ y : ℝ, 0 < y → |deriv (fun z => w z j) y| ≤ C1 * (1 + y))
    (hd : ∀ j, ∀ u, 0 < u → HasDerivAt (fun z => w z j) (deriv (fun z => w z j) u) u)
    (hd2 : ∀ j, ∀ u, 0 < u → HasDerivAt (deriv fun z => w z j) (deriv (deriv fun z => w z j) u) u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 → ∀ V Z : Ω → ℝ,
      Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) → (∀ ω, 0 < Z ω) →
      Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      Integrable (fun ω => V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω))) P ∧
      ∫ ω, V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω)) ∂P ≤
        -(h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P
        + C * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P := by
  have hR := reg_of m P S hS
  obtain ⟨C20, hC20, h20⟩ := mo_Rk m hS 2 0
  obtain ⟨C40, hC40, h40⟩ := mo_Rk m hS 4 0
  obtain ⟨C44, hC44, h44⟩ := mo_Rk m hS 4 4
  obtain ⟨C02, hC02, h02⟩ := mo_Rk m hS 0 2
  set pb := m.p 0 + m.p 1 with hpb
  have hpb0 : 0 ≤ pb := by linarith [hp 0, hp 1]
  set eb := |eta m Q 0| + |eta m Q 1| with heb
  have heb0 : 0 ≤ eb := by positivity
  have hej : ∀ j, |eta m Q j| ≤ eb := fun j => by fin_cases j <;> simp [heb, abs_nonneg]
  set C0 := 2 * K * pb + 2 * K * (2 * pb + 16 * (C40 + C44)) + 2 * m.δ * C1 + B / 2 * C20 +
    m.ρ * K with hC0
  have hC00 : 0 ≤ C0 := by positivity
  refine ⟨C0 + eb, by positivity, ?_⟩
  intro s h hh0 hh1 V Z hVm hZm hV0 hZ0 hVi hVZ
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hZm' : Measurable Z := hZm.mono (S.ℱ.le s) le_rfl
  have hεs : Measurable[S.ℱ s] (S.ε s) := hR.adapt s
  have hεs' : Measurable (S.ε s) := hεs.mono (S.ℱ.le s) le_rfl
  have hε' : Measurable (S.ε (s + h)) := (hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl
  have hRm := Rr_meas m hR s h
  set R := Rr m S s h with hRdef
  have hRp : ∀ ω, 0 < R ω := fun ω => Rr_pos m s h ω
  -- weights
  set V1 : Ω → ℝ := fun ω => V ω * (1 + Z ω ^ 2) with hV1
  set V2 : Ω → ℝ := fun ω => V ω * Z ω ^ 2 with hV2
  have hV1m : Measurable[S.ℱ s] V1 := hVm.mul (measurable_const.add (hZm.pow_const 2))
  have hV2m : Measurable[S.ℱ s] V2 := hVm.mul (hZm.pow_const 2)
  have hV10 : ∀ ω, 0 ≤ V1 ω := fun ω => mul_nonneg (hV0 ω) (by positivity)
  have hV20 : ∀ ω, 0 ≤ V2 ω := fun ω => mul_nonneg (hV0 ω) (by positivity)
  have iV1 : Integrable V1 P := by
    have : Integrable (fun ω => V ω + V ω * Z ω ^ 2) P := hVi.add hVZ
    exact this.congr (ae_of_all _ fun ω => by simp only [hV1]; ring)
  have iV2 : Integrable V2 P := hVZ
  have hV21 : ∫ ω, V2 ω ∂P ≤ ∫ ω, V1 ω ∂P :=
    integral_mono iV2 iV1 fun ω => by simp only [hV1, hV2]; nlinarith [hV0 ω]
  have hIV1 : 0 ≤ ∫ ω, V1 ω ∂P := integral_nonneg fun ω => hV10 ω
  have hIV2 : 0 ≤ ∫ ω, V2 ω ∂P := integral_nonneg fun ω => hV20 ω
  -- jump indicator
  set bJ : Ω → ℝ := fun ω => if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1 with hbJ
  have hbJm : Measurable bJ := by
    have h2 : MeasurableSet {q : Fin 2 × Fin 2 | q.1 = q.2} := (Set.to_countable _).measurableSet
    exact Measurable.ite ((hε'.prodMk hεs') h2) measurable_const measurable_const
  have hbJ01 : ∀ ω, bJ ω = 0 ∨ bJ ω = 1 := fun ω => by simp only [hbJ]; split_ifs <;> simp
  have hbJ0 : ∀ ω, 0 ≤ bJ ω := fun ω => by rcases hbJ01 ω with h | h <;> rw [h] <;> norm_num
  have hbJ1 : ∀ ω, bJ ω ≤ 1 := fun ω => by rcases hbJ01 ω with h | h <;> rw [h] <;> norm_num
  -- the derivative weight W
  set W : Ω → ℝ := fun ω => V ω * (deriv (fun y => w y (S.ε s ω)) (Z ω) * Z ω) with hW
  have hWm : Measurable[S.ℱ s] W := by
    have := meas_zj hZm hεs (fun y j => deriv (fun z => w z j) y) (fun j => measurable_deriv _)
    exact hVm.mul (this.mul hZm)
  have hWb : ∀ ω, |W ω| ≤ 2 * C1 * V1 ω := by
    intro ω
    have a := hwC (S.ε s ω) (Z ω) (hZ0 ω)
    simp only [hW, hV1]
    rw [abs_mul, abs_of_nonneg (hV0 ω), abs_mul, abs_of_pos (hZ0 ω)]
    have hz := hZ0 ω
    have : |deriv (fun y => w y (S.ε s ω)) (Z ω)| * Z ω ≤ 2 * C1 * (1 + Z ω ^ 2) := by
      calc |deriv (fun y => w y (S.ε s ω)) (Z ω)| * Z ω ≤ C1 * (1 + Z ω) * Z ω :=
            mul_le_mul_of_nonneg_right a hz.le
        _ ≤ 2 * C1 * (1 + Z ω ^ 2) := by nlinarith [sq_nonneg (Z ω - 1)]
    nlinarith [hV0 ω]
  have iW : Integrable W P := (iV1.const_mul (2 * C1)).mono' (hWm.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb ω)
  have hWR := mo_R_signed m hS s h W hWm iW
  -- moment facts
  obtain ⟨i20, b20⟩ := h20 s h hh0 hh1 V2 hV2m hV20 iV2
  obtain ⟨i40, b40⟩ := h40 s h hh0 hh1 V2 hV2m hV20 iV2
  obtain ⟨i44, b44⟩ := h44 s h hh0 hh1 V2 hV2m hV20 iV2
  obtain ⟨i02, -⟩ := h02 s h hh0 hh1 V2 hV2m hV20 iV2
  have hj1 := mo_jump m hS hp s h V1 hV1m hV10 iV1
  have hj2 := mo_jump m hS hp s h V2 hV2m hV20 iV2
  have iV1b : Integrable (fun ω => V1 ω * bJ ω) P :=
    iV1.mul_bdd (c := 1) hbJm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbJ0 ω)]; exact hbJ1 ω)
  have iV2b : Integrable (fun ω => V2 ω * bJ ω) P :=
    iV2.mul_bdd (c := 1) hbJm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbJ0 ω)]; exact hbJ1 ω)
  -- the integrand
  set Δ : Ω → ℝ := fun ω => Real.exp (-(m.ρ * h)) * w (Z ω * R ω) (S.ε (s + h) ω)
    - w (Z ω) (S.ε s ω) with hΔ
  have hwm : ∀ j, Measurable fun y => w (max y 0) j := fun j => meas_pos_comp (hwc j)
  have hΔm : Measurable fun ω => V ω * Δ ω := by
    have m1 := meas_zj (hZm'.mul hRm) hε' (fun y j => w (max y 0) j) hwm
    have m2 := meas_zj hZm' hεs' (fun y j => w (max y 0) j) hwm
    have e : (fun ω => V ω * Δ ω) = fun ω => V ω * (Real.exp (-(m.ρ * h)) *
        w (max (Z ω * R ω) 0) (S.ε (s + h) ω) - w (max (Z ω) 0) (S.ε s ω)) := by
      funext ω
      rw [max_eq_left (mul_pos (hZ0 ω) (hRp ω)).le, max_eq_left (hZ0 ω).le]
    rw [e]
    exact hVm'.mul ((m1.const_mul _).sub m2)
  have hΔb : ∀ ω, |V ω * Δ ω| ≤ K * (2 * V1 ω + V2 ω * (|R ω - 1| ^ 0 * R ω ^ 2)) := by
    intro ω
    have a1 := hwK (S.ε (s + h) ω) (Z ω * R ω) (mul_pos (hZ0 ω) (hRp ω)).le
    have a2 := hwK (S.ε s ω) (Z ω) (hZ0 ω).le
    have he1 : Real.exp (-(m.ρ * h)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_pos hρ hh0; linarith)
    exact delta_pt K _ _ _ (Z ω) (R ω) (V ω) hK0.le (Real.exp_pos _) he1 a1 a2 (hV0 ω)
  have iVΔ : Integrable (fun ω => V ω * Δ ω) P :=
    ((iV1.const_mul 2).add i02 |>.const_mul K).mono' hΔm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hΔb ω)
  refine ⟨iVΔ, ?_⟩
  set ρh := m.ρ * (h : ℝ) with hρhd
  have hρh : 0 ≤ ρh := by positivity
  set e := Real.exp (-ρh) with hed
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set A1 : Ω → ℝ := fun ω => 2 * K * (V1 ω * bJ ω) with hA1
  set A2 : Ω → ℝ := fun ω => 2 * K * (2 * (V2 ω * bJ ω) + 16 * (V2 ω * (|R ω - 1| ^ 4 * R ω ^ 0) +
      V2 ω * (|R ω - 1| ^ 4 * R ω ^ 4))) with hA2
  set A3 : Ω → ℝ := fun ω => e * (W ω * R ω - W ω) with hA3
  set A4 : Ω → ℝ := fun ω => B / 2 * (V2 ω * (|R ω - 1| ^ 2 * R ω ^ 0)) with hA4
  set A5 : Ω → ℝ := fun ω => ρh * K * V1 ω with hA5
  have iA1 : Integrable A1 P := iV1b.const_mul _
  have iA2 : Integrable A2 P := (((iV2b.const_mul 2).add ((i40.add i44).const_mul 16)).const_mul _)
  have iA3 : Integrable A3 P := (hWR.1.sub iW).const_mul _
  have iA4 : Integrable A4 P := i20.const_mul _
  have iA5 : Integrable A5 P := iV1.const_mul _
  have i12 : Integrable (fun ω => A1 ω + A2 ω) P := iA1.add iA2
  have i123 : Integrable (fun ω => A1 ω + A2 ω + A3 ω) P := i12.add iA3
  have i1234 : Integrable (fun ω => A1 ω + A2 ω + A3 ω + A4 ω) P := i123.add iA4
  have i12345 : Integrable (fun ω => A1 ω + A2 ω + A3 ω + A4 ω + A5 ω) P := i1234.add iA5
  have hpt : ∀ ω, V ω * Δ ω ≤ A1 ω + A2 ω + A3 ω + A4 ω + A5 ω := by
    intro ω
    have T := tail_pt w K B hB0 hwK hwB hd hd2 ρh hρh (hZ0 ω) (hRp ω) (S.ε s ω) (S.ε (s + h) ω)
    have := tail_mult (V ω) (Z ω) (R ω) (bJ ω) (deriv (fun y => w y (S.ε s ω)) (Z ω)) e K B ρh
      (Δ ω) (hV0 ω) (hRp ω) (hbJ01 ω) hK0.le T
    simp only [hA1, hA2, hA3, hA4, hA5, hV1, hV2, hW]
    convert this using 2
  have hI : ∫ ω, V ω * Δ ω ∂P ≤ ∫ ω, (A1 ω + A2 ω + A3 ω + A4 ω + A5 ω) ∂P :=
    integral_mono iVΔ i12345 hpt
  rw [integral_add i1234 iA5, integral_add i123 iA4, integral_add i12 iA3, integral_add iA1 iA2] at hI
  -- individual bounds
  set t := Real.sqrt h with ht
  have htt : t ^ 2 = h := Real.sq_sqrt hh0.le
  have hh2 : (h : ℝ) ^ 2 ≤ h := by nlinarith
  have b1 : ∫ ω, A1 ω ∂P ≤ 2 * K * (pb * h * ∫ ω, V1 ω ∂P) := by
    simp only [hA1]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hj1 (by positivity)
  have b2 : ∫ ω, A2 ω ∂P ≤ 2 * K * (2 * pb + 16 * (C40 + C44)) * h * ∫ ω, V1 ω ∂P := by
    have q2 : t ^ 4 = (h : ℝ) ^ 2 := by rw [← htt]; ring
    rw [q2] at b40 b44
    exact tail_b2 V2 bJ _ _ iV2b i40 i44 K pb C40 C44 h _ _ hK0.le hpb0 hC40 hC44 hh0.le hh1
      hIV2 hV21 hj2 b40 b44
  have b3 : ∫ ω, A3 ω ∂P ≤ 2 * m.δ * C1 * h * ∫ ω, V1 ω ∂P := by
    have hA3e : ∫ ω, A3 ω ∂P = e * ((∫ ω, W ω * R ω ∂P) - ∫ ω, W ω ∂P) := by
      simp only [hA3]; rw [integral_const_mul, integral_sub hWR.1 iW]
    rw [hA3e, hWR.2]
    have hW1 : |∫ ω, W ω ∂P| ≤ 2 * C1 * ∫ ω, V1 ω ∂P := by
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_const_mul]
      exact integral_mono iW.abs (iV1.const_mul _) hWb
    have := tail_b3 e (m.δ * h) _ _ C1 he0 he1 (by positivity) hW1
    calc _ ≤ m.δ * h * (2 * C1 * ∫ ω, V1 ω ∂P) := this
      _ = _ := by ring
  have b4 : ∫ ω, A4 ω ∂P ≤ B / 2 * C20 * h * ∫ ω, V1 ω ∂P := by
    simp only [hA4]; rw [integral_const_mul]
    rw [htt] at b20
    have : C20 * (h : ℝ) * ∫ ω, V2 ω ∂P ≤ C20 * h * ∫ ω, V1 ω ∂P :=
      mul_le_mul_of_nonneg_left hV21 (by positivity)
    have hB2 : 0 ≤ B / 2 := by positivity
    calc B / 2 * ∫ ω, V2 ω * (|R ω - 1| ^ 2 * R ω ^ 0) ∂P ≤ B / 2 * (C20 * h * ∫ ω, V1 ω ∂P) :=
          mul_le_mul_of_nonneg_left (b20.trans this) hB2
      _ = _ := by ring
  have b5 : ∫ ω, A5 ω ∂P = m.ρ * K * h * ∫ ω, V1 ω ∂P := by
    simp only [hA5]; rw [integral_const_mul, hρhd]; ring
  -- the running reward
  have iVF : Integrable (fun ω => V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2)) P := by
    have hFm : Measurable (fun ω => V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2)) :=
      hVm'.mul (((Measurable.of_discrete (f := fun j => eta m Q j)).comp hεs').mul hZm' |>.sub
        ((hZm'.pow_const 2).const_mul _))
    refine (iV1.const_mul (eb + m.c)).mono' hFm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact vF_abs (V ω) (Z ω) (eta m Q (S.ε s ω)) m.c eb (hV0 ω) (hZ0 ω).le hc.le (hej _)
  have hVF : ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P ≤ eb * ∫ ω, V1 ω ∂P := by
    rw [← integral_const_mul]
    exact integral_mono iVF (iV1.const_mul _) fun ω =>
      vF_le (V ω) (Z ω) (eta m Q (S.ε s ω)) m.c eb (hV0 ω) (hZ0 ω).le hc.le (hej _)
  have hfin : ∫ ω, V ω * Δ ω ∂P ≤ C0 * h * ∫ ω, V1 ω ∂P := by
    have e2 : C0 * h * ∫ ω, V1 ω ∂P = 2 * K * (pb * h * ∫ ω, V1 ω ∂P) +
        2 * K * (2 * pb + 16 * (C40 + C44)) * h * ∫ ω, V1 ω ∂P + 2 * m.δ * C1 * h * ∫ ω, V1 ω ∂P +
        B / 2 * C20 * h * ∫ ω, V1 ω ∂P + m.ρ * K * h * ∫ ω, V1 ω ∂P := by rw [hC0]; ring
    linarith
  have : (h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P ≤
      h * (eb * ∫ ω, V1 ω ∂P) := mul_le_mul_of_nonneg_left hVF hh0.le
  have e3 : (C0 + eb) * h * ∫ ω, V1 ω ∂P = C0 * h * ∫ ω, V1 ω ∂P + h * (eb * ∫ ω, V1 ω ∂P) := by ring
  linarith

end TAIL

section JMP

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma trans_diag2 (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (j : Fin 2) :
    |1 - twoStateTrans p t j j - p j * t| ≤ (p 0 + p 1) ^ 2 * Real.exp (p 0 + p 1) * t ^ 2 := by
  obtain ⟨hπ0, hπ1⟩ := pi_bounds p hp j
  have hl : 0 < p 0 + p 1 := by linarith [hp 0, hp 1]
  have hpj : (1 - twoStatePi p j) * (p 0 + p 1) = p j := by
    fin_cases j <;> simp [twoStatePi] <;> field_simp <;> ring
  set x := (p 0 + p 1) * t with hx
  have e : 1 - twoStateTrans p t j j - p j * t =
      -((1 - twoStatePi p j) * (Real.exp (-x) - 1 - (-x))) := by
    unfold twoStateTrans; simp only [if_true]
    rw [← hpj, hx]; ring_nf
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - twoStatePi p j)]
  have b := R1_bd (-x)
  have hx0 : 0 ≤ x := by positivity
  have hxl : x ≤ p 0 + p 1 := by rw [hx]; nlinarith
  rw [abs_neg, abs_of_nonneg hx0, neg_sq] at b
  have hb2 : x ^ 2 * Real.exp x ≤ (p 0 + p 1) ^ 2 * Real.exp (p 0 + p 1) * t ^ 2 := by
    have : x ^ 2 = (p 0 + p 1) ^ 2 * t ^ 2 := by rw [hx]; ring
    rw [this]
    have := Real.exp_le_exp.2 hxl
    have : 0 ≤ (p 0 + p 1) ^ 2 * t ^ 2 := by positivity
    nlinarith
  have h1 : (1 - twoStatePi p j) ≤ 1 := by linarith
  calc (1 - twoStatePi p j) * |Real.exp (-x) - 1 - -x| ≤ 1 * |Real.exp (-x) - 1 - -x| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact b.trans hb2

lemma mo_jump_eq (hS : IsSetting m P S) (s h : ℝ≥0) (U : Ω → ℝ)
    (hUm : Measurable[S.ℱ s] U) (hUi : Integrable U P) :
    ∫ ω, U ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) ∂P =
      ∫ ω, U ω * (1 - twoStateTrans m.p (h : ℝ) (S.ε s ω) (S.ε s ω)) ∂P := by
  have hR := reg_of m P S hS
  have hεs : Measurable[S.ℱ s] (S.ε s) := hR.adapt s
  set Uk : Fin 2 → Ω → ℝ := fun k ω => U ω * (if S.ε s ω = k then (1 : ℝ) else 0) with hUk
  have hUkm : ∀ k, Measurable[S.ℱ s] (Uk k) := fun k =>
    hUm.mul (Measurable.ite (hεs (measurableSet_singleton k)) measurable_const measurable_const)
  have hUkb : ∀ k ω, ‖Uk k ω‖ ≤ ‖U ω‖ := fun k ω => by
    simp only [hUk, norm_mul]; split_ifs <;> simp
  have hUki : ∀ k, Integrable (Uk k) P := fun k =>
    hUi.norm.mono' ((hUkm k).mono (S.ℱ.le s) le_rfl).aestronglyMeasurable (ae_of_all _ (hUkb k))
  have hmk := fun k => mo_markov m hS s h k (Uk k) (hUkm k) (hUki k)
  have hind : ∀ k, Measurable ((S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ))) := fun k =>
    measurable_const.indicator ((hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl (measurableSet_singleton k))
  have hindb : ∀ k ω, ‖(S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := fun k ω => by
    by_cases hω : ω ∈ S.ε (s + h) ⁻¹' {k} <;> simp [hω]
  have hI1 : ∀ k, Integrable (fun ω => Uk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω) P :=
    fun k => by
      have := (hUki k).bdd_mul (c := 1) (hind k).aestronglyMeasurable (ae_of_all _ (hindb k))
      exact this.congr (ae_of_all _ fun ω => by ring)
  have hpt : ∀ ω, U ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) =
      ∑ k, (Uk k ω - Uk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω) := by
    intro ω
    simp only [Fin.sum_univ_two, hUk, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with h0 | h1
    · rw [h0]; split_ifs <;> simp_all
    · rw [h1]; split_ifs <;> simp_all
  have hpt2 : ∀ k ω, Uk k ω * twoStateTrans m.p (h : ℝ) (S.ε s ω) k =
      Uk k ω * twoStateTrans m.p (h : ℝ) k k := by
    intro k ω; simp only [hUk]; split_ifs with hh
    · rw [hh]
    · simp
  have hTi : ∀ k, Integrable (fun ω => Uk k ω * twoStateTrans m.p (h : ℝ) k k) P :=
    fun k => (hUki k).mul_const _
  have hT2 : ∀ k, Integrable (fun ω => Uk k ω * (1 - twoStateTrans m.p (h : ℝ) k k)) P :=
    fun k => (hUki k).mul_const _
  calc ∫ ω, U ω * (if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1) ∂P
      = ∑ k, (∫ ω, Uk k ω ∂P - ∫ ω, Uk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω ∂P) := by
        rw [integral_congr_ae (ae_of_all _ hpt)]
        have := integral_finsetSum (μ := P) Finset.univ
          (f := fun k ω => Uk k ω - Uk k ω * (S.ε (s + h) ⁻¹' {k}).indicator (fun _ => (1 : ℝ)) ω)
          (fun k _ => (hUki k).sub (hI1 k))
        rw [this]
        exact Finset.sum_congr rfl fun k _ => integral_sub (hUki k) (hI1 k)
    _ = ∑ k, ∫ ω, Uk k ω * (1 - twoStateTrans m.p (h : ℝ) k k) ∂P := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hmk k, integral_congr_ae (ae_of_all _ (hpt2 k))]
        have e : (fun ω => Uk k ω * (1 - twoStateTrans m.p (h : ℝ) k k)) =
            fun ω => Uk k ω - Uk k ω * twoStateTrans m.p (h : ℝ) k k := by funext ω; ring
        rw [e, integral_sub (hUki k) (hTi k)]
    _ = ∫ ω, U ω * (1 - twoStateTrans m.p (h : ℝ) (S.ε s ω) (S.ε s ω)) ∂P := by
        have := integral_finsetSum (μ := P) Finset.univ
          (f := fun k ω => Uk k ω * (1 - twoStateTrans m.p (h : ℝ) k k)) (fun k _ => hT2 k)
        rw [← this]
        congr 1; funext ω
        simp only [Fin.sum_univ_two, hUk]
        rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp

lemma fin2_ne (i i' : Fin 2) (h : i' ≠ i) : i' = 1 - i := by
  fin_cases i <;> fin_cases i' <;> simp_all

lemma x4_bd (r : ℝ) (hr : 0 < r) :
    ((1 + r) * |r - 1|) ^ 4 ≤ 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) := by
  have := pow_add_le2 1 r zero_le_one hr.le 4
  have ha := pow_nonneg (abs_nonneg (r - 1)) 4
  rw [mul_pow, pow_zero, mul_one]
  norm_num at this
  nlinarith

lemma jump_pt (w : ℝ → Fin 2 → ℝ) (C1 : ℝ) (hC1 : 0 ≤ C1)
    (hwC : ∀ j, ∀ y : ℝ, 0 < y → |deriv (fun z => w z j) y| ≤ C1 * (1 + y))
    (hd : ∀ j, ∀ u, 0 < u → HasDerivAt (fun z => w z j) (deriv (fun z => w z j) u) u)
    {θ v z r : ℝ} (hθ : 0 < θ) (hv : 0 ≤ v) (hz : 0 < z) (hr : 0 < r) (i i' : Fin 2) :
    v * (w (z * r) i' - w (z * r) i) ≤
      v * ((if i' = i then (0 : ℝ) else 1) * (w z (1 - i) - w z i)) +
      4 * C1 * (v * (1 + z ^ 2)) * (θ * (if i' = i then (0 : ℝ) else 1) +
        16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) / θ ^ 3) := by
  have hq : 0 ≤ 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) / θ ^ 3 := by positivity
  have hv1 : 0 ≤ v * (1 + z ^ 2) := by positivity
  split_ifs with hii
  · rw [hii]; simp only [sub_self, mul_zero, zero_mul, mul_zero, zero_add]
    positivity
  · have hi' := fin2_ne i i' hii
    rw [hi']
    have hzr : 0 < z * r := mul_pos hz hr
    have l1 := lip_lin (hd (1 - i)) (hwC (1 - i)) hz hzr
    have l0 := lip_lin (hd i) (hwC i) hz hzr
    have hD : |(w (z * r) (1 - i) - w (z * r) i) - (w z (1 - i) - w z i)| ≤
        2 * C1 * (1 + z + z * r) * |z * r - z| := by
      have e : (w (z * r) (1 - i) - w (z * r) i) - (w z (1 - i) - w z i) =
          (w (z * r) (1 - i) - w z (1 - i)) - (w (z * r) i - w z i) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    have e2 : |z * r - z| = z * |r - 1| := by
      rw [show z * r - z = z * (r - 1) by ring, abs_mul, abs_of_pos hz]
    rw [e2] at hD
    set x := (1 + r) * |r - 1| with hx
    have hx0 : 0 ≤ x := by positivity
    have hzz : (1 + z + z * r) * z ≤ 2 * (1 + z ^ 2) * (1 + r) := by
      nlinarith [sq_nonneg (z - 1), mul_pos hz hr, sq_nonneg z]
    have hD2 : |(w (z * r) (1 - i) - w (z * r) i) - (w z (1 - i) - w z i)| ≤
        4 * C1 * (1 + z ^ 2) * x := by
      refine hD.trans ?_
      have ha := abs_nonneg (r - 1)
      calc 2 * C1 * (1 + z + z * r) * (z * |r - 1|) = 2 * C1 * ((1 + z + z * r) * z) * |r - 1| := by ring
        _ ≤ 2 * C1 * (2 * (1 + z ^ 2) * (1 + r)) * |r - 1| := by gcongr
        _ = _ := by rw [hx]; ring
    have ht := ind_trick 1 x θ (Or.inr rfl) hx0 hθ
    have h4 := x4_bd r hr
    rw [← hx] at h4
    have ht2 : x ≤ θ * 1 + 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) / θ ^ 3 := by
      have : x ^ 4 / θ ^ 3 ≤ 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) / θ ^ 3 :=
        div_le_div_of_nonneg_right h4 (by positivity)
      linarith
    have key : (w (z * r) (1 - i) - w (z * r) i) ≤ 1 * (w z (1 - i) - w z i) +
        4 * C1 * (1 + z ^ 2) * x := by
      have := le_abs_self ((w (z * r) (1 - i) - w (z * r) i) - (w z (1 - i) - w z i))
      linarith
    have hC : 0 ≤ 4 * C1 * (1 + z ^ 2) := by positivity
    have key2 : 4 * C1 * (1 + z ^ 2) * x ≤ 4 * C1 * (1 + z ^ 2) *
        (θ * 1 + 16 * (|r - 1| ^ 4 * r ^ 0 + |r - 1| ^ 4 * r ^ 4) / θ ^ 3) :=
      mul_le_mul_of_nonneg_left ht2 hC
    have := mul_le_mul_of_nonneg_left (key.trans (add_le_add_right key2 _)) hv
    calc v * (w (z * r) (1 - i) - w (z * r) i) ≤ _ := this
      _ = _ := by ring

lemma trans_diag_le1 (p : Fin 2 → ℝ) (hp : ∀ j, 0 < p j) (t : ℝ) (j : Fin 2) :
    1 - twoStateTrans p t j j ≤ 1 := by
  obtain ⟨hπ0, hπ1⟩ := pi_bounds p hp j
  unfold twoStateTrans; simp only [if_true]
  have := Real.exp_pos (-(p 0 + p 1) * t)
  nlinarith

lemma jump_main_pt (U a pj h c v1 K : ℝ) (hU : |U| ≤ 2 * K * v1) (ha : |a - pj * h| ≤ c * h ^ 2)
    (hc : 0 ≤ c) :
    U * a ≤ h * (pj * U) + c * (2 * K) * h ^ 2 * v1 := by
  have h1 : U * a - h * (pj * U) = U * (a - pj * h) := by ring
  have h2 : U * (a - pj * h) ≤ |U| * |a - pj * h| := by rw [← abs_mul]; exact le_abs_self _
  have h3 : |U| * |a - pj * h| ≤ (2 * K * v1) * (c * h ^ 2) :=
    mul_le_mul hU ha (abs_nonneg _) ((abs_nonneg _).trans hU)
  have e : (2 * K * v1) * (c * h ^ 2) = c * (2 * K) * h ^ 2 * v1 := by ring
  linarith

lemma jump_err (θ C1 pb h I1 I2 I3 c40 c44 IV1 : ℝ) (hθ : 0 < θ) (hC1 : 0 ≤ C1)
    (q1 : I1 ≤ pb * h * IV1) (q2 : I2 ≤ c40 * h ^ 2 * IV1) (q3 : I3 ≤ c44 * h ^ 2 * IV1) :
    4 * C1 * (θ * I1 + 16 / θ ^ 3 * (I2 + I3)) ≤
      4 * C1 * θ * pb * h * IV1 + 64 * C1 * (c40 + c44) / θ ^ 3 * h ^ 2 * IV1 := by
  have h3 : 0 < θ ^ 3 := by positivity
  have a1 : θ * I1 ≤ θ * (pb * h * IV1) := mul_le_mul_of_nonneg_left q1 hθ.le
  have a2 : 16 / θ ^ 3 * (I2 + I3) ≤ 16 / θ ^ 3 * ((c40 + c44) * h ^ 2 * IV1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity : (0:ℝ) ≤ 4 * C1)
  calc _ ≤ 4 * C1 * (θ * (pb * h * IV1) + 16 / θ ^ 3 * ((c40 + c44) * h ^ 2 * IV1)) := this
    _ = _ := by ring

lemma one_step_jump (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j)
    (w : ℝ → Fin 2 → ℝ) (K C1 : ℝ) (hK0 : 0 < K) (hC10 : 0 ≤ C1)
    (hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2))
    (hwC : ∀ j, ∀ y : ℝ, 0 < y → |deriv (fun z => w z j) y| ≤ C1 * (1 + y))
    (hd : ∀ j, ∀ u, 0 < u → HasDerivAt (fun z => w z j) (deriv (fun z => w z j) u) u) :
    ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ h0 →
      ∀ V Z : Ω → ℝ, Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) →
      (∀ ω, 0 < Z ω) → Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      Integrable (fun ω => V ω * (w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω * Rr m S s h ω) (S.ε s ω))) P ∧
      ∫ ω, V ω * (w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) - w (Z ω * Rr m S s h ω) (S.ε s ω)) ∂P ≤
        h * ∫ ω, V ω * (m.p (S.ε s ω) * (w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω))) ∂P
        + e * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P := by
  intro e he
  have hR := reg_of m P S hS
  obtain ⟨C40, hC40, h40⟩ := mo_Rk m hS 4 0
  obtain ⟨C44, hC44, h44⟩ := mo_Rk m hS 4 4
  obtain ⟨C02, hC02, h02⟩ := mo_Rk m hS 0 2
  set pb := m.p 0 + m.p 1 with hpb
  have hpb0 : 0 < pb := by linarith [hp 0, hp 1]
  set θ := e / (8 * C1 * pb + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθe : 4 * C1 * θ * pb ≤ e / 2 := by
    rw [hθ]
    have h1 : 0 < 8 * C1 * pb + 1 := by positivity
    rw [show 4 * C1 * (e / (8 * C1 * pb + 1)) * pb = e * (4 * C1 * pb) / (8 * C1 * pb + 1) by ring,
      div_le_iff₀ h1]
    nlinarith [mul_nonneg hC10 hpb0.le]
  set c2 := pb ^ 2 * Real.exp pb * (2 * K) + 64 * C1 * (C40 + C44) / θ ^ 3 with hc2
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨min 1 (e / (2 * (c2 + 1))), by positivity, ?_⟩
  intro s h hh0 hhh V Z hVm hZm hV0 hZ0 hVi hVZ
  have hh1 : (h : ℝ) ≤ 1 := hhh.trans (min_le_left _ _)
  have hhc : c2 * h ≤ e / 2 := by
    have := hhh.trans (min_le_right _ _)
    have h1 : 0 < 2 * (c2 + 1) := by positivity
    rw [le_div_iff₀ h1] at this
    nlinarith
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hZm' : Measurable Z := hZm.mono (S.ℱ.le s) le_rfl
  have hεs : Measurable[S.ℱ s] (S.ε s) := hR.adapt s
  have hεs' : Measurable (S.ε s) := hεs.mono (S.ℱ.le s) le_rfl
  have hε' : Measurable (S.ε (s + h)) := (hR.adapt (s + h)).mono (S.ℱ.le _) le_rfl
  have hRm := Rr_meas m hR s h
  set R := Rr m S s h with hRdef
  have hRp : ∀ ω, 0 < R ω := fun ω => Rr_pos m s h ω
  set V1 : Ω → ℝ := fun ω => V ω * (1 + Z ω ^ 2) with hV1
  set V2 : Ω → ℝ := fun ω => V ω * Z ω ^ 2 with hV2
  have hV1m : Measurable[S.ℱ s] V1 := hVm.mul (measurable_const.add (hZm.pow_const 2))
  have hV2m : Measurable[S.ℱ s] V2 := hVm.mul (hZm.pow_const 2)
  have hV10 : ∀ ω, 0 ≤ V1 ω := fun ω => mul_nonneg (hV0 ω) (by positivity)
  have hV20 : ∀ ω, 0 ≤ V2 ω := fun ω => mul_nonneg (hV0 ω) (by positivity)
  have iV1 : Integrable V1 P := by
    have : Integrable (fun ω => V ω + V ω * Z ω ^ 2) P := hVi.add hVZ
    exact this.congr (ae_of_all _ fun ω => by simp only [hV1]; ring)
  have iV2 : Integrable V2 P := hVZ
  have hIV1 : 0 ≤ ∫ ω, V1 ω ∂P := integral_nonneg fun ω => hV10 ω
  set bJ : Ω → ℝ := fun ω => if S.ε (s + h) ω = S.ε s ω then (0 : ℝ) else 1 with hbJ
  have hbJm : Measurable bJ := by
    have h2 : MeasurableSet {q : Fin 2 × Fin 2 | q.1 = q.2} := (Set.to_countable _).measurableSet
    exact Measurable.ite ((hε'.prodMk hεs') h2) measurable_const measurable_const
  have hbJ0 : ∀ ω, 0 ≤ bJ ω := fun ω => by simp only [hbJ]; split_ifs <;> norm_num
  have hbJ1 : ∀ ω, bJ ω ≤ 1 := fun ω => by simp only [hbJ]; split_ifs <;> norm_num
  have hwm : ∀ j, Measurable fun y => w (max y 0) j := fun j => meas_pos_comp (hwc j)
  -- U = V D
  set U : Ω → ℝ := fun ω => V ω * (w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω)) with hU
  have hUm : Measurable[S.ℱ s] U := by
    have := meas_zj hZm hεs (fun y j => w (max y 0) (1 - j) - w (max y 0) j)
      (fun j => (hwm (1 - j)).sub (hwm j))
    have e : U = fun ω => V ω * (w (max (Z ω) 0) (1 - S.ε s ω) - w (max (Z ω) 0) (S.ε s ω)) := by
      funext ω; simp only [hU, max_eq_left (hZ0 ω).le]
    rw [e]; exact hVm.mul this
  have hUb : ∀ ω, |U ω| ≤ 2 * K * V1 ω := by
    intro ω
    have a1 := hwK (1 - S.ε s ω) (Z ω) (hZ0 ω).le
    have a2 := hwK (S.ε s ω) (Z ω) (hZ0 ω).le
    simp only [hU, hV1]
    rw [abs_mul, abs_of_nonneg (hV0 ω)]
    have : |w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω)| ≤ 2 * K * (1 + Z ω ^ 2) :=
      (abs_sub _ _).trans (by linarith)
    have := mul_le_mul_of_nonneg_left this (hV0 ω)
    linarith
  have iU : Integrable U P := (iV1.const_mul (2 * K)).mono'
    (hUm.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hUb ω)
  have hJeq := mo_jump_eq m hS s h U hUm iU
  -- integrability of V J
  set J : Ω → ℝ := fun ω => V ω * (w (Z ω * R ω) (S.ε (s + h) ω) - w (Z ω * R ω) (S.ε s ω)) with hJ
  obtain ⟨i02, -⟩ := h02 s h hh0 hh1 V2 hV2m hV20 iV2
  have hJm : Measurable J := by
    have m1 := meas_zj (hZm'.mul hRm) hε' (fun y j => w (max y 0) j) hwm
    have m2 := meas_zj (hZm'.mul hRm) hεs' (fun y j => w (max y 0) j) hwm
    have e : J = fun ω => V ω * (w (max (Z ω * R ω) 0) (S.ε (s + h) ω) -
        w (max (Z ω * R ω) 0) (S.ε s ω)) := by
      funext ω; simp only [hJ, max_eq_left (mul_pos (hZ0 ω) (hRp ω)).le]
    rw [e]; exact hVm'.mul (m1.sub m2)
  have hJb : ∀ ω, |J ω| ≤ 2 * K * (V1 ω + V2 ω * (|R ω - 1| ^ 0 * R ω ^ 2)) := by
    intro ω
    have a1 := hwK (S.ε (s + h) ω) (Z ω * R ω) (mul_pos (hZ0 ω) (hRp ω)).le
    have a2 := hwK (S.ε s ω) (Z ω * R ω) (mul_pos (hZ0 ω) (hRp ω)).le
    simp only [hJ, hV1, hV2, pow_zero, one_mul]
    rw [abs_mul, abs_of_nonneg (hV0 ω)]
    have : |w (Z ω * R ω) (S.ε (s + h) ω) - w (Z ω * R ω) (S.ε s ω)| ≤
        2 * K * (1 + Z ω ^ 2 * R ω ^ 2) := by
      refine (abs_sub _ _).trans ?_
      rw [show (Z ω * R ω) ^ 2 = Z ω ^ 2 * R ω ^ 2 by ring] at a1 a2; linarith
    have h5 := mul_le_mul_of_nonneg_left this (hV0 ω)
    have h6 : 0 ≤ V ω * Z ω ^ 2 := hV20 ω
    have hK := hK0.le
    nlinarith
  have iJ : Integrable J P := ((iV1.add i02).const_mul (2 * K)).mono' hJm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hJb ω)
  refine ⟨iJ, ?_⟩
  -- pointwise
  obtain ⟨i40, b40⟩ := h40 s h hh0 hh1 V1 hV1m hV10 iV1
  obtain ⟨i44, b44⟩ := h44 s h hh0 hh1 V1 hV1m hV10 iV1
  have iV1b : Integrable (fun ω => V1 ω * bJ ω) P :=
    iV1.mul_bdd (c := 1) hbJm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbJ0 ω)]; exact hbJ1 ω)
  have iUb : Integrable (fun ω => U ω * bJ ω) P :=
    iU.mul_bdd (c := 1) hbJm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbJ0 ω)]; exact hbJ1 ω)
  set E2 : Ω → ℝ := fun ω => 4 * C1 * (θ * (V1 ω * bJ ω) + 16 / θ ^ 3 *
    (V1 ω * (|R ω - 1| ^ 4 * R ω ^ 0) + V1 ω * (|R ω - 1| ^ 4 * R ω ^ 4))) with hE2
  have iE2 : Integrable E2 P :=
    (((iV1b.const_mul θ).add ((i40.add i44).const_mul (16 / θ ^ 3))).const_mul (4 * C1))
  have hpt : ∀ ω, J ω ≤ U ω * bJ ω + E2 ω := by
    intro ω
    have := jump_pt w C1 hC10 hwC hd hθ0 (hV0 ω) (hZ0 ω) (hRp ω) (S.ε s ω) (S.ε (s + h) ω)
    simp only [hJ, hU, hE2, hV1, hbJ]
    refine this.trans (le_of_eq ?_)
    ring
  have hI : ∫ ω, J ω ∂P ≤ ∫ ω, U ω * bJ ω ∂P + ∫ ω, E2 ω ∂P := by
    rw [← integral_add iUb iE2]; exact integral_mono iJ (iUb.add iE2) hpt
  -- main jump term
  have hmain : ∫ ω, U ω * bJ ω ∂P ≤
      h * ∫ ω, V ω * (m.p (S.ε s ω) * (w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω))) ∂P +
        pb ^ 2 * Real.exp pb * (2 * K) * h ^ 2 * ∫ ω, V1 ω ∂P := by
    rw [hJeq]
    have iU1 : Integrable (fun ω => U ω * (1 - twoStateTrans m.p (h : ℝ) (S.ε s ω) (S.ε s ω))) P := by
      refine iU.mul_bdd (c := 1) ?_ (ae_of_all _ fun ω => ?_)
      · exact ((Measurable.of_discrete (f := fun j : Fin 2 => 1 - twoStateTrans m.p (h : ℝ) j j)).comp
          hεs').aestronglyMeasurable
      · have := trans_diag m.p hp (NNReal.coe_nonneg h) (S.ε s ω)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]
        exact trans_diag_le1 m.p hp _ _
    have hpU : (fun ω => V ω * (m.p (S.ε s ω) * (w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω)))) =
        fun ω => m.p (S.ε s ω) * U ω := by funext ω; simp only [hU]; ring
    have iPU : Integrable (fun ω => m.p (S.ε s ω) * U ω) P := by
      refine (iU.bdd_mul (c := pb) ?_ (ae_of_all _ fun ω => ?_))
      · exact ((Measurable.of_discrete (f := fun j : Fin 2 => m.p j)).comp hεs').aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (hp _)]
        have h0 := hp 0; have h1 := hp 1
        rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with e | e <;> rw [e] <;> linarith
    rw [hpU, ← integral_const_mul, ← integral_const_mul, ← integral_add (iPU.const_mul _)
      (iV1.const_mul _)]
    refine integral_mono iU1 ((iPU.const_mul _).add (iV1.const_mul _)) (fun ω => ?_)
    have := trans_diag2 m.p hp (NNReal.coe_nonneg h) hh1 (S.ε s ω)
    exact jump_main_pt (U ω) _ (m.p (S.ε s ω)) h _ (V1 ω) K (hUb ω) this (by positivity)
  have hE2b : ∫ ω, E2 ω ∂P ≤ 4 * C1 * θ * pb * h * ∫ ω, V1 ω ∂P +
      64 * C1 * (C40 + C44) / θ ^ 3 * h ^ 2 * ∫ ω, V1 ω ∂P := by
    have j1 : Integrable (fun ω => θ * (V1 ω * bJ ω)) P := iV1b.const_mul θ
    have j2 : Integrable (fun ω => V1 ω * (|R ω - 1| ^ 4 * R ω ^ 0) +
        V1 ω * (|R ω - 1| ^ 4 * R ω ^ 4)) P := i40.add i44
    have j3 : Integrable (fun ω => 16 / θ ^ 3 * (V1 ω * (|R ω - 1| ^ 4 * R ω ^ 0) +
        V1 ω * (|R ω - 1| ^ 4 * R ω ^ 4))) P := j2.const_mul _
    simp only [hE2]
    rw [integral_const_mul, integral_add j1 j3, integral_const_mul, integral_const_mul,
      integral_add i40 i44]
    have q1 : ∫ ω, V1 ω * bJ ω ∂P ≤ pb * h * ∫ ω, V1 ω ∂P := mo_jump m hS hp s h V1 hV1m hV10 iV1
    have q2 : Real.sqrt h ^ 4 = (h : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hh0.le]
    rw [q2] at b40 b44
    exact jump_err θ C1 pb h _ _ _ C40 C44 _ hθ0 hC10 q1 b40 b44
  have fin : ∫ ω, J ω ∂P ≤
      h * ∫ ω, V ω * (m.p (S.ε s ω) * (w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω))) ∂P +
        (4 * C1 * θ * pb) * h * ∫ ω, V1 ω ∂P + (c2 * h) * h * ∫ ω, V1 ω ∂P := by
    have e : (c2 * h) * h * ∫ ω, V1 ω ∂P = pb ^ 2 * Real.exp pb * (2 * K) * h ^ 2 * ∫ ω, V1 ω ∂P +
        64 * C1 * (C40 + C44) / θ ^ 3 * h ^ 2 * ∫ ω, V1 ω ∂P := by rw [hc2]; ring
    linarith
  have hh0' := hh0.le
  have k1 : (4 * C1 * θ * pb) * h * ∫ ω, V1 ω ∂P ≤ e / 2 * h * ∫ ω, V1 ω ∂P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθe hh0') hIV1
  have k2 : (c2 * h) * h * ∫ ω, V1 ω ∂P ≤ e / 2 * h * ∫ ω, V1 ω ∂P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhc hh0') hIV1
  have e3 : e * h * ∫ ω, V1 ω ∂P = e / 2 * h * ∫ ω, V1 ω ∂P + e / 2 * h * ∫ ω, V1 ω ∂P := by ring
  linarith

end JMP

section DIF

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma w2_modulus {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) (b : ℝ) (ω : ℝ) (hω : 0 < ω) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ x y : ℝ, 0 < x → x ≤ b → 0 < y → y ≤ b → |x - y| ≤ δ' →
      |deriv (deriv f) x - deriv (deriv f) y| ≤ ω := by
  have hu : UniformContinuousOn (iteratedDerivWithin 2 f (Ici 0)) (Icc 0 b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((d2_cont hf).mono Icc_subset_Ici_self)
  obtain ⟨δ', hδ', h⟩ := Metric.uniformContinuousOn_iff_le.1 hu ω hω
  refine ⟨δ', hδ', fun x y hx hxb hy hyb hxy => ?_⟩
  have := h x ⟨hx.le, hxb⟩ y ⟨hy.le, hyb⟩ (by rw [Real.dist_eq]; exact hxy)
  rwa [Real.dist_eq, d2_eq hf hx, d2_eq hf hy] at this

lemma rem_pt {f f' f'' : ℝ → ℝ} (hd : ∀ u, 0 < u → HasDerivAt f (f' u) u)
    (hd2 : ∀ u, 0 < u → HasDerivAt f' (f'' u) u) {B Bn n θ ω z r : ℝ}
    (hB : ∀ u, 0 < u → f'' u ≤ B) (hn : 0 < n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hω : 0 ≤ ω)
    (hz : 0 < z) (hzn : z ≤ n) (hr : 0 < r) (hBn : |f'' z| ≤ Bn)
    (hmod : ∀ u, 0 < u → u ≤ 2 * n → |u - z| ≤ n * θ → |f'' u - f'' z| ≤ ω) :
    f (z * r) - f z - f' z * (z * (r - 1)) - f'' z / 2 * (z ^ 2 * (r - 1) ^ 2) ≤
      ω / 2 * (z ^ 2 * (r - 1) ^ 2) + (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2 := by
  have hzr : 0 < z * r := mul_pos hz hr
  have e1 : z * r - z = z * (r - 1) := by ring
  have hq0 : 0 ≤ ω / 2 * (z ^ 2 * (r - 1) ^ 2) := by positivity
  have hBB : 0 ≤ B + Bn := by
    have := hB z hz; have := abs_le.1 hBn; linarith
  have hq1 : 0 ≤ (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2 := by positivity
  rcases le_or_gt |r - 1| θ with hsm | hbig
  · have t := taylor2_le hd hd2 hz hzr (B := f'' z + ω) (fun u h1 h2 => by
      have hu0 : 0 < u := lt_of_lt_of_le (lt_min hz hzr) h1
      have hr1 : r ≤ 1 + θ := by have := (abs_le.1 hsm).2; linarith
      have hr2 : 1 - θ ≤ r := by have := (abs_le.1 hsm).1; linarith
      have hmax : max z (z * r) ≤ z * (1 + θ) := max_le (by nlinarith) (by nlinarith)
      have hmin : z * (1 - θ) ≤ min z (z * r) := le_min (by nlinarith) (by nlinarith)
      have hu2 : u ≤ 2 * n := by nlinarith
      have hdist : |u - z| ≤ n * θ := by
        rw [abs_le]; constructor <;> nlinarith
      have := hmod u hu0 hu2 hdist
      have := (abs_le.1 this).2
      linarith)
    rw [e1] at t
    have e2 : (f'' z + ω) / 2 * (z * (r - 1)) ^ 2 =
        f'' z / 2 * (z ^ 2 * (r - 1) ^ 2) + ω / 2 * (z ^ 2 * (r - 1) ^ 2) := by ring
    linarith
  · have t := taylor2_le hd hd2 hz hzr (B := B) (fun u h1 h2 =>
      hB u (lt_of_lt_of_le (lt_min hz hzr) h1))
    rw [e1] at t
    have hsq : (r - 1) ^ 2 ≤ (r - 1) ^ 4 / θ ^ 2 := by
      have h1 : θ ^ 2 ≤ (r - 1) ^ 2 := by
        rw [← sq_abs (r - 1)]; exact pow_le_pow_left₀ hθ.le hbig.le 2
      rw [le_div_iff₀ (by positivity)]
      have : (r - 1) ^ 4 = (r - 1) ^ 2 * (r - 1) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hBz : B / 2 * (z * (r - 1)) ^ 2 - f'' z / 2 * (z ^ 2 * (r - 1) ^ 2) ≤
        (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 2) := by
      have := (abs_le.1 hBn).1
      have hzz : 0 ≤ z ^ 2 * (r - 1) ^ 2 := by positivity
      have e3 : B / 2 * (z * (r - 1)) ^ 2 - f'' z / 2 * (z ^ 2 * (r - 1) ^ 2) =
          (B - f'' z) / 2 * (z ^ 2 * (r - 1) ^ 2) := by ring
      rw [e3]
      exact mul_le_mul_of_nonneg_right (by linarith) hzz
    have h4 : (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 2) ≤ (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2 := by
      rw [mul_div_assoc, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg z)
    linarith

lemma mo_sq_signed (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 → ∀ W : Ω → ℝ, Measurable[S.ℱ s] W →
      Integrable W P →
      Integrable (fun ω => W ω * (Rr m S s h ω - 1) ^ 2) P ∧
      |∫ ω, W ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, W ω * m.σ (S.ε s ω) ^ 2 ∂P| ≤
        C * Real.sqrt h ^ 3 * ∫ ω, |W ω| ∂P := by
  obtain ⟨C, hC, hsq⟩ := mo_sq m hS hp
  obtain ⟨C2, hC2, h2⟩ := mo_Rk m hS 2 0
  refine ⟨C, hC, fun s h hh0 hh1 W hWm hWi => ?_⟩
  have hR := reg_of m P S hS
  set Wp : Ω → ℝ := fun ω => max (W ω) 0 with hWp
  set Wn : Ω → ℝ := fun ω => max (-W ω) 0 with hWn
  have hWpm : Measurable[S.ℱ s] Wp := hWm.max measurable_const
  have hWnm : Measurable[S.ℱ s] Wn := hWm.neg.max measurable_const
  have iWp : Integrable Wp P := hWi.pos_part
  have iWn : Integrable Wn P := hWi.neg.pos_part
  have hWp0 : ∀ ω, 0 ≤ Wp ω := fun ω => le_max_right _ _
  have hWn0 : ∀ ω, 0 ≤ Wn ω := fun ω => le_max_right _ _
  obtain ⟨ip, -⟩ := h2 s h hh0 hh1 Wp hWpm hWp0 iWp
  obtain ⟨in_, -⟩ := h2 s h hh0 hh1 Wn hWnm hWn0 iWn
  have e2 : ∀ x : ℝ, |x - 1| ^ 2 * x ^ 0 = (x - 1) ^ 2 := fun x => by rw [sq_abs, pow_zero, mul_one]
  simp only [e2] at ip in_
  have hdec : ∀ ω, W ω = Wp ω - Wn ω := fun ω => posPart_decomp W ω
  have ham : Measurable (fun ω => m.σ (S.ε s ω) ^ 2) :=
    (Measurable.of_discrete (f := fun j : Fin 2 => m.σ j ^ 2)).comp
      ((hR.adapt s).mono (S.ℱ.le s) le_rfl)
  have hab : ∀ ω, ‖m.σ (S.ε s ω) ^ 2‖ ≤ smax m := fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sig_le m _
  have iap : Integrable (fun ω => Wp ω * m.σ (S.ε s ω) ^ 2) P :=
    iWp.mul_bdd ham.aestronglyMeasurable (ae_of_all _ hab)
  have ian : Integrable (fun ω => Wn ω * m.σ (S.ε s ω) ^ 2) P :=
    iWn.mul_bdd ham.aestronglyMeasurable (ae_of_all _ hab)
  have e3 : (fun ω => W ω * (Rr m S s h ω - 1) ^ 2) =
      fun ω => Wp ω * (Rr m S s h ω - 1) ^ 2 - Wn ω * (Rr m S s h ω - 1) ^ 2 := by
    funext ω; rw [hdec ω]; ring
  have e4 : (fun ω => W ω * m.σ (S.ε s ω) ^ 2) =
      fun ω => Wp ω * m.σ (S.ε s ω) ^ 2 - Wn ω * m.σ (S.ε s ω) ^ 2 := by
    funext ω; rw [hdec ω]; ring
  have e5 : (fun ω => |W ω|) = fun ω => Wp ω + Wn ω := by
    funext ω; simp only [hWp, hWn]
    rcases le_total (W ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  refine ⟨by rw [e3]; exact ip.sub in_, ?_⟩
  rw [e3, e4, e5, integral_sub ip in_, integral_sub iap ian, integral_add iWp iWn]
  have a := hsq s h hh0 hh1 Wp hWpm hWp0 iWp
  have b := hsq s h hh0 hh1 Wn hWnm hWn0 iWn
  have e6 : (∫ ω, Wp ω * (Rr m S s h ω - 1) ^ 2 ∂P - ∫ ω, Wn ω * (Rr m S s h ω - 1) ^ 2 ∂P) -
      h * (∫ ω, Wp ω * m.σ (S.ε s ω) ^ 2 ∂P - ∫ ω, Wn ω * m.σ (S.ε s ω) ^ 2 ∂P) =
      (∫ ω, Wp ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, Wp ω * m.σ (S.ε s ω) ^ 2 ∂P) -
      (∫ ω, Wn ω * (Rr m S s h ω - 1) ^ 2 ∂P - h * ∫ ω, Wn ω * m.σ (S.ε s ω) ^ 2 ∂P) := by ring
  rw [e6]
  refine (abs_sub _ _).trans ?_
  have e7 : C * Real.sqrt h ^ 3 * ((∫ ω, Wp ω ∂P) + ∫ ω, Wn ω ∂P) =
      C * Real.sqrt h ^ 3 * ∫ ω, Wp ω ∂P + C * Real.sqrt h ^ 3 * ∫ ω, Wn ω ∂P := by ring
  rw [e7]; exact add_le_add a b

lemma expm1_bd (x I c : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ c) {c' : ℝ} (hI : |I| ≤ c') :
    (Real.exp (-x) - 1) * I ≤ -x * I + x ^ 2 * Real.exp c * c' := by
  have b := R1_bd (-x)
  rw [abs_neg, abs_of_nonneg hx, neg_sq] at b
  have h1 : (Real.exp (-x) - 1) * I - (-x * I) = (Real.exp (-x) - 1 - -x) * I := by ring
  have h2 : (Real.exp (-x) - 1 - -x) * I ≤ |Real.exp (-x) - 1 - -x| * |I| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |Real.exp (-x) - 1 - -x| * |I| ≤ (x ^ 2 * Real.exp c) * c' :=
    mul_le_mul (b.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx1) (sq_nonneg x)))
      hI (abs_nonneg _) (by positivity)
  linarith

lemma diff_pt (v d1 d2 z r f0 f1 ω B Bn θ : ℝ) (hv : 0 ≤ v)
    (hrem : f1 - f0 - d1 * (z * (r - 1)) - d2 / 2 * (z ^ 2 * (r - 1) ^ 2) ≤
      ω / 2 * (z ^ 2 * (r - 1) ^ 2) + (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2) :
    v * (f1 - f0) ≤ (v * (d1 * z) * r - v * (d1 * z)) + v * (d2 / 2 * z ^ 2) * (r - 1) ^ 2 +
      ω / 2 * (v * z ^ 2 * (|r - 1| ^ 2 * r ^ 0)) +
      (B + Bn) / (2 * θ ^ 2) * (v * z ^ 2 * (|r - 1| ^ 4 * r ^ 0)) := by
  have := mul_le_mul_of_nonneg_left hrem hv
  have e1 : |r - 1| ^ 2 * r ^ 0 = (r - 1) ^ 2 := by rw [sq_abs, pow_zero, mul_one]
  have e2 : |r - 1| ^ 4 * r ^ 0 = (r - 1) ^ 4 := by
    rw [pow_zero, mul_one, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [e1, e2]
  have e3 : (B + Bn) / (2 * θ ^ 2) * (v * z ^ 2 * (r - 1) ^ 4) =
      v * ((B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2) := by
    rcases eq_or_ne θ 0 with h | h
    · subst h; simp
    · field_simp
  rw [e3]
  have e4 : v * (f1 - f0) = v * (f1 - f0 - d1 * (z * (r - 1)) - d2 / 2 * (z ^ 2 * (r - 1) ^ 2)) +
      ((v * (d1 * z) * r - v * (d1 * z)) + v * (d2 / 2 * z ^ 2) * (r - 1) ^ 2) := by ring
  have e5 : v * (ω / 2 * (z ^ 2 * (r - 1) ^ 2) + (B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2) =
      ω / 2 * (v * z ^ 2 * (r - 1) ^ 2) + v * ((B + Bn) / 2 * (z ^ 2 * (r - 1) ^ 4) / θ ^ 2) := by ring
  linarith

lemma diff_err (h t a c1 c2 IV1 e2 : ℝ) (hh0 : 0 ≤ h) (ht0 : 0 ≤ t) (hht : h ≤ t) (hta : t ≤ a)
    (ha : (c1 + c2) * a ≤ e2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hIV1 : 0 ≤ IV1) (htt : t ^ 2 = h) :
    c1 * h ^ 2 * IV1 + c2 * t ^ 3 * IV1 ≤ e2 * h * IV1 := by
  have h1 : c1 * h ^ 2 ≤ c1 * t * h := by
    have : h ^ 2 ≤ t * h := by nlinarith
    nlinarith
  have h2 : c2 * t ^ 3 = c2 * t * h := by rw [← htt]; ring
  have h3 : (c1 + c2) * t ≤ e2 := le_trans (mul_le_mul_of_nonneg_left hta (by positivity)) ha
  have h4 : (c1 * t * h + c2 * t * h) * IV1 ≤ e2 * h * IV1 := by
    apply mul_le_mul_of_nonneg_right _ hIV1
    have : c1 * t * h + c2 * t * h = ((c1 + c2) * t) * h := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 hh0
  rw [h2]; nlinarith

lemma W1_pt (v d z C1 : ℝ) (hv : 0 ≤ v) (hz : 0 < z) (hd : |d| ≤ C1 * (1 + z)) :
    |v * (d * z)| ≤ 2 * C1 * (v * (1 + z ^ 2)) := by
  rw [abs_mul, abs_of_nonneg hv, abs_mul, abs_of_pos hz]
  have hC : 0 ≤ C1 := by
    have := (abs_nonneg d).trans hd
    by_contra hc; push Not at hc; nlinarith
  have : |d| * z ≤ 2 * C1 * (1 + z ^ 2) := by
    calc |d| * z ≤ C1 * (1 + z) * z := mul_le_mul_of_nonneg_right hd hz.le
      _ ≤ 2 * C1 * (1 + z ^ 2) := by nlinarith [sq_nonneg (z - 1)]
  have := mul_le_mul_of_nonneg_left this hv
  linarith

lemma W2_pt (v d2 z Bn : ℝ) (hv : 0 ≤ v) (hd : |d2| ≤ Bn) :
    |v * (d2 / 2 * z ^ 2)| ≤ Bn / 2 * (v * (1 + z ^ 2)) := by
  rw [abs_mul, abs_of_nonneg hv, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg z)]
  have hz2 := sq_nonneg z
  have : |d2| / 2 * z ^ 2 ≤ Bn / 2 * (1 + z ^ 2) := by
    have h1 : |d2| / 2 ≤ Bn / 2 := by linarith
    have h0 : 0 ≤ |d2| / 2 := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left this hv
  linarith

lemma one_step_diff (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) (hδ : 0 < m.δ)
    (w : ℝ → Fin 2 → ℝ) (K B C1 : ℝ) (hK0 : 0 < K) (hB0 : 0 ≤ B) (hC10 : 0 ≤ C1)
    (hws : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2))
    (hwB : ∀ j, ∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B)
    (hwC : ∀ j, ∀ y : ℝ, 0 < y → |deriv (fun z => w z j) y| ≤ C1 * (1 + y))
    (hd : ∀ j, ∀ u, 0 < u → HasDerivAt (fun z => w z j) (deriv (fun z => w z j) u) u)
    (hd2 : ∀ j, ∀ u, 0 < u → HasDerivAt (deriv fun z => w z j) (deriv (deriv fun z => w z j) u) u)
    (n : ℝ) (hn : 0 < n) :
    ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ h0 →
      ∀ V Z : Ω → ℝ, Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) →
      (∀ ω, 0 < Z ω) → (∀ ω, Z ω ≤ n) → Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      Integrable (fun ω => V ω * (w (Z ω * Rr m S s h ω) (S.ε s ω) - w (Z ω) (S.ε s ω))) P ∧
      ∫ ω, V ω * (w (Z ω * Rr m S s h ω) (S.ε s ω) - w (Z ω) (S.ε s ω)) ∂P ≤
        h * ∫ ω, V ω * (-(m.δ * Z ω * deriv (fun y => w y (S.ε s ω)) (Z ω)) +
          m.σ (S.ε s ω) ^ 2 / 2 * Z ω ^ 2 * deriv (deriv fun y => w y (S.ε s ω)) (Z ω)) ∂P
        + e * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P := by
  intro e he
  have hR := reg_of m P S hS
  obtain ⟨Csq, hCsq, hsq⟩ := mo_sq_signed m hS hp
  obtain ⟨C20, hC20, h20⟩ := mo_Rk m hS 2 0
  obtain ⟨C40, hC40, h40⟩ := mo_Rk m hS 4 0
  -- bound on w'' on (0, n]
  obtain ⟨B0', hB0'⟩ := d2_bdd (hws 0) n
  obtain ⟨B1', hB1'⟩ := d2_bdd (hws 1) n
  set Bn := max (max B0' B1') 0 with hBn
  have hBn0 : 0 ≤ Bn := le_max_right _ _
  have hBnj : ∀ j : Fin 2, ∀ y, 0 < y → y ≤ n → |deriv (deriv fun z => w z j) y| ≤ Bn := by
    intro j y hy hyn
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with e | e <;> rw [e]
    · exact (hB0' y ⟨hy, hyn⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hB1' y ⟨hy, hyn⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- modulus of continuity
  set ω0 := e / (2 * (C20 + 1)) with hω0
  have hω00 : 0 < ω0 := by positivity
  have hω0C : ω0 / 2 * C20 ≤ e / 4 := by
    have h1 : C20 / (C20 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have e1 : ω0 / 2 * C20 = e / 4 * (C20 / (C20 + 1)) := by
      rw [hω0]; field_simp; ring
    rw [e1]; nlinarith
  obtain ⟨d0, hd0, hm0⟩ := w2_modulus (hws 0) (2 * n) ω0 hω00
  obtain ⟨d1, hd1, hm1⟩ := w2_modulus (hws 1) (2 * n) ω0 hω00
  set dd := min d0 d1 with hdd
  have hdd0 : 0 < dd := lt_min hd0 hd1
  have hmj : ∀ j : Fin 2, ∀ x y : ℝ, 0 < x → x ≤ 2 * n → 0 < y → y ≤ 2 * n → |x - y| ≤ dd →
      |deriv (deriv fun z => w z j) x - deriv (deriv fun z => w z j) y| ≤ ω0 := by
    intro j x y hx hxb hy hyb hxy
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with e | e <;> rw [e]
    · exact hm0 x y hx hxb hy hyb (hxy.trans (min_le_left _ _))
    · exact hm1 x y hx hxb hy hyb (hxy.trans (min_le_right _ _))
  set θ := min 1 (dd / n) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos hdd0 hn)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hnθ : n * θ ≤ dd := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (dd / n)) hn.le
    rwa [mul_div_cancel₀ _ hn.ne'] at this
  set c1 := m.δ ^ 2 * Real.exp m.δ * (2 * C1) + (B + Bn) / (2 * θ ^ 2) * C40 with hc1
  set c2 := Csq * (Bn / 2) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  set a := e / 2 / (c1 + c2 + 1) with ha
  have ha0 : 0 < a := by positivity
  have hac : (c1 + c2) * a ≤ e / 2 := by
    rw [ha, show (c1 + c2) * (e / 2 / (c1 + c2 + 1)) = (e / 2) * ((c1 + c2) / (c1 + c2 + 1)) by ring]
    have : (c1 + c2) / (c1 + c2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  refine ⟨min 1 (a ^ 2), by positivity, ?_⟩
  intro s h hh0 hhh V Z hVm hZm hV0 hZ0 hZn hVi hVZ
  have hh1 : (h : ℝ) ≤ 1 := hhh.trans (min_le_left _ _)
  set t := Real.sqrt h with ht
  have htt : t ^ 2 = h := Real.sq_sqrt hh0.le
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hta : t ≤ a := by
    rw [ht]; exact Real.sqrt_le_iff.2 ⟨ha0.le, hhh.trans (min_le_right _ _)⟩
  have hht : (h : ℝ) ≤ t := sqrt_ge_self hh0.le hh1
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hZm' : Measurable Z := hZm.mono (S.ℱ.le s) le_rfl
  have hεs : Measurable[S.ℱ s] (S.ε s) := hR.adapt s
  have hεs' : Measurable (S.ε s) := hεs.mono (S.ℱ.le s) le_rfl
  have hRm := Rr_meas m hR s h
  set R := Rr m S s h with hRdef
  have hRp : ∀ ω, 0 < R ω := fun ω => Rr_pos m s h ω
  set V1 : Ω → ℝ := fun ω => V ω * (1 + Z ω ^ 2) with hV1
  set V2 : Ω → ℝ := fun ω => V ω * Z ω ^ 2 with hV2
  have hV1m : Measurable[S.ℱ s] V1 := hVm.mul (measurable_const.add (hZm.pow_const 2))
  have hV2m : Measurable[S.ℱ s] V2 := hVm.mul (hZm.pow_const 2)
  have hV10 : ∀ ω, 0 ≤ V1 ω := fun ω => mul_nonneg (hV0 ω) (by positivity)
  have hV20 : ∀ ω, 0 ≤ V2 ω := fun ω => mul_nonneg (hV0 ω) (by positivity)
  have iV1 : Integrable V1 P := by
    have : Integrable (fun ω => V ω + V ω * Z ω ^ 2) P := hVi.add hVZ
    exact this.congr (ae_of_all _ fun ω => by simp only [hV1]; ring)
  have iV2 : Integrable V2 P := hVZ
  have hV21 : ∫ ω, V2 ω ∂P ≤ ∫ ω, V1 ω ∂P :=
    integral_mono iV2 iV1 fun ω => by simp only [hV1, hV2]; nlinarith [hV0 ω]
  have hIV1 : 0 ≤ ∫ ω, V1 ω ∂P := integral_nonneg fun ω => hV10 ω
  have hIV2 : 0 ≤ ∫ ω, V2 ω ∂P := integral_nonneg fun ω => hV20 ω
  -- W1, W2
  set W1 : Ω → ℝ := fun ω => V ω * (deriv (fun y => w y (S.ε s ω)) (Z ω) * Z ω) with hW1
  have hW1m : Measurable[S.ℱ s] W1 := by
    have := meas_zj hZm hεs (fun y j => deriv (fun z => w z j) y) (fun j => measurable_deriv _)
    exact hVm.mul (this.mul hZm)
  have hW1b : ∀ ω, |W1 ω| ≤ 2 * C1 * V1 ω := fun ω =>
    W1_pt (V ω) _ (Z ω) C1 (hV0 ω) (hZ0 ω) (hwC (S.ε s ω) (Z ω) (hZ0 ω))
  have iW1 : Integrable W1 P := (iV1.const_mul (2 * C1)).mono'
    (hW1m.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hW1b ω)
  have hW1R := mo_R_signed m hS s h W1 hW1m iW1
  set W2 : Ω → ℝ := fun ω => V ω * (deriv (deriv fun y => w y (S.ε s ω)) (Z ω) / 2 * Z ω ^ 2) with hW2
  have hW2m : Measurable[S.ℱ s] W2 := by
    have := meas_zj hZm hεs (fun y j => deriv (deriv fun z => w z j) y) (fun j => measurable_deriv _)
    exact hVm.mul ((this.div_const 2).mul (hZm.pow_const 2))
  have hW2b : ∀ ω, |W2 ω| ≤ Bn / 2 * V1 ω := fun ω =>
    W2_pt (V ω) _ (Z ω) Bn (hV0 ω) (hBnj (S.ε s ω) (Z ω) (hZ0 ω) (hZn ω))
  have iW2 : Integrable W2 P := (iV1.const_mul (Bn / 2)).mono'
    (hW2m.mono (S.ℱ.le s) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hW2b ω)
  obtain ⟨iW2R, hW2R⟩ := hsq s h hh0 hh1 W2 hW2m iW2
  obtain ⟨i20, b20⟩ := h20 s h hh0 hh1 V2 hV2m hV20 iV2
  obtain ⟨i40, b40⟩ := h40 s h hh0 hh1 V2 hV2m hV20 iV2
  obtain ⟨C02, -, h02⟩ := mo_Rk m hS 0 2
  obtain ⟨i02, -⟩ := h02 s h hh0 hh1 V2 hV2m hV20 iV2
  -- the integrand
  set G : Ω → ℝ := fun ω => V ω * (w (Z ω * R ω) (S.ε s ω) - w (Z ω) (S.ε s ω)) with hG
  have hwm : ∀ j, Measurable fun y => w (max y 0) j := fun j => meas_pos_comp (hwc j)
  have hGm : Measurable G := by
    have m1 := meas_zj (hZm'.mul hRm) hεs' (fun y j => w (max y 0) j) hwm
    have m2 := meas_zj hZm' hεs' (fun y j => w (max y 0) j) hwm
    have e : G = fun ω => V ω * (w (max (Z ω * R ω) 0) (S.ε s ω) - w (max (Z ω) 0) (S.ε s ω)) := by
      funext ω; simp only [hG, max_eq_left (mul_pos (hZ0 ω) (hRp ω)).le, max_eq_left (hZ0 ω).le]
    rw [e]; exact hVm'.mul (m1.sub m2)
  have hGb : ∀ ω, |G ω| ≤ K * (2 * V1 ω + V2 ω * (|R ω - 1| ^ 0 * R ω ^ 2)) := by
    intro ω
    have a1 := hwK (S.ε s ω) (Z ω * R ω) (mul_pos (hZ0 ω) (hRp ω)).le
    have a2 := hwK (S.ε s ω) (Z ω) (hZ0 ω).le
    have := delta_pt K 1 _ _ (Z ω) (R ω) (V ω) hK0.le one_pos le_rfl a1 a2 (hV0 ω)
    simpa [hG, hV1, hV2, one_mul] using this
  have iG : Integrable G P := (((iV1.const_mul 2).add i02).const_mul K).mono' hGm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hGb ω)
  refine ⟨iG, ?_⟩
  set A1 : Ω → ℝ := fun ω => W1 ω * R ω - W1 ω with hA1
  set A2 : Ω → ℝ := fun ω => W2 ω * (R ω - 1) ^ 2 with hA2
  set A3 : Ω → ℝ := fun ω => ω0 / 2 * (V2 ω * (|R ω - 1| ^ 2 * R ω ^ 0)) with hA3
  set A4 : Ω → ℝ := fun ω => (B + Bn) / (2 * θ ^ 2) * (V2 ω * (|R ω - 1| ^ 4 * R ω ^ 0)) with hA4
  have iA1 : Integrable A1 P := hW1R.1.sub iW1
  have iA2 : Integrable A2 P := iW2R
  have iA3 : Integrable A3 P := i20.const_mul _
  have iA4 : Integrable A4 P := i40.const_mul _
  have i12 : Integrable (fun ω => A1 ω + A2 ω) P := iA1.add iA2
  have i123 : Integrable (fun ω => A1 ω + A2 ω + A3 ω) P := i12.add iA3
  have i1234 : Integrable (fun ω => A1 ω + A2 ω + A3 ω + A4 ω) P := i123.add iA4
  have hpt : ∀ ω, G ω ≤ A1 ω + A2 ω + A3 ω + A4 ω := by
    intro ω
    have hmod : ∀ u, 0 < u → u ≤ 2 * n → |u - Z ω| ≤ n * θ →
        |deriv (deriv fun y => w y (S.ε s ω)) u - deriv (deriv fun y => w y (S.ε s ω)) (Z ω)| ≤ ω0 :=
      fun u hu hu2 hud => hmj (S.ε s ω) u (Z ω) hu hu2 (hZ0 ω) (by linarith [hZn ω]) (hud.trans hnθ)
    have r := rem_pt (hd (S.ε s ω)) (hd2 (S.ε s ω)) (hwB (S.ε s ω)) hn hθ0 hθ1 hω00.le (hZ0 ω)
      (hZn ω) (hRp ω) (hBnj (S.ε s ω) (Z ω) (hZ0 ω) (hZn ω)) hmod
    have := diff_pt (V ω) _ _ (Z ω) (R ω) _ _ ω0 B Bn θ (hV0 ω) r
    simp only [hG, hA1, hA2, hA3, hA4, hW1, hW2, hV2]
    exact this
  have hI : ∫ ω, G ω ∂P ≤ ∫ ω, (A1 ω + A2 ω + A3 ω + A4 ω) ∂P := integral_mono iG i1234 hpt
  rw [integral_add i123 iA4, integral_add i12 iA3, integral_add iA1 iA2] at hI
  -- bounds
  have bA1 : ∫ ω, A1 ω ∂P ≤ -(m.δ * h) * ∫ ω, W1 ω ∂P +
      (m.δ * h) ^ 2 * Real.exp m.δ * (2 * C1 * ∫ ω, V1 ω ∂P) := by
    have e : ∫ ω, A1 ω ∂P = (Real.exp (-(m.δ * h)) - 1) * ∫ ω, W1 ω ∂P := by
      simp only [hA1]; rw [integral_sub hW1R.1 iW1, hW1R.2]; ring
    rw [e]
    have hW1I : |∫ ω, W1 ω ∂P| ≤ 2 * C1 * ∫ ω, V1 ω ∂P := by
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_const_mul]
      exact integral_mono iW1.abs (iV1.const_mul _) hW1b
    exact expm1_bd (m.δ * h) _ m.δ (by positivity) (mul_le_of_le_one_right hδ.le hh1) hW1I
  have bA2 : ∫ ω, A2 ω ∂P ≤ h * ∫ ω, W2 ω * m.σ (S.ε s ω) ^ 2 ∂P + Csq * t ^ 3 * (Bn / 2 * ∫ ω, V1 ω ∂P) := by
    have hW2I : ∫ ω, |W2 ω| ∂P ≤ Bn / 2 * ∫ ω, V1 ω ∂P := by
      rw [← integral_const_mul]
      exact integral_mono iW2.abs (iV1.const_mul _) hW2b
    have := (abs_le.1 hW2R).2
    have h3 : Csq * t ^ 3 * ∫ ω, |W2 ω| ∂P ≤ Csq * t ^ 3 * (Bn / 2 * ∫ ω, V1 ω ∂P) :=
      mul_le_mul_of_nonneg_left hW2I (by positivity)
    simp only [hA2]
    linarith
  have bA3 : ∫ ω, A3 ω ∂P ≤ e / 4 * h * ∫ ω, V1 ω ∂P := by
    simp only [hA3]; rw [integral_const_mul]
    rw [htt] at b20
    have h1 : ω0 / 2 * ∫ ω, V2 ω * (|R ω - 1| ^ 2 * R ω ^ 0) ∂P ≤ ω0 / 2 * (C20 * h * ∫ ω, V2 ω ∂P) :=
      mul_le_mul_of_nonneg_left b20 (by positivity)
    have h2 : ω0 / 2 * (C20 * h * ∫ ω, V2 ω ∂P) = (ω0 / 2 * C20) * h * ∫ ω, V2 ω ∂P := by ring
    have h3 : (ω0 / 2 * C20) * h * ∫ ω, V2 ω ∂P ≤ e / 4 * h * ∫ ω, V1 ω ∂P :=
      mul_le_mul (mul_le_mul_of_nonneg_right hω0C hh0.le) hV21 hIV2 (by positivity)
    linarith
  have bA4 : ∫ ω, A4 ω ∂P ≤ (B + Bn) / (2 * θ ^ 2) * C40 * h ^ 2 * ∫ ω, V1 ω ∂P := by
    simp only [hA4]; rw [integral_const_mul]
    have q2 : t ^ 4 = (h : ℝ) ^ 2 := by rw [← htt]; ring
    rw [q2] at b40
    have h1 := mul_le_mul_of_nonneg_left b40 (by positivity : (0:ℝ) ≤ (B + Bn) / (2 * θ ^ 2))
    have h2 : C40 * (h : ℝ) ^ 2 * ∫ ω, V2 ω ∂P ≤ C40 * h ^ 2 * ∫ ω, V1 ω ∂P :=
      mul_le_mul_of_nonneg_left hV21 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (B + Bn) / (2 * θ ^ 2))
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := by ring
  -- main term identity
  have hmainI : ∫ ω, V ω * (-(m.δ * Z ω * deriv (fun y => w y (S.ε s ω)) (Z ω)) +
      m.σ (S.ε s ω) ^ 2 / 2 * Z ω ^ 2 * deriv (deriv fun y => w y (S.ε s ω)) (Z ω)) ∂P =
      -m.δ * ∫ ω, W1 ω ∂P + ∫ ω, W2 ω * m.σ (S.ε s ω) ^ 2 ∂P := by
    have iW2s : Integrable (fun ω => W2 ω * m.σ (S.ε s ω) ^ 2) P := by
      refine iW2.mul_bdd (c := smax m) ?_ (ae_of_all _ fun ω => ?_)
      · exact ((Measurable.of_discrete (f := fun j : Fin 2 => m.σ j ^ 2)).comp hεs').aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sig_le m _
    have j1 : Integrable (fun ω => -m.δ * W1 ω) P := iW1.const_mul _
    rw [← integral_const_mul, ← integral_add j1 iW2s]
    congr 1; funext ω; simp only [hW1, hW2]; ring
  rw [hmainI]
  have herr := diff_err h t a c1 c2 (∫ ω, V1 ω ∂P) (e / 2) hh0.le ht0 hht hta hac hc10 hc20 hIV1 htt
  have e5 : c1 * (h : ℝ) ^ 2 * ∫ ω, V1 ω ∂P = (m.δ * h) ^ 2 * Real.exp m.δ * (2 * C1 * ∫ ω, V1 ω ∂P) +
      (B + Bn) / (2 * θ ^ 2) * C40 * h ^ 2 * ∫ ω, V1 ω ∂P := by rw [hc1]; ring
  have e6 : c2 * t ^ 3 * ∫ ω, V1 ω ∂P = Csq * t ^ 3 * (Bn / 2 * ∫ ω, V1 ω ∂P) := by rw [hc2]; ring
  have e7 : (h : ℝ) * (-m.δ * ∫ ω, W1 ω ∂P + ∫ ω, W2 ω * m.σ (S.ε s ω) ^ 2 ∂P) =
      -(m.δ * h) * ∫ ω, W1 ω ∂P + h * ∫ ω, W2 ω * m.σ (S.ε s ω) ^ 2 ∂P := by ring
  have e8 : e * h * ∫ ω, V1 ω ∂P = e / 2 * h * ∫ ω, V1 ω ∂P + e / 4 * h * ∫ ω, V1 ω ∂P +
      e / 4 * h * ∫ ω, V1 ω ∂P := by ring
  have hpos : 0 ≤ e / 4 * h * ∫ ω, V1 ω ∂P := by positivity
  linarith

end DIF

section LOC

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma loc_comb (E h ρ I XJ XG MJ MG Wt MF e1 cJ cG K X : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hρ : 0 ≤ ρ) (hE : E = Real.exp (-(ρ * h))) (hI : 0 ≤ I)
    (hXJ : XJ ≤ h * MJ + e1 * h * I) (hXG : XG ≤ h * MG + e1 * h * I)
    (hMJ : |MJ| ≤ cJ * I) (hMG : |MG| ≤ cG * I) (hW : |Wt| ≤ K * I)
    (hX : X = E * XJ + E * XG + (E - 1) * Wt) (hmain : MJ + MG - ρ * Wt ≤ -MF) (he1 : 0 ≤ e1) :
    X ≤ -h * MF + (2 * e1 + ρ * h * (cJ + cG) + ρ ^ 2 * h * Real.exp ρ * K) * h * I := by
  obtain ⟨d0, d1⟩ := exp_neg_bounds (mul_nonneg hρ hh0)
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE1 : E ≤ 1 := by rw [hE]; linarith
  have hcJ : 0 ≤ cJ * I := (abs_nonneg _).trans hMJ
  have hcG : 0 ≤ cG * I := (abs_nonneg _).trans hMG
  have a1 : E * XJ ≤ E * (h * MJ) + E * (e1 * h * I) := by nlinarith
  have a2 : E * XG ≤ E * (h * MG) + E * (e1 * h * I) := by nlinarith
  have a3 : E * (e1 * h * I) ≤ e1 * h * I := by
    have : 0 ≤ e1 * h * I := by positivity
    nlinarith
  have a4 : E * (h * MJ) ≤ h * MJ + ρ * h * (h * (cJ * I)) := by
    have : E * (h * MJ) - h * MJ = -(1 - E) * (h * MJ) := by ring
    have h1 : -(1 - E) * (h * MJ) ≤ (1 - E) * (h * |MJ|) := by
      have hE' : 0 ≤ 1 - E := by linarith
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (neg_le_abs MJ) hh0) hE'
      linarith
    have h2 : (1 - E) * (h * |MJ|) ≤ (ρ * h) * (h * (cJ * I)) := by
      apply mul_le_mul (by rw [hE]; linarith) (mul_le_mul_of_nonneg_left hMJ hh0)
        (by positivity) (by positivity)
    linarith
  have a5 : E * (h * MG) ≤ h * MG + ρ * h * (h * (cG * I)) := by
    have : E * (h * MG) - h * MG = -(1 - E) * (h * MG) := by ring
    have h1 : -(1 - E) * (h * MG) ≤ (1 - E) * (h * |MG|) := by
      have hE' : 0 ≤ 1 - E := by linarith
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (neg_le_abs MG) hh0) hE'
      linarith
    have h2 : (1 - E) * (h * |MG|) ≤ (ρ * h) * (h * (cG * I)) := by
      apply mul_le_mul (by rw [hE]; linarith) (mul_le_mul_of_nonneg_left hMG hh0)
        (by positivity) (by positivity)
    linarith
  have a6 : (E - 1) * Wt ≤ -(ρ * h) * Wt + (ρ * h) ^ 2 * Real.exp ρ * (K * I) := by
    rw [hE]
    exact expm1_bd (ρ * h) Wt ρ (mul_nonneg hρ hh0) (mul_le_of_le_one_right hρ hh1) hW
  have a7 : h * (MJ + MG - ρ * Wt) ≤ h * (-MF) := mul_le_mul_of_nonneg_left hmain hh0
  rw [hX]
  have e : (2 * e1 + ρ * h * (cJ + cG) + ρ ^ 2 * h * Real.exp ρ * K) * h * I =
      2 * (e1 * h * I) + ρ * h * (h * (cJ * I)) + ρ * h * (h * (cG * I)) +
        (ρ * h) ^ 2 * Real.exp ρ * (K * I) := by ring
  rw [e]
  nlinarith

lemma Gp_pt (v d d2 z δ σ2 C1 Bn A : ℝ) (hv : 0 ≤ v) (hz : 0 < z) (hδ : 0 ≤ δ)
    (hσ0 : 0 ≤ σ2) (hσ : σ2 ≤ A) (hd : |d| ≤ C1 * (1 + z)) (hd2 : |d2| ≤ Bn) :
    |v * (-(δ * z * d) + σ2 / 2 * z ^ 2 * d2)| ≤ (δ * (2 * C1) + A * (Bn / 2)) * (v * (1 + z ^ 2)) := by
  have a1 := W1_pt v d z C1 hv hz hd
  have a2 := W2_pt v d2 z Bn hv hd2
  have e : v * (-(δ * z * d) + σ2 / 2 * z ^ 2 * d2) = -δ * (v * (d * z)) + σ2 * (v * (d2 / 2 * z ^ 2)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (-δ), abs_mul σ2, abs_neg, abs_of_nonneg hδ, abs_of_nonneg hσ0]
  have hBn : 0 ≤ Bn := (abs_nonneg _).trans hd2
  have hv1 : 0 ≤ v * (1 + z ^ 2) := by positivity
  have b1 := mul_le_mul_of_nonneg_left a1 hδ
  have b2 : σ2 * |v * (d2 / 2 * z ^ 2)| ≤ A * (Bn / 2 * (v * (1 + z ^ 2))) :=
    mul_le_mul hσ a2 (abs_nonneg _) ((hσ0).trans hσ)
  nlinarith

lemma pD_pt (v pj w1 w0 z K pb : ℝ) (hv : 0 ≤ v) (hp0 : 0 ≤ pj) (hpb : pj ≤ pb)
    (h1 : |w1| ≤ K * (1 + z ^ 2)) (h0 : |w0| ≤ K * (1 + z ^ 2)) :
    |v * (pj * (w1 - w0))| ≤ pb * (2 * K) * (v * (1 + z ^ 2)) := by
  rw [abs_mul, abs_of_nonneg hv, abs_mul, abs_of_nonneg hp0]
  have : |w1 - w0| ≤ 2 * K * (1 + z ^ 2) := (abs_sub _ _).trans (by linarith)
  have hK : 0 ≤ 2 * K * (1 + z ^ 2) := (abs_nonneg _).trans this
  have := mul_le_mul hpb this (abs_nonneg _) (hp0.trans hpb)
  have := mul_le_mul_of_nonneg_left this hv
  nlinarith

lemma hjb_pt (v pj D G' ρ wz F : ℝ) (hv : 0 ≤ v) (h : pj * D + G' - ρ * wz + F ≤ 0) :
    v * (pj * D) + v * G' - ρ * (v * wz) + v * F ≤ 0 := by
  have := mul_le_mul_of_nonneg_left h hv
  nlinarith

lemma one_step_local (hS : IsSetting m P S) (hp : ∀ j, 0 < m.p j) (hδ : 0 < m.δ)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (Q : Fin 2 → ℝ)
    (w : ℝ → Fin 2 → ℝ) (K B C1 : ℝ) (hK0 : 0 < K) (hB0 : 0 ≤ B) (hC10 : 0 ≤ C1)
    (hws : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0))
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + y ^ 2))
    (hwB : ∀ j, ∀ y : ℝ, 0 < y → deriv (deriv fun z => w z j) y ≤ B)
    (hwC : ∀ j, ∀ y : ℝ, 0 < y → |deriv (fun z => w z j) y| ≤ C1 * (1 + y))
    (hd : ∀ j, ∀ u, 0 < u → HasDerivAt (fun z => w z j) (deriv (fun z => w z j) u) u)
    (hd2 : ∀ j, ∀ u, 0 < u → HasDerivAt (deriv fun z => w z j) (deriv (deriv fun z => w z j) u) u)
    (hw_hjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0)
    (n : ℝ) (hn : 0 < n) :
    ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ h0 →
      ∀ V Z : Ω → ℝ, Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) →
      (∀ ω, 0 < Z ω) → (∀ ω, Z ω ≤ n) → Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      ∫ ω, V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω)) ∂P ≤
        -(h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P
        + e * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P := by
  intro e he
  have hR := reg_of m P S hS
  obtain ⟨Ct, hCt, htail⟩ := one_step_tail m hS hp hδ hρ hc Q w K B C1 hK0 hB0 hC10 hwc hwK hwB hwC hd hd2
  obtain ⟨hJ0, hJ0p, hjump⟩ := one_step_jump m hS hp w K C1 hK0 hC10 hwc hwK hwC hd (e / 4) (by positivity)
  obtain ⟨hD0, hD0p, hdiff⟩ := one_step_diff m hS hp hδ w K B C1 hK0 hB0 hC10 hws hwc hwK hwB hwC hd hd2
    n hn (e / 4) (by positivity)
  obtain ⟨B0', hB0'⟩ := d2_bdd (hws 0) n
  obtain ⟨B1', hB1'⟩ := d2_bdd (hws 1) n
  set Bn := max (max B0' B1') 0 with hBn
  have hBn0 : 0 ≤ Bn := le_max_right _ _
  have hBnj : ∀ j : Fin 2, ∀ y, 0 < y → y ≤ n → |deriv (deriv fun z => w z j) y| ≤ Bn := by
    intro j y hy hyn
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with e | e <;> rw [e]
    · exact (hB0' y ⟨hy, hyn⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hB1' y ⟨hy, hyn⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  set pb := m.p 0 + m.p 1 with hpb
  have hpb0 : 0 ≤ pb := by linarith [hp 0, hp 1]
  have hpj : ∀ j : Fin 2, m.p j ≤ pb := fun j => by
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with e | e <;> rw [e] <;> linarith [hp 0, hp 1]
  set cJ := pb * (2 * K) with hcJ
  set cG := m.δ * (2 * C1) + smax m * (Bn / 2) with hcG
  have hcJ0 : 0 ≤ cJ := by positivity
  have hcG0 : 0 ≤ cG := by have := smax_nonneg m; positivity
  set D3 := m.ρ * (cJ + cG) + m.ρ ^ 2 * Real.exp m.ρ * K with hD3
  have hD30 : 0 ≤ D3 := by positivity
  set h3 := e / 2 / (D3 + 1) with hh3def
  refine ⟨min (min hJ0 hD0) (min 1 h3), by positivity, ?_⟩
  intro s h hh0 hhh V Z hVm hZm hV0 hZ0 hZn hVi hVZ
  have hhJ : (h : ℝ) ≤ hJ0 := hhh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhD : (h : ℝ) ≤ hD0 := hhh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh1 : (h : ℝ) ≤ 1 := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : (h : ℝ) ≤ h3 := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨iΔ, -⟩ := htail s h hh0 hh1 V Z hVm hZm hV0 hZ0 hVi hVZ
  obtain ⟨iJ, bJ⟩ := hjump s h hh0 hhJ V Z hVm hZm hV0 hZ0 hVi hVZ
  obtain ⟨iG, bG⟩ := hdiff s h hh0 hhD V Z hVm hZm hV0 hZ0 hZn hVi hVZ
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hZm' : Measurable Z := hZm.mono (S.ℱ.le s) le_rfl
  have hεs' : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  set V1 : Ω → ℝ := fun ω => V ω * (1 + Z ω ^ 2) with hV1
  have iV1 : Integrable V1 P := by
    have : Integrable (fun ω => V ω + V ω * Z ω ^ 2) P := hVi.add hVZ
    exact this.congr (ae_of_all _ fun ω => by simp only [hV1]; ring)
  have hIV1 : 0 ≤ ∫ ω, V1 ω ∂P := integral_nonneg fun ω => mul_nonneg (hV0 ω) (by positivity)
  have hwm : ∀ j, Measurable fun y => w (max y 0) j := fun j => meas_pos_comp (hwc j)
  -- integrands
  set fW : Ω → ℝ := fun ω => V ω * w (Z ω) (S.ε s ω) with hfW
  have hfWm : Measurable fW := by
    have := meas_zj hZm' hεs' (fun y j => w (max y 0) j) hwm
    have e : fW = fun ω => V ω * w (max (Z ω) 0) (S.ε s ω) := by
      funext ω; simp only [hfW, max_eq_left (hZ0 ω).le]
    rw [e]; exact hVm'.mul this
  have hfWb : ∀ ω, |fW ω| ≤ K * V1 ω := fun ω => by
    simp only [hfW, hV1]; rw [abs_mul, abs_of_nonneg (hV0 ω)]
    have := mul_le_mul_of_nonneg_left (hwK (S.ε s ω) (Z ω) (hZ0 ω).le) (hV0 ω)
    linarith
  have ifW : Integrable fW P := (iV1.const_mul K).mono' hfWm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfWb ω)
  set fJ : Ω → ℝ := fun ω => V ω * (m.p (S.ε s ω) * (w (Z ω) (1 - S.ε s ω) - w (Z ω) (S.ε s ω)))
    with hfJ
  have hfJb : ∀ ω, |fJ ω| ≤ cJ * V1 ω := fun ω =>
    pD_pt (V ω) _ _ _ (Z ω) K pb (hV0 ω) (hp _).le (hpj _) (hwK _ _ (hZ0 ω).le) (hwK _ _ (hZ0 ω).le)
  have hfJm : Measurable fJ := by
    have m1 := meas_zj hZm' hεs' (fun y j => m.p j * (w (max y 0) (1 - j) - w (max y 0) j))
      (fun j => ((hwm (1 - j)).sub (hwm j)).const_mul _)
    have e : fJ = fun ω => V ω * (m.p (S.ε s ω) * (w (max (Z ω) 0) (1 - S.ε s ω) -
        w (max (Z ω) 0) (S.ε s ω))) := by
      funext ω; simp only [hfJ, max_eq_left (hZ0 ω).le]
    rw [e]; exact hVm'.mul m1
  have ifJ : Integrable fJ P := (iV1.const_mul cJ).mono' hfJm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfJb ω)
  set fG : Ω → ℝ := fun ω => V ω * (-(m.δ * Z ω * deriv (fun y => w y (S.ε s ω)) (Z ω)) +
      m.σ (S.ε s ω) ^ 2 / 2 * Z ω ^ 2 * deriv (deriv fun y => w y (S.ε s ω)) (Z ω)) with hfG
  have hfGb : ∀ ω, |fG ω| ≤ cG * V1 ω := fun ω =>
    Gp_pt (V ω) _ _ (Z ω) m.δ _ C1 Bn (smax m) (hV0 ω) (hZ0 ω) hδ.le (sq_nonneg _) (sig_le m _)
      (hwC _ _ (hZ0 ω)) (hBnj _ _ (hZ0 ω) (hZn ω))
  have hfGm : Measurable fG := by
    have m1 := meas_zj hZm' hεs' (fun y j => -(m.δ * y * deriv (fun z => w z j) y) +
      m.σ j ^ 2 / 2 * y ^ 2 * deriv (deriv fun z => w z j) y)
      (fun j => (((measurable_const.mul measurable_id).mul (measurable_deriv _)).neg).add
        ((measurable_const.mul (measurable_id.pow_const 2)).mul (measurable_deriv _)))
    exact hVm'.mul m1
  have ifG : Integrable fG P := (iV1.const_mul cG).mono' hfGm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfGb ω)
  set fF : Ω → ℝ := fun ω => V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) with hfF
  have hfFm : Measurable fF :=
    hVm'.mul (((Measurable.of_discrete (f := fun j => eta m Q j)).comp hεs').mul hZm' |>.sub
        ((hZm'.pow_const 2).const_mul _))
  have ifF : Integrable fF P := by
    set eb := |eta m Q 0| + |eta m Q 1|
    refine (iV1.const_mul (eb + m.c)).mono' hfFm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact vF_abs (V ω) (Z ω) (eta m Q (S.ε s ω)) m.c eb (hV0 ω) (hZ0 ω).le hc.le
      (by rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with e | e <;> rw [e] <;> simp [eb, abs_nonneg])
  -- main HJB inequality
  have hmain : (∫ ω, fJ ω ∂P) + (∫ ω, fG ω ∂P) - m.ρ * (∫ ω, fW ω ∂P) ≤ -∫ ω, fF ω ∂P := by
    have hpt : ∀ ω, fJ ω + fG ω - m.ρ * fW ω + fF ω ≤ 0 := by
      intro ω
      have h := hw_hjb (S.ε s ω) (Z ω) (hZ0 ω)
      unfold genL at h
      rw [genMat_sum] at h
      exact hjb_pt (V ω) _ _ _ m.ρ _ _ (hV0 ω) (by linarith)
    have j1 : Integrable (fun ω => fJ ω + fG ω) P := ifJ.add ifG
    have j2 : Integrable (fun ω => fJ ω + fG ω - m.ρ * fW ω) P := j1.sub (ifW.const_mul _)
    have := integral_nonpos (μ := P) (f := fun ω => fJ ω + fG ω - m.ρ * fW ω + fF ω) hpt
    rw [integral_add j2 ifF, integral_sub j1 (ifW.const_mul _), integral_add ifJ ifG,
      integral_const_mul] at this
    linarith
  -- the decomposition of Δ
  set E := Real.exp (-(m.ρ * h)) with hE
  have hX : ∫ ω, V ω * (E * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) - w (Z ω) (S.ε s ω)) ∂P =
      E * (∫ ω, V ω * (w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) - w (Z ω * Rr m S s h ω) (S.ε s ω)) ∂P)
      + E * (∫ ω, V ω * (w (Z ω * Rr m S s h ω) (S.ε s ω) - w (Z ω) (S.ε s ω)) ∂P)
      + (E - 1) * ∫ ω, fW ω ∂P := by
    have i1 : Integrable (fun ω => E * (V ω * (w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) -
        w (Z ω * Rr m S s h ω) (S.ε s ω)))) P := iJ.const_mul E
    have i2 : Integrable (fun ω => E * (V ω * (w (Z ω * Rr m S s h ω) (S.ε s ω) -
        w (Z ω) (S.ε s ω)))) P := iG.const_mul E
    have i3 : Integrable (fun ω => (E - 1) * fW ω) P := ifW.const_mul (E - 1)
    have i12 : Integrable (fun ω => E * (V ω * (w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) -
        w (Z ω * Rr m S s h ω) (S.ε s ω))) + E * (V ω * (w (Z ω * Rr m S s h ω) (S.ε s ω) -
        w (Z ω) (S.ε s ω)))) P := i1.add i2
    have e : (fun ω => V ω * (E * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) - w (Z ω) (S.ε s ω))) =
        fun ω => (E * (V ω * (w (Z ω * Rr m S s h ω) (S.ε (s + h) ω) -
        w (Z ω * Rr m S s h ω) (S.ε s ω))) + E * (V ω * (w (Z ω * Rr m S s h ω) (S.ε s ω) -
        w (Z ω) (S.ε s ω)))) + (E - 1) * fW ω := by
      funext ω; simp only [hfW]; ring
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have := loc_comb E h m.ρ (∫ ω, V1 ω ∂P) _ _ (∫ ω, fJ ω ∂P) (∫ ω, fG ω ∂P) (∫ ω, fW ω ∂P)
    (∫ ω, fF ω ∂P) (e / 4) cJ cG K _ hh0.le hh1 hρ.le hE hIV1 bJ bG
    (by refine (abs_integral_le_integral_abs).trans ?_; rw [← integral_const_mul]
        exact integral_mono ifJ.abs (iV1.const_mul _) hfJb)
    (by refine (abs_integral_le_integral_abs).trans ?_; rw [← integral_const_mul]
        exact integral_mono ifG.abs (iV1.const_mul _) hfGb)
    (by refine (abs_integral_le_integral_abs).trans ?_; rw [← integral_const_mul]
        exact integral_mono ifW.abs (iV1.const_mul _) hfWb)
    hX hmain (by positivity)
  refine this.trans ?_
  have hc3 : m.ρ * h * (cJ + cG) + m.ρ ^ 2 * h * Real.exp m.ρ * K ≤ e / 2 := by
    have e1 : m.ρ * h * (cJ + cG) + m.ρ ^ 2 * h * Real.exp m.ρ * K = D3 * h := by rw [hD3]; ring
    rw [e1]
    have : D3 * h ≤ D3 * h3 := mul_le_mul_of_nonneg_left hh3 hD30
    have h2 : D3 * h3 ≤ e / 2 := by
      rw [hh3def, show D3 * (e / 2 / (D3 + 1)) = e / 2 * (D3 / (D3 + 1)) by ring]
      have : D3 / (D3 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    linarith
  have : (2 * (e / 4) + m.ρ * h * (cJ + cG) + m.ρ ^ 2 * h * Real.exp m.ρ * K) * h *
      ∫ ω, V1 ω ∂P ≤ e * h * ∫ ω, V1 ω ∂P := by
    apply mul_le_mul_of_nonneg_right _ hIV1
    apply mul_le_mul_of_nonneg_right _ hh0.le
    linarith
  linarith

end LOC
section FULL

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma iF_of (hR : Reg S) (hc : 0 < m.c) (Q : Fin 2 → ℝ) (s : ℝ≥0) (V Z : Ω → ℝ)
    (hVm : Measurable V) (hZm : Measurable Z) (hV0 : ∀ ω, 0 ≤ V ω) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hVi : Integrable V P) (hVZ : Integrable (fun ω => V ω * Z ω ^ 2) P) :
    Integrable (fun ω => V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2)) P := by
  have hεs' : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  have iV1 : Integrable (fun ω => V ω * (1 + Z ω ^ 2)) P := by
    have : Integrable (fun ω => V ω + V ω * Z ω ^ 2) P := hVi.add hVZ
    exact this.congr (ae_of_all _ fun ω => by ring)
  have hm : Measurable fun ω => V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) :=
    hVm.mul (((Measurable.of_discrete (f := fun j => eta m Q j)).comp hεs').mul hZm |>.sub
        ((hZm.pow_const 2).const_mul _))
  set eb := |eta m Q 0| + |eta m Q 1|
  refine (iV1.const_mul (eb + m.c)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact vF_abs (V ω) (Z ω) (eta m Q (S.ε s ω)) m.c eb (hV0 ω) (hZ0 ω) hc.le
    (by rcases Fin.exists_fin_two.1 ⟨S.ε s ω, rfl⟩ with e | e <;> rw [e] <;> simp [eb, abs_nonneg])

lemma split_pt (V Z n : ℝ) (g : ℝ → ℝ) :
    V * g Z = (if Z ≤ n then V else 0) * g (min Z n) + (if Z ≤ n then 0 else V) * g Z := by
  split_ifs with hz
  · rw [min_eq_left hz]; ring
  · ring

lemma one_step_full (hS : IsSetting m P S) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (hw_hjb : ∀ j, ∀ y : ℝ, 0 < y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 < n → ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ h0 → ∀ V Z : Ω → ℝ,
      Measurable[S.ℱ s] V → Measurable[S.ℱ s] Z → (∀ ω, 0 ≤ V ω) → (∀ ω, 0 < Z ω) →
      Integrable V P → Integrable (fun ω => V ω * Z ω ^ 2) P →
      Integrable (fun ω => V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω))) P ∧
      ∫ ω, V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω)) ∂P ≤
        -(h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P
        + e * h * ∫ ω, V ω * (1 + Z ω ^ 2) ∂P
        + C * h * ∫ ω, (if n < Z ω then V ω * (1 + Z ω ^ 2) else 0) ∂P := by
  have hp' : ∀ j, 0 < m.p j := fun j => (hp j).1
  have hR := reg_of m P S hS
  obtain ⟨K, B, C1, hK0, hB0, hC10, hw⟩ :=
    w_facts m hδ hσ hp' hρ hc hκ Q w hw_smooth hw_growth hw_deriv hw_hjb
  have hwK := fun j => (hw j).1
  have hwB := fun j => (hw j).2.1
  have hwC := fun j => (hw j).2.2
  have hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0) := fun j => (hw_smooth j).continuousOn
  have hd := fun j => (C2_hasDeriv (hw_smooth j)).1
  have hd2 := fun j => (C2_hasDeriv (hw_smooth j)).2
  obtain ⟨Ct, hCt, htail⟩ :=
    one_step_tail m hS hp' hδ hρ hc Q w K B C1 hK0 hB0 hC10 hwc hwK hwB hwC hd hd2
  refine ⟨Ct, hCt, fun n hn e he => ?_⟩
  obtain ⟨h0, hh0p, hloc⟩ := one_step_local m hS hp' hδ hρ hc Q w K B C1 hK0 hB0 hC10 hw_smooth
    hwc hwK hwB hwC hd hd2 hw_hjb n hn e he
  refine ⟨min h0 1, by positivity, ?_⟩
  intro s h hh hhh V Z hVm hZm hV0 hZ0 hVi hVZ
  have hh1 : (h : ℝ) ≤ 1 := hhh.trans (min_le_right _ _)
  have hhl : (h : ℝ) ≤ h0 := hhh.trans (min_le_left _ _)
  set VL : Ω → ℝ := fun ω => if Z ω ≤ n then V ω else 0 with hVL
  set VT : Ω → ℝ := fun ω => if Z ω ≤ n then 0 else V ω with hVT
  set ZL : Ω → ℝ := fun ω => min (Z ω) n with hZL
  have hsetm : MeasurableSet[S.ℱ s] {ω | Z ω ≤ n} := measurableSet_le hZm measurable_const
  have hVLm : Measurable[S.ℱ s] VL := Measurable.ite hsetm hVm measurable_const
  have hVTm : Measurable[S.ℱ s] VT := Measurable.ite hsetm measurable_const hVm
  have hZLm : Measurable[S.ℱ s] ZL := hZm.min measurable_const
  have hVm' : Measurable V := hVm.mono (S.ℱ.le s) le_rfl
  have hZm' : Measurable Z := hZm.mono (S.ℱ.le s) le_rfl
  have hVLm' : Measurable VL := hVLm.mono (S.ℱ.le s) le_rfl
  have hVTm' : Measurable VT := hVTm.mono (S.ℱ.le s) le_rfl
  have hZLm' : Measurable ZL := hZLm.mono (S.ℱ.le s) le_rfl
  have hVL0 : ∀ ω, 0 ≤ VL ω := fun ω => by simp only [hVL]; split_ifs <;> simp [hV0 ω]
  have hVT0 : ∀ ω, 0 ≤ VT ω := fun ω => by simp only [hVT]; split_ifs <;> simp [hV0 ω]
  have hVLle : ∀ ω, VL ω ≤ V ω := fun ω => by simp only [hVL]; split_ifs <;> simp [hV0 ω]
  have hVTle : ∀ ω, VT ω ≤ V ω := fun ω => by simp only [hVT]; split_ifs <;> simp [hV0 ω]
  have hZL0 : ∀ ω, 0 < ZL ω := fun ω => lt_min (hZ0 ω) hn
  have hZLn : ∀ ω, ZL ω ≤ n := fun ω => min_le_right _ _
  have hZLZ : ∀ ω, ZL ω ≤ Z ω := fun ω => min_le_left _ _
  have iVL : Integrable VL P := hVi.mono' hVLm'.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hVL0 ω)]; exact hVLle ω)
  have iVT : Integrable VT P := hVi.mono' hVTm'.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hVT0 ω)]; exact hVTle ω)
  have iVLZ : Integrable (fun ω => VL ω * ZL ω ^ 2) P := hVZ.mono'
    (hVLm'.mul (hZLm'.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hVL0 ω) (sq_nonneg _))]
      exact mul_le_mul (hVLle ω) (pow_le_pow_left₀ (hZL0 ω).le (hZLZ ω) 2) (sq_nonneg _) (hV0 ω))
  have iVTZ : Integrable (fun ω => VT ω * Z ω ^ 2) P := hVZ.mono'
    (hVTm'.mul (hZm'.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hVT0 ω) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hVTle ω) (sq_nonneg _))
  obtain ⟨iL, -⟩ := htail s h hh hh1 VL ZL hVLm hZLm hVL0 hZL0 iVL iVLZ
  obtain ⟨iT, bT⟩ := htail s h hh hh1 VT Z hVTm hZm hVT0 hZ0 iVT iVTZ
  have bL := hloc s h hh hhl VL ZL hVLm hZLm hVL0 hZL0 hZLn iVL iVLZ
  have hpt : ∀ ω, V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
      - w (Z ω) (S.ε s ω)) =
      VL ω * (Real.exp (-(m.ρ * h)) * w (ZL ω * Rr m S s h ω) (S.ε (s + h) ω) - w (ZL ω) (S.ε s ω))
      + VT ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω)) := fun ω =>
    split_pt (V ω) (Z ω) n (fun z => Real.exp (-(m.ρ * h)) * w (z * Rr m S s h ω) (S.ε (s + h) ω)
      - w z (S.ε s ω))
  have iΔ := (iL.add iT).congr (ae_of_all _ fun ω => (hpt ω).symm)
  refine ⟨iΔ, ?_⟩
  have hΔ : ∫ ω, V ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
      - w (Z ω) (S.ε s ω)) ∂P =
      (∫ ω, VL ω * (Real.exp (-(m.ρ * h)) * w (ZL ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (ZL ω) (S.ε s ω)) ∂P) +
      ∫ ω, VT ω * (Real.exp (-(m.ρ * h)) * w (Z ω * Rr m S s h ω) (S.ε (s + h) ω)
        - w (Z ω) (S.ε s ω)) ∂P := by
    rw [← integral_add iL iT]; exact integral_congr_ae (ae_of_all _ hpt)
  have iFL := iF_of m hR hc Q s VL ZL hVLm' hZLm' hVL0 (fun ω => (hZL0 ω).le) iVL iVLZ
  have iFT := iF_of m hR hc Q s VT Z hVTm' hZm' hVT0 (fun ω => (hZ0 ω).le) iVT iVTZ
  have hF : ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P =
      (∫ ω, VL ω * (eta m Q (S.ε s ω) * ZL ω - m.c * ZL ω ^ 2) ∂P) +
      ∫ ω, VT ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P := by
    rw [← integral_add iFL iFT]
    exact integral_congr_ae (ae_of_all _ fun ω =>
      split_pt (V ω) (Z ω) n (fun z => eta m Q (S.ε s ω) * z - m.c * z ^ 2))
  have iV1 : Integrable (fun ω => V ω * (1 + Z ω ^ 2)) P := by
    have : Integrable (fun ω => V ω + V ω * Z ω ^ 2) P := hVi.add hVZ
    exact this.congr (ae_of_all _ fun ω => by ring)
  have iVL1 : Integrable (fun ω => VL ω * (1 + ZL ω ^ 2)) P := by
    have : Integrable (fun ω => VL ω + VL ω * ZL ω ^ 2) P := iVL.add iVLZ
    exact this.congr (ae_of_all _ fun ω => by ring)
  have h1 : ∫ ω, VL ω * (1 + ZL ω ^ 2) ∂P ≤ ∫ ω, V ω * (1 + Z ω ^ 2) ∂P :=
    integral_mono iVL1 iV1 fun ω => mul_le_mul (hVLle ω)
      (by have := pow_le_pow_left₀ (hZL0 ω).le (hZLZ ω) 2; linarith) (by positivity) (hV0 ω)
  have h2 : ∫ ω, VT ω * (1 + Z ω ^ 2) ∂P = ∫ ω, (if n < Z ω then V ω * (1 + Z ω ^ 2) else 0) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hVT]
    by_cases hz : Z ω ≤ n
    · simp [hz, not_lt.2 hz]
    · simp [hz, lt_of_not_ge hz]
  rw [h2] at bT
  have e1 : -(h : ℝ) * ∫ ω, V ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P =
      -(h : ℝ) * (∫ ω, VL ω * (eta m Q (S.ε s ω) * ZL ω - m.c * ZL ω ^ 2) ∂P) +
      -(h : ℝ) * ∫ ω, VT ω * (eta m Q (S.ε s ω) * Z ω - m.c * Z ω ^ 2) ∂P := by
    rw [hF]; ring
  have e2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ e * h)
  rw [hΔ, e1]
  linarith

end FULL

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

section RIE

lemma floor_cell (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht0 : 0 ≤ t) (k : ℕ) :
    t ∈ Ico (T * k / N) (T * (k + 1) / N) ↔ ⌊t * N / T⌋₊ = k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hNr] at h1; rw [lt_div_iff₀ hNr] at h2
    constructor
    · rw [le_div_iff₀ hT]; linarith
    · rw [div_lt_iff₀ hT]; linarith
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hT] at h1; rw [div_lt_iff₀ hT] at h2
    constructor
    · rw [div_le_iff₀ hNr]; linarith
    · rw [lt_div_iff₀ hNr]; linarith

/-- left-endpoint step function of `f` on the grid `kT/N` -/
noncomputable def stepf (T : ℝ) (f : ℝ → ℝ≥0∞) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, (Ico (T * k / N) (T * (k + 1) / N)).indicator (fun _ => f (T * k / N)) t

lemma stepf_meas (T : ℝ) (f : ℝ → ℝ≥0∞) (N : ℕ) : Measurable (stepf T f N) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ico

lemma stepf_lintegral (T : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ≥0∞) (N : ℕ) :
    ∫⁻ t, stepf T f N t = ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * f (T * k / N) := by
  unfold stepf
  rw [lintegral_finset_sum _ fun k _ => measurable_const.indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, mul_comm]
  congr 2; ring

lemma stepf_eq (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : t ∈ Ico 0 T) :
    stepf T f N t = f (T * ⌊t * N / T⌋₊ / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌊t * N / T⌋₊ < N := by
    rw [Nat.floor_lt (by have := ht.1; positivity), div_lt_iff₀ hT]
    nlinarith [ht.2]
  unfold stepf
  rw [Finset.sum_eq_single ⌊t * N / T⌋₊]
  · rw [indicator_of_mem ((floor_cell T hT N hN t ht.1 _).2 rfl)]
  · intro k _ hne
    rw [indicator_of_notMem]
    intro hm
    exact hne ((floor_cell T hT N hN t ht.1 k).1 hm).symm
  · intro h; exact absurd (Finset.mem_range.2 hk) h

lemma stepf_tendsto (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞) (t : ℝ) (ht : t ∈ Ico 0 T)
    (hc : ContinuousWithinAt f (Iic t) t) :
    Tendsto (fun N => stepf T f N t) atTop (𝓝 (f t)) := by
  have hs : Tendsto (fun N : ℕ => T * ⌊t * N / T⌋₊ / N) atTop (𝓝[≤] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hup : ∀ N : ℕ, 0 < N → T * ⌊t * N / T⌋₊ / N ≤ t := fun N hN => by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        rw [div_le_iff₀ hNr]
        have := Nat.floor_le (show 0 ≤ t * N / T by have := ht.1; positivity)
        rw [le_div_iff₀ hT] at this; linarith
      have hlo : ∀ N : ℕ, 0 < N → t - T / N ≤ T * ⌊t * N / T⌋₊ / N := fun N hN => by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have := Nat.lt_floor_add_one (t * N / T)
        rw [div_lt_iff₀ hT] at this
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNr]; nlinarith
      have h1 : Tendsto (fun N : ℕ => t - T / N) atTop (𝓝 t) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat T)
        simpa using (tendsto_const_nhds (x := t)).sub this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with N hN using hlo N hN
      · filter_upwards [eventually_gt_atTop 0] with N hN using hup N hN
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      show T * ⌊t * N / T⌋₊ / N ≤ t
      rw [div_le_iff₀ hNr]
      have := Nat.floor_le (show 0 ≤ t * N / T by have := ht.1; positivity)
      rw [le_div_iff₀ hT] at this; linarith
  have := hc.tendsto.comp hs
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (stepf_eq T hT f N hN t ht).symm

lemma riemann_fatou (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ≥0∞)
    (hf : ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt f (Iic t) t) :
    ∫⁻ t in Ico 0 T, f t ≤
      liminf (fun N : ℕ => ∑ k ∈ Finset.range N, ENNReal.ofReal (T / N) * f (T * k / N)) atTop := by
  have h1 : ∫⁻ t in Ico 0 T, f t ≤ ∫⁻ t in Ico 0 T, liminf (fun N => stepf T f N t) atTop := by
    refine lintegral_mono_ae ?_
    have hm : ∀ᵐ t ∂(volume.restrict (Ico 0 T)), t ∈ Ico 0 T := ae_restrict_mem measurableSet_Ico
    filter_upwards [hf, hm] with t ht htm
    exact le_of_eq (stepf_tendsto T hT f t htm ht).liminf_eq.symm
  refine h1.trans ((lintegral_liminf_le' fun N => (stepf_meas T f N).aemeasurable).trans ?_)
  refine liminf_le_liminf (Eventually.of_forall fun N => ?_)
  rw [← stepf_lintegral T hT.le f N]
  exact setLIntegral_le_lintegral _ _

lemma rc_left_countable (e : ℝ → Fin 2)
    (hrc : ∀ t, ∃ r : ℝ, 0 < r ∧ ∀ s, t ≤ s → s < t + r → e s = e t) :
    {t | ¬ ∃ r : ℝ, 0 < r ∧ ∀ s, t - r < s → s ≤ t → e s = e t}.Countable := by
  choose r hr0 hr using hrc
  have hq : ∀ t : ℝ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + r t := fun t => exists_rat_btwn (lt_add_of_pos_right t (hr0 t))
  choose q hq1 hq2 using hq
  refine Set.MapsTo.countable_of_injOn (f := q) (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply ht'
    refine ⟨t' - t, by linarith, fun s hs1 hs2 => ?_⟩
    have h1 : t' < t + r t := by have := hq1 t'; rw [← heq] at this; linarith [hq2 t]
    rw [hr t s (by linarith) (by linarith), hr t t' hlt.le h1]
  · apply ht
    refine ⟨t - t', by linarith, fun s hs1 hs2 => ?_⟩
    have h1 : t < t' + r t' := by have := hq1 t; rw [heq] at this; linarith [hq2 t']
    rw [hr t' s (by linarith) (by linarith), hr t' t hlt.le h1]

end RIE

section RIE2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma eps_rc_real (hR : Reg S) (ω : Ω) : ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧
    ∀ s, t ≤ s → s < t + r → S.ε s.toNNReal ω = S.ε t.toNNReal ω := by
  intro t
  by_cases ht : t < 0
  · refine ⟨-t, by linarith, fun s hs1 hs2 => ?_⟩
    have : s < 0 := by linarith
    rw [Real.toNNReal_of_nonpos this.le, Real.toNNReal_of_nonpos ht.le]
  · push Not at ht
    obtain ⟨h, hh0, hh⟩ := hR.rc ω t.toNNReal
    refine ⟨h, by exact_mod_cast hh0, fun s hs1 hs2 => hh _ (Real.toNNReal_le_toNNReal hs1) ?_⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith), NNReal.coe_add,
      Real.coe_toNNReal _ ht]
    exact hs2

lemma X_cwa (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (x : ℝ) (ω : Ω) (t : ℝ)
    (hJ : ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t) :
    ContinuousWithinAt (fun s : ℝ => X m S x I s.toNNReal ω) (Iic t) t := by
  have hJ' : ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (Iic t) t := by
    rw [univ_inter] at hJ
    rw [← Iio_insert]; exact hJ.insert
  unfold X
  have h1 : Continuous fun s : ℝ => ((s.toNNReal : ℝ≥0) : ℝ) := continuous_real_toNNReal.subtype_val
  have h2 := (sigSqInt_cont m hR ω).comp continuous_real_toNNReal
  have h3 := (hR.Mcont ω).comp continuous_real_toNNReal
  refine continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt ?_)
  refine ((((continuous_const.mul h1).add (h2.div_const 2)).neg.add h3).continuousWithinAt).add hJ'

lemma f_cwa (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (x : ℝ) (c : Fin 2 → ℝ) (ω : Ω) (t : ℝ)
    (hD : ∃ r : ℝ, 0 < r ∧ ∀ s, t - r < s → s ≤ t → S.ε s.toNNReal ω = S.ε t.toNNReal ω)
    (hJ : ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t) :
    ContinuousWithinAt (fun s : ℝ => ENNReal.ofReal (Real.exp (-m.ρ * s) * c (S.ε s.toNNReal ω) *
      X m S x I s.toNNReal ω)) (Iic t) t := by
  obtain ⟨r, hr0, hr⟩ := hD
  have hc : ContinuousWithinAt (fun s : ℝ => c (S.ε s.toNNReal ω)) (Iic t) t := by
    refine (continuousWithinAt_const (b := c (S.ε t.toNNReal ω))).congr_of_eventuallyEq ?_ rfl
    have : Ioc (t - r) t ∈ 𝓝[≤] t := Ioc_mem_nhdsLE (by linarith)
    filter_upwards [this] with s hs
    rw [hr s hs.1 hs.2]
  refine ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ?_
  exact (((by fun_prop : Continuous fun s : ℝ => Real.exp (-m.ρ * s)).continuousWithinAt).mul hc).mul
    (X_cwa m hR x ω t hJ)

lemma path_ae (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (c : Fin 2 → ℝ)
    (ω : Ω) (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 T)), ContinuousWithinAt (fun s : ℝ => ENNReal.ofReal
      (Real.exp (-m.ρ * s) * c (S.ε s.toNNReal ω) * X m S x I s.toNNReal ω)) (Iic t) t := by
  have hDc := rc_left_countable (fun s : ℝ => S.ε s.toNNReal ω) (eps_rc_real hR ω)
  have hmono : MonotoneOn (fun s : ℝ => I s.toNNReal ω) univ := fun a _ b _ hab =>
    hI.2.2.1 ω (Real.toNNReal_le_toNNReal hab)
  have hJc := hmono.countable_not_continuousWithinAt_Iio
  have hbad : ∀ᵐ t ∂volume, t ∉ ({t | ¬ ∃ r : ℝ, 0 < r ∧ ∀ s, t - r < s → s ≤ t →
      S.ε s.toNNReal ω = S.ε t.toNNReal ω} ∪
      {t ∈ univ | ¬ContinuousWithinAt (fun s : ℝ => I s.toNNReal ω) (univ ∩ Iio t) t}) :=
    (hDc.union hJc).measure_zero volume |> measure_eq_zero_iff_ae_notMem.1
  filter_upwards [ae_restrict_of_ae hbad] with t ht
  simp only [mem_union, mem_ofPred_eq, mem_univ, true_and, not_or, not_not] at ht
  exact f_cwa m hR x c ω t ht.1 ht.2

lemma eta_fatou (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ)
    (c : Fin 2 → ℝ) (V : Ω → ℝ) (hVm : Measurable V) (T : ℝ) (hT : 0 < T) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
      c (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω)) ∂P ≤
    liminf (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        c (S.ε (T * k / N).toNNReal ω) * X m S x I (T * k / N).toNNReal ω) ∂P) atTop := by
  have hR := reg_of m P S hS
  have hIa : ∀ t, Measurable[S.ℱ t] (I t) := hI.1
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hIa t).mono (S.ℱ.le t) le_rfl
  have hεm : ∀ t, Measurable (S.ε t) := fun t => (hR.adapt t).mono (S.ℱ.le t) le_rfl
  calc ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        c (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (V ω) * liminf (fun N : ℕ => ∑ k ∈ Finset.range N,
          ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
            c (S.ε (T * k / N).toNNReal ω) * X m S x I (T * k / N).toNNReal ω)) atTop ∂P := by
        refine lintegral_mono fun ω => ?_
        gcongr
        exact riemann_fatou T hT _ (path_ae m hR hI x c ω T)
    _ = ∫⁻ ω, liminf (fun N : ℕ => ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
          ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
            c (S.ε (T * k / N).toNNReal ω) * X m S x I (T * k / N).toNNReal ω)) atTop ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        refine lintegral_liminf_le' fun N => Measurable.aemeasurable ?_
        refine hVm.ennreal_ofReal.mul (Finset.measurable_sum _ fun k _ => ?_)
        have h1 : Measurable fun ω => c (S.ε (T * k / N).toNNReal ω) :=
          (Measurable.of_discrete (f := c)).comp (hεm _)
        exact measurable_const.mul (((measurable_const.mul h1).mul (hXm _)).ennreal_ofReal)

end RIE2


section XR

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma X_jmeas (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) :
    Measurable (fun p : ℝ × Ω => X m S x I p.1.toNNReal p.2) := by
  have hY : Measurable (fun p : ℝ × Ω => Y m S x p.1.toNNReal p.2) :=
    (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hIm : Measurable (fun p : ℝ × Ω => I p.1.toNNReal p.2) :=
    ctrl_meas I (fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl) hI.2.2.2
  have : (fun p : ℝ × Ω => X m S x I p.1.toNNReal p.2) =
      fun p => Y m S x p.1.toNNReal p.2 * Real.exp (I p.1.toNNReal p.2) := by
    funext p; exact X_eq m x I _ _
  rw [this]; exact hY.mul (Real.measurable_exp.comp hIm)

lemma xr_pt (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsControl S I) (x : ℝ) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (h s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hth : t ≤ s + h) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * s) * X m S x I s.toNNReal ω ^ 2) ∂P
      ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * h)) *
        ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) ∂P := by
  have ht : 0 ≤ t := hs.trans hst
  have key := x2_comp m hS x I hI.1 hI.2.2.1 s.toNNReal (t - s).toNNReal V
    ((hVm.mono (S.ℱ.mono (zero_le)) le_rfl)) hV0
  have hsum : s.toNNReal + (t - s).toNNReal = t.toNNReal := by
    rw [← Real.toNNReal_add hs (by linarith)]; congr 1; ring
  rw [hsum] at key
  have e1 : ∀ (r : ℝ) (u : ℝ≥0) , (fun ω => ENNReal.ofReal (V ω) *
      ENNReal.ofReal (Real.exp (-m.ρ * r) * X m S x I u ω ^ 2)) =
      fun ω => ENNReal.ofReal (Real.exp (-m.ρ * r)) * ENNReal.ofReal (V ω * X m S x I u ω ^ 2) := by
    intro r u; funext ω
    rw [← ENNReal.ofReal_mul (hV0 ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
  rw [e1, e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (Real.exp (-m.ρ * s)) * ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s.toNNReal ω ^ 2) ∂P
      ≤ ENNReal.ofReal (Real.exp (-m.ρ * s)) * (ENNReal.ofReal (Real.exp (2 * (m.δ * ((t - s).toNNReal : ℝ)))) *
          ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I t.toNNReal ω ^ 2) ∂P) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-m.ρ * s) * Real.exp (2 * (m.δ * ((t - s).toNNReal : ℝ)))) *
          ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I t.toNNReal ω ^ 2) ∂P := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * h) * Real.exp (-m.ρ * t)) *
          ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I t.toNNReal ω ^ 2) ∂P := by
        gcongr ENNReal.ofReal ?_ * _
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.coe_toNNReal _ (by linarith)]
        nlinarith
    _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

lemma x2_riemann_up (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsControl S I) (x : ℝ) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V) (hV0 : ∀ ω, 0 ≤ V ω)
    (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        X m S x I (T * k / N).toNNReal ω ^ 2) ∂P ≤
    ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * (T / N))) *
      ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2)) ∂P := by
  have hR := reg_of m P S hS
  haveI := hS.1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hVm' : Measurable V := hVm.mono (S.ℱ.le 0) le_rfl
  have hXj := X_jmeas m hR hI x
  set f : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (V ω) *
    ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) ∂P with hf
  have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (V p.2) *
      ENNReal.ofReal (Real.exp (-m.ρ * p.1) * X m S x I p.1.toNNReal p.2 ^ 2)) := by
    refine (hVm'.comp measurable_snd).ennreal_ofReal.mul ?_
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (hXj.pow_const 2)).ennreal_ofReal
  have lhs : ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        X m S x I (T * k / N).toNNReal ω ^ 2) ∂P = ∫⁻ t, stepf T f N t := by
    rw [stepf_lintegral T hT.le f N]
    simp_rw [Finset.mul_sum]
    rw [lintegral_finsetSum (f := fun (k : ℕ) ω => ENNReal.ofReal (V ω) * (ENNReal.ofReal (T / N) *
        ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) * X m S x I (T * k / N).toNNReal ω ^ 2)))
      _ fun k _ => (hVm'.ennreal_ofReal.mul (measurable_const.mul
      ((measurable_const.mul ((X_adapt m hS x I hI.1 _).mono (S.ℱ.le _) le_rfl |>.pow_const 2)
        ).ennreal_ofReal)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω; ring
  have supp : Function.support (stepf T f N) ⊆ Ico 0 T := by
    intro t ht
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hm : t ∈ Ico (T * k / N) (T * (k + 1) / N) := by
      by_contra hc; exact hne (indicator_of_notMem hc _)
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    constructor
    · exact le_trans (by positivity) hm.1
    · refine lt_of_lt_of_le hm.2 ?_
      rw [div_le_iff₀ hNr]; nlinarith
  rw [lhs, ← setLIntegral_eq_of_support_subset supp]
  calc ∫⁻ t in Ico 0 T, stepf T f N t
      ≤ ∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * (T / N))) * f t := by
        refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
        rw [stepf_eq T hT f N hN t ht]
        set k := ⌊t * N / T⌋₊
        have hc := (floor_cell T hT N hN t ht.1 k).2 rfl
        refine xr_pt m hS hδ hρ hI x V hVm hV0 (T / N) _ t (by positivity) hc.1 ?_
        have := hc.2; rw [show T * (k + 1) / N = T * k / N + T / N by ring] at this
        exact this.le
    _ = ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * (T / N))) * ∫⁻ t in Ico 0 T, f t := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_right' hG
    _ = _ := by
        congr 1
        rw [hf, lintegral_lintegral_swap hG.aemeasurable]
        refine lintegral_congr fun ω => ?_
        rw [lintegral_const_mul]
        exact (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          ((hXj.comp (measurable_id.prodMk measurable_const)).pow_const 2)).ennreal_ofReal)

end XR
section TL

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma tl_ptw (V Xs Xt n : ℝ) (hV : 0 ≤ V) (hXt : 0 ≤ Xt) (hn : 0 < n) :
    V * (if n < Xs then 1 else 0) * Xt ^ 2 ≤
      V * (if n / 2 < Xt then Xt ^ 2 else 0) + (V * (if n < Xs then 1 else 0) * Xs ^ 2) / 4 := by
  by_cases h1 : n < Xs
  · simp only [h1, if_true, mul_one]
    by_cases h2 : n / 2 < Xt
    · simp only [h2, if_true]; nlinarith [sq_nonneg Xs]
    · simp only [h2, if_false, mul_zero, zero_add]
      push Not at h2
      have : Xt ^ 2 ≤ Xs ^ 2 / 4 := by nlinarith
      nlinarith
  · simp only [h1, if_false, mul_zero, zero_mul, zero_div, add_zero]
    split_ifs <;> nlinarith [sq_nonneg Xt]

lemma ennreal_half (A B : ℝ≥0∞) (hA : A ≠ ⊤) (h : A ≤ 2 * (B + A / 4)) : A ≤ 4 * B := by
  have h2 : A / 2 + A / 2 ≤ 2 * B + A / 2 := by
    rw [ENNReal.add_halves]
    calc A ≤ 2 * (B + A / 4) := h
      _ = 2 * B + A / 2 := by
        rw [mul_add]; congr 1
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h3 : A / 2 ≤ 2 * B := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hA (by norm_num))).1 h2
  calc A = 2 * (A / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    _ ≤ 2 * (2 * B) := by gcongr
    _ = 4 * B := by rw [← mul_assoc]; norm_num

lemma tl_pt (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V)
    (hV0 : ∀ ω, 0 ≤ V ω) (hfin : ∀ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≠ ⊤)
    (n : ℝ) (hn : 0 < n) (h s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hth : t ≤ s + h)
    (h2 : Real.exp (2 * m.δ * h) ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * s) *
        (if n < X m S x I s.toNNReal ω then X m S x I s.toNNReal ω ^ 2 else 0)) ∂P
      ≤ ENNReal.ofReal (4 * Real.exp (m.ρ * h)) *
        ∫⁻ ω, ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * t) *
          (if n / 2 < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0)) ∂P := by
  have ht : 0 ≤ t := hs.trans hst
  have hX0 : ∀ u ω, 0 ≤ X m S x I u ω := fun u ω => by unfold X; positivity
  set W : Ω → ℝ := fun ω => V ω * (if n < X m S x I s.toNNReal ω then 1 else 0) with hW
  have hXs := X_adapt m hS x I hI.1 s.toNNReal
  have hWm : Measurable[S.ℱ s.toNNReal] W := by
    refine (hVm.mono (S.ℱ.mono zero_le) le_rfl).mul ?_
    exact Measurable.ite (measurableSet_lt measurable_const hXs) measurable_const measurable_const
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => mul_nonneg (hV0 ω) (by split_ifs <;> norm_num)
  have key := x2_comp m hS x I hI.1 hI.2.2.1 s.toNNReal (t - s).toNNReal W hWm hW0
  have hsum : s.toNNReal + (t - s).toNNReal = t.toNNReal := by
    rw [← Real.toNNReal_add hs (by linarith)]; congr 1; ring
  rw [hsum] at key
  set A := ∫⁻ ω, ENNReal.ofReal (W ω * X m S x I s.toNNReal ω ^ 2) ∂P with hA
  set B := ∫⁻ ω, ENNReal.ofReal (V ω * (if n / 2 < X m S x I t.toNNReal ω then
    X m S x I t.toNNReal ω ^ 2 else 0)) ∂P with hB
  have hAfin : A ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hfin s.toNNReal) (lintegral_mono fun ω => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have := hV0 ω
    simp only [hW]; split_ifs <;> nlinarith [sq_nonneg (X m S x I s.toNNReal ω)]
  have hstep : ∫⁻ ω, ENNReal.ofReal (W ω * X m S x I t.toNNReal ω ^ 2) ∂P ≤ B + A / 4 := by
    rw [hA, hB, ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (by norm_num), ← lintegral_add_left']
    · refine lintegral_mono fun ω => ?_
      rw [show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add]
      · refine ENNReal.ofReal_le_ofReal ?_
        have := tl_ptw (V ω) (X m S x I s.toNNReal ω) (X m S x I t.toNNReal ω) n (hV0 ω)
          (hX0 _ _) hn
        simp only [hW]; linarith
      · have := hV0 ω; split_ifs <;> nlinarith [sq_nonneg (X m S x I t.toNNReal ω)]
      · have := hW0 ω; positivity
    · refine ENNReal.measurable_ofReal.comp ?_ |>.aemeasurable
      refine (hVm.mono (S.ℱ.le 0) le_rfl).mul ?_
      have hXt := (X_adapt m hS x I hI.1 t.toNNReal).mono (S.ℱ.le _) le_rfl
      exact Measurable.ite (measurableSet_lt measurable_const hXt) (hXt.pow_const 2) measurable_const
  have hc2 : ENNReal.ofReal (Real.exp (2 * (m.δ * ((t - s).toNNReal : ℝ)))) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_) h2)
    rw [Real.coe_toNNReal _ (by linarith)]; nlinarith
  have hA4 : A ≤ 4 * B := ennreal_half A B hAfin (le_trans key (by gcongr))
  -- discount factors
  have e1 : ∀ (r : ℝ) (f : Ω → ℝ), (fun ω => ENNReal.ofReal (V ω) * ENNReal.ofReal (Real.exp (-m.ρ * r) * f ω)) =
      fun ω => ENNReal.ofReal (Real.exp (-m.ρ * r)) * ENNReal.ofReal (V ω * f ω) := by
    intro r f; funext ω
    rw [← ENNReal.ofReal_mul (hV0 ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
  rw [e1 s (fun ω => if n < X m S x I s.toNNReal ω then X m S x I s.toNNReal ω ^ 2 else 0),
    e1 t (fun ω => if n / 2 < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hAeq : ∫⁻ ω, ENNReal.ofReal (V ω * (if n < X m S x I s.toNNReal ω then
      X m S x I s.toNNReal ω ^ 2 else 0)) ∂P = A := by
    rw [hA]; congr 1; funext ω; congr 1; simp only [hW]; split_ifs <;> ring
  rw [hAeq, ← hB]
  calc ENNReal.ofReal (Real.exp (-m.ρ * s)) * A ≤ ENNReal.ofReal (Real.exp (-m.ρ * s)) * (4 * B) := by
        gcongr
    _ = ENNReal.ofReal (4 * Real.exp (-m.ρ * s)) * B := by
        rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc, mul_comm (ENNReal.ofReal 4)]; norm_num
    _ ≤ ENNReal.ofReal (4 * Real.exp (m.ρ * h) * Real.exp (-m.ρ * t)) * B := by
        gcongr ENNReal.ofReal ?_ * _
        rw [mul_assoc]; gcongr
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]


lemma tail_riemann_up (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V)
    (hV0 : ∀ ω, 0 ≤ V ω) (hfin : ∀ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≠ ⊤)
    (n : ℝ) (hn : 0 < n) (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (h2 : Real.exp (2 * m.δ * (T / N)) ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        (if n < X m S x I (T * k / N).toNNReal ω then X m S x I (T * k / N).toNNReal ω ^ 2 else 0)) ∂P ≤
    ENNReal.ofReal (4 * Real.exp (m.ρ * (T / N))) *
      ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if n / 2 < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P := by
  have hR := reg_of m P S hS
  have := hS.1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hVm' : Measurable V := hVm.mono (S.ℱ.le 0) le_rfl
  have hXj := X_jmeas m hR hI x
  have hXm : ∀ u, Measurable (X m S x I u) := fun u =>
    (X_adapt m hS x I hI.1 u).mono (S.ℱ.le u) le_rfl
  set f : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (V ω) *
    ENNReal.ofReal (Real.exp (-m.ρ * t) *
      (if n < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0)) ∂P with hf
  set g : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (V ω) *
    ENNReal.ofReal (Real.exp (-m.ρ * t) *
      (if n / 2 < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0)) ∂P with hg
  have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (V p.2) *
      ENNReal.ofReal (Real.exp (-m.ρ * p.1) *
        (if n / 2 < X m S x I p.1.toNNReal p.2 then X m S x I p.1.toNNReal p.2 ^ 2 else 0))) := by
    refine (hVm'.comp measurable_snd).ennreal_ofReal.mul ?_
    refine ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul ?_).ennreal_ofReal
    exact Measurable.ite (measurableSet_lt measurable_const hXj) (hXj.pow_const 2) measurable_const
  have lhs : ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        (if n < X m S x I (T * k / N).toNNReal ω then X m S x I (T * k / N).toNNReal ω ^ 2 else 0)) ∂P
      = ∫⁻ t, stepf T f N t := by
    rw [stepf_lintegral T hT.le f N]
    simp_rw [Finset.mul_sum]
    rw [lintegral_finsetSum (f := fun (k : ℕ) ω => ENNReal.ofReal (V ω) * (ENNReal.ofReal (T / N) *
        ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
          (if n < X m S x I (T * k / N).toNNReal ω then X m S x I (T * k / N).toNNReal ω ^ 2 else 0))))
      _ fun k _ => hVm'.ennreal_ofReal.mul (measurable_const.mul
      ((measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const (hXm _))
        ((hXm _).pow_const 2) measurable_const)).ennreal_ofReal))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext ω; ring
  have supp : Function.support (stepf T f N) ⊆ Ico 0 T := by
    intro t ht
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hm : t ∈ Ico (T * k / N) (T * (k + 1) / N) := by
      by_contra hc; exact hne (indicator_of_notMem hc _)
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    constructor
    · exact le_trans (by positivity) hm.1
    · refine lt_of_lt_of_le hm.2 ?_
      rw [div_le_iff₀ hNr]; nlinarith
  rw [lhs, ← setLIntegral_eq_of_support_subset supp]
  calc ∫⁻ t in Ico 0 T, stepf T f N t
      ≤ ∫⁻ t in Ico 0 T, ENNReal.ofReal (4 * Real.exp (m.ρ * (T / N))) * g t := by
        refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
        rw [stepf_eq T hT f N hN t ht]
        set k := ⌊t * N / T⌋₊
        have hc := (floor_cell T hT N hN t ht.1 k).2 rfl
        refine tl_pt m hS hδ hρ hI x hx V hVm hV0 hfin n hn (T / N) _ t (by positivity) hc.1 ?_ h2
        have := hc.2; rw [show T * (k + 1) / N = T * k / N + T / N by ring] at this
        exact this.le
    _ = ENNReal.ofReal (4 * Real.exp (m.ρ * (T / N))) * ∫⁻ t in Ico 0 T, g t := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_right' hG
    _ = _ := by
        congr 1
        rw [hg, lintegral_lintegral_swap hG.aemeasurable]
        refine lintegral_congr fun ω => ?_
        rw [lintegral_const_mul]
        have h1 := hXj.comp (measurable_id.prodMk (measurable_const (a := ω)))
        exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (Measurable.ite (measurableSet_lt measurable_const h1) (h1.pow_const 2)
            measurable_const)).ennreal_ofReal

end TL
section VD

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma w_up {w : ℝ → Fin 2 → ℝ} (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (j : Fin 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : w b j - w a j ≤ m.κ * (b - a) := by
  have hc : ContinuousOn (fun y => w y j) (Ici a) :=
    (hw_smooth j).continuousOn.mono (Ici_subset_Ici.2 ha.le)
  have hd : DifferentiableOn ℝ (fun y => w y j) (interior (Ici a)) := by
    rw [interior_Ici]
    intro y hy
    have hy0 : 0 < y := lt_trans ha hy
    exact (((hw_smooth j).contDiffAt (Ici_mem_nhds hy0)).differentiableAt
      (by norm_num)).differentiableWithinAt
  refine (convex_Ici a).image_sub_le_mul_sub_of_deriv_le hc hd ?_ a (mem_Ici.2 le_rfl) b hab hab
  intro y hy; rw [interior_Ici] at hy; exact hw_deriv j y (lt_trans ha hy)

lemma X_step (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (s h : ℝ≥0) (ω : Ω) :
    X m S x I (s + h) ω - X m S x I s ω * (Y m S 1 (s + h) ω / Y m S 1 s ω) =
      Y m S x (s + h) ω * (Real.exp (I (s + h) ω) - Real.exp (I s ω)) := by
  simp only [X, Y, one_mul, Real.exp_add]
  field_simp

lemma X_pos' (x : ℝ) (hx : 0 < x) (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 < X m S x I t ω := by
  unfold X; positivity

lemma X_zero (hS : IsSetting m P S) (x : ℝ) (I : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    X m S x I 0 ω = x * Real.exp (I 0 ω) := by
  unfold X; rw [sig_zero, hS.2.2.2.2.2.2.2.2.2 ω]; simp

lemma ind_meas (hR : Reg S) (i : Fin 2) :
    Measurable[S.ℱ 0] (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) :=
  (Measurable.of_discrete (f := fun j : Fin 2 => if j = i then (1 : ℝ) else 0)).comp (hR.adapt 0)

lemma ind_nn (i : Fin 2) (ω : Ω) : 0 ≤ (if S.ε 0 ω = i then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

lemma ind_le (i : Fin 2) (ω : Ω) : (if S.ε 0 ω = i then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma int_X1 [IsProbabilityMeasure P] (i : Fin 2) (f : Ω → ℝ) (hf : Measurable f)
    (h2 : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω ^ 2) P)
    (hR : Reg S) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h2)
    (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul hf).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  have h0 := ind_nn (S := S) i ω; have h1 := ind_le (S := S) i ω
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have : |f ω| ≤ 1 + f ω ^ 2 := by nlinarith [abs_nonneg (f ω), sq_abs (f ω)]
  by_cases hi : S.ε 0 ω = i <;> simp only [hi, if_true, if_false] <;> nlinarith [abs_nonneg (f ω)]

lemma int_w [IsProbabilityMeasure P] (i : Fin 2) (w : ℝ → Fin 2 → ℝ)
    (hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0)) (K : ℝ) (hK : 0 < K)
    (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (e : Ω → Fin 2) (he : Measurable e) (a : ℝ)
    (h2 : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω ^ 2) P) (hR : Reg S) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * (a * w (f ω) (e ω))) P := by
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add h2).const_mul (|a| * K))
    (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul
      (measurable_const.mul (wcomp_meas w hwc hf hf0 he))).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  have h0 := ind_nn (S := S) i ω; have h1 := ind_le (S := S) i ω
  have hw := hwK (e ω) (f ω) (hf0 ω)
  rw [abs_of_nonneg (hf0 ω)] at hw
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
  have ha := abs_nonneg a
  have hb := abs_nonneg (w (f ω) (e ω))
  calc (if S.ε 0 ω = i then (1 : ℝ) else 0) * (|a| * |w (f ω) (e ω)|)
      ≤ (if S.ε 0 ω = i then (1 : ℝ) else 0) * (|a| * (K * (1 + f ω ^ 2))) := by gcongr
    _ ≤ |a| * K * (1 + (if S.ε 0 ω = i then (1 : ℝ) else 0) * f ω ^ 2) := by
        have : 0 ≤ |a| * K := by positivity
        nlinarith [sq_nonneg (f ω)]


lemma vd_step (hS : IsSetting m P S) (hρ : 0 ≤ m.ρ) {w : ℝ → Fin 2 → ℝ}
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (K : ℝ) (hK : 0 < K) (hwK : ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s h : ℝ≥0)
    (hD : Integrable (fun ω => (Real.exp (-m.ρ * (s : ℝ)) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
      (Real.exp (-(m.ρ * h)) * w (X m S x I s ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω)
        - w (X m S x I s ω) (S.ε s ω))) P) :
    ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) * w (X m S x I (s + h) ω) (S.ε (s + h) ω)) ∂P ≤
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * (s : ℝ)) * w (X m S x I s ω) (S.ε s ω)) ∂P
      + ∫ ω, (Real.exp (-m.ρ * (s : ℝ)) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
      (Real.exp (-(m.ρ * h)) * w (X m S x I s ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω)
        - w (X m S x I s ω) (S.ε s ω)) ∂P
      + m.κ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) * Y m S x (s + h) ω *
          (Real.exp (I (s + h) ω) - Real.exp (I s ω))) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  have hwc : ∀ j, ContinuousOn (fun y => w y j) (Ici 0) := fun j => (hw_smooth j).continuousOn
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hI.1 t).mono (S.ℱ.le t) le_rfl
  have hεm : ∀ t, Measurable (S.ε t) := fun t => (hR.adapt t).mono (S.ℱ.le t) le_rfl
  have hXp := X_pos' m (S := S) x hx I
  have i1 := int_w i w hwc K hK hwK _ (hXm (s + h)) (fun ω => (hXp _ ω).le) _ (hεm (s + h))
    (Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ))) (hX2 (s + h)) hR
  have i2 := int_w i w hwc K hK hwK _ (hXm s) (fun ω => (hXp _ ω).le) _ (hεm s)
    (Real.exp (-m.ρ * (s : ℝ))) (hX2 s) hR
  have hYm : Measurable (Y m S x (s + h)) :=
    (Y_meas m hR x).comp (f := fun ω => (s + h, ω)) (measurable_const.prodMk measurable_id)
  have i3 : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) * Y m S x (s + h) ω *
          (Real.exp (I (s + h) ω) - Real.exp (I s ω)))) P := by
    have hIm : ∀ t, Measurable (I t) := fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl
    refine Integrable.mono' (int_X1 i _ (hXm (s + h)) (hX2 (s + h)) hR)
      (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul ((measurable_const.mul hYm).mul
        ((hIm _).exp.sub (hIm _).exp))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    have h0 := ind_nn (S := S) i ω
    have hY := Y_pos m (S := S) x hx (s + h) ω
    have hmono : Real.exp (I s ω) ≤ Real.exp (I (s + h) ω) :=
      Real.exp_le_exp.2 (hI.2.2.1 ω (le_add_of_nonneg_right zero_le))
    have he1 : Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [NNReal.coe_nonneg (s + h)]
    have he0 := Real.exp_pos (-m.ρ * ((s + h : ℝ≥0) : ℝ))
    have hI0 := Real.exp_pos (I s ω)
    have hXe : X m S x I (s + h) ω = Y m S x (s + h) ω * Real.exp (I (s + h) ω) := X_eq m x I _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have : 0 ≤ Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) * Y m S x (s + h) ω *
          (Real.exp (I (s + h) ω) - Real.exp (I s ω)) := by
        apply mul_nonneg (by positivity); linarith
      positivity), hXe]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have hd : 0 ≤ Real.exp (I (s + h) ω) - Real.exp (I s ω) := by linarith
    have hYd : 0 ≤ Y m S x (s + h) ω * (Real.exp (I (s + h) ω) - Real.exp (I s ω)) := by positivity
    calc Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) * Y m S x (s + h) ω *
          (Real.exp (I (s + h) ω) - Real.exp (I s ω))
        = Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) * (Y m S x (s + h) ω *
          (Real.exp (I (s + h) ω) - Real.exp (I s ω))) := by ring
      _ ≤ 1 * (Y m S x (s + h) ω * (Real.exp (I (s + h) ω) - Real.exp (I s ω))) :=
          mul_le_mul_of_nonneg_right he1 hYd
      _ ≤ _ := by nlinarith
  refine le_trans (integral_mono i1 (i2.add (hD.add (i3.const_mul m.κ))) fun ω => ?_) (le_of_eq ?_)
  swap
  · rw [integral_add' i2 (hD.add (i3.const_mul m.κ)), integral_add' hD (i3.const_mul m.κ),
      integral_const_mul]; ring
  simp only [Pi.add_apply]
  have h0 := ind_nn (S := S) i ω
  have hZ := hXp s ω
  have hRp : 0 < Y m S 1 (s + h) ω / Y m S 1 s ω :=
    div_pos (Y_pos m 1 one_pos _ ω) (Y_pos m 1 one_pos _ ω)
  have hZt : 0 < X m S x I s ω * (Y m S 1 (s + h) ω / Y m S 1 s ω) := mul_pos hZ hRp
  have hstep := X_step m (S := S) x I s h ω
  have hmono : Real.exp (I s ω) ≤ Real.exp (I (s + h) ω) :=
    Real.exp_le_exp.2 (hI.2.2.1 ω (le_add_of_nonneg_right zero_le))
  have hY := Y_pos m (S := S) x hx (s + h) ω
  have hle : X m S x I s ω * (Y m S 1 (s + h) ω / Y m S 1 s ω) ≤ X m S x I (s + h) ω := by
    nlinarith
  have hwu := w_up m hw_smooth hw_deriv (S.ε (s + h) ω) hZt hle
  have hexp : Real.exp (-m.ρ * ((s + h : ℝ≥0) : ℝ)) =
      Real.exp (-m.ρ * (s : ℝ)) * Real.exp (-(m.ρ * h)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  have hE := Real.exp_pos (-m.ρ * (s : ℝ))
  have hE2 := Real.exp_pos (-(m.ρ * h))
  have hk : 0 ≤ (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * (s : ℝ)) *
      Real.exp (-(m.ρ * h))) := by positivity
  have key : (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * (s : ℝ)) *
      Real.exp (-(m.ρ * h))) * (w (X m S x I (s + h) ω) (S.ε (s + h) ω) -
        w (X m S x I s ω * (Y m S 1 (s + h) ω / Y m S 1 s ω)) (S.ε (s + h) ω)) ≤
      (if S.ε 0 ω = i then (1 : ℝ) else 0) * (Real.exp (-m.ρ * (s : ℝ)) *
      Real.exp (-(m.ρ * h))) * (m.κ * (Y m S x (s + h) ω * (Real.exp (I (s + h) ω) -
        Real.exp (I s ω)))) := by
    rw [← hstep]; exact mul_le_mul_of_nonneg_left hwu hk
  nlinarith [key]

end VD
section FIN1

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ind_eq_indicator (i : Fin 2) :
    (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) = (S.ε 0 ⁻¹' {i}).indicator 1 := by
  funext ω; simp [Set.indicator]

lemma ind_int_eq' (hR : Reg S) (i : Fin 2) :
    ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) ∂P = (P (S.ε 0 ⁻¹' {i})).toReal := by
  rw [ind_eq_indicator, integral_indicator_one (((hR.adapt 0).mono (S.ℱ.le 0) le_rfl)
    (measurableSet_singleton i)), measureReal_def]

lemma lint_cond (hS : IsSetting m P S) (i : Fin 2) (g : Ω → ℝ≥0∞) :
    ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * g ω ∂P =
      P (S.ε 0 ⁻¹' {i}) * ∫⁻ ω, g ω ∂(Pcond P S i) := by
  have hR := reg_of m P S hS
  have := hS.1
  have hB : MeasurableSet (S.ε 0 ⁻¹' {i}) :=
    ((hR.adapt 0).mono (S.ℱ.le 0) le_rfl) (measurableSet_singleton i)
  have h0 : P (S.ε 0 ⁻¹' {i}) ≠ 0 := (hS.2.2.2.2.1 i).ne'
  have htop : P (S.ε 0 ⁻¹' {i}) ≠ ⊤ := measure_ne_top _ _
  unfold Pcond
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul, ← lintegral_indicator hB]
  congr 1; funext ω
  by_cases hi : S.ε 0 ω = i
  · simp [hi, Set.indicator]
  · simp [hi, Set.indicator]

lemma int_cond (hS : IsSetting m P S) (i : Fin 2) (F : Ω → ℝ) :
    ∫ ω, F ω ∂(Pcond P S i) =
      ((P (S.ε 0 ⁻¹' {i})).toReal)⁻¹ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * F ω ∂P := by
  have hR := reg_of m P S hS
  have hB : MeasurableSet (S.ε 0 ⁻¹' {i}) :=
    ((hR.adapt 0).mono (S.ℱ.le 0) le_rfl) (measurableSet_singleton i)
  unfold Pcond
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← integral_indicator hB]
  congr 2; funext ω
  by_cases hi : S.ε 0 ω = i
  · simp [hi, Set.indicator]
  · simp [hi, Set.indicator]

lemma adm_parts (hS : IsSetting m P S) (x : ℝ) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsAdmissible m P S x i I) :
    ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P ≠ ⊤ ∧
    ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * circInt m S x I m.ρ ω ∂P ≠ ⊤ := by
  have := hS.1
  have h3 := hI.2.2
  have htop : P (S.ε 0 ⁻¹' {i}) ≠ ⊤ := measure_ne_top _ _
  rw [lint_cond m hS i, lint_cond m hS i]
  constructor
  · refine ENNReal.mul_ne_top htop (ne_top_of_le_ne_top h3.ne (lintegral_mono fun ω => ?_))
    exact le_self_add
  · refine ENNReal.mul_ne_top htop (ne_top_of_le_ne_top h3.ne (lintegral_mono fun ω => ?_))
    exact le_add_self

lemma adm_x2 (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) (x : ℝ) (i : Fin 2)
    (I : ℝ≥0 → Ω → ℝ) (hI : IsAdmissible m P S x i I) (s : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω ^ 2) ∂P ≠ ⊤ := by
  have hR := reg_of m P S hS
  have := hS.1
  have hIc := hI.1
  have hXj := X_jmeas m hR hIc x
  set f : ℝ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
    ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2) ∂P with hf
  have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (if S.ε 0 p.2 = i then (1 : ℝ) else 0) *
      ENNReal.ofReal (Real.exp (-m.ρ * p.1) * X m S x I p.1.toNNReal p.2 ^ 2)) := by
    refine ((((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).comp measurable_snd).ennreal_ofReal).mul ?_
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (hXj.pow_const 2)).ennreal_ofReal
  have hpt : ∀ t ∈ Icc (s : ℝ) (s + 1), f s ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * f t :=
    fun t ht => by
      have := xr_pt m hS hδ hρ hIc x (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) (ind_meas hR i)
        (ind_nn i) 1 s t s.2 ht.1 ht.2
      simpa [hf] using this
  have hfs : f s ≤ ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) *
      ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P := by
    calc f s = ∫⁻ t in Icc (s : ℝ) (s + 1), f s := by
          rw [setLIntegral_const, Real.volume_Icc]; simp
      _ ≤ ∫⁻ t in Icc (s : ℝ) (s + 1), ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * f t :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * f t :=
          lintegral_mono_set (Icc_subset_Ici_iff (by linarith) |>.2 s.2)
      _ = ENNReal.ofReal (Real.exp ((2 * m.δ + m.ρ) * 1)) * ∫⁻ t in Ici (0 : ℝ), f t := by
          rw [lintegral_const_mul]; exact Measurable.lintegral_prod_right' hG
      _ = _ := by
          congr 1
          rw [hf, lintegral_lintegral_swap hG.aemeasurable]
          refine lintegral_congr fun ω => ?_
          rw [lintegral_const_mul]
          exact (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            ((hXj.comp (measurable_id.prodMk measurable_const)).pow_const 2)).ennreal_ofReal)
  have hfin : f s ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (adm_parts m hS x i I hI).1) hfs
  have e1 : f s = ENNReal.ofReal (Real.exp (-m.ρ * s)) *
      ∫⁻ ω, ENNReal.ofReal ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω ^ 2) ∂P := by
    rw [hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (ind_nn i ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [Real.toNNReal_coe]; congr 1; ring
  rw [e1] at hfin
  intro hA
  rw [hA, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at hfin
  exact hfin rfl

end FIN1
section FIN2

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma X_bdd (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (ω : Ω) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, |X m S x I t.toNNReal ω| ≤ M := by
  have hc : Continuous fun t : ℝ => Y m S x t.toNNReal ω :=
    (Y_cont m hR x ω).comp continuous_real_toNNReal
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0 * Real.exp (I T.toNNReal ω), by positivity, fun t ht => ?_⟩
  rw [X_eq, abs_mul, Real.abs_exp]
  have h1 : |Y m S x t.toNNReal ω| ≤ max C 0 := le_trans (by simpa using hC t ht) (le_max_left _ _)
  have h2 : Real.exp (I t.toNNReal ω) ≤ Real.exp (I T.toNNReal ω) :=
    Real.exp_le_exp.2 (hI.2.2.1 ω (Real.toNNReal_le_toNNReal ht.2))
  have := Real.exp_pos (I t.toNNReal ω)
  calc |Y m S x t.toNNReal ω| * Real.exp (I t.toNNReal ω) ≤ max C 0 * Real.exp (I t.toNNReal ω) := by
        gcongr
    _ ≤ _ := by gcongr

lemma X_tmeas (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (ω : Ω) :
    Measurable fun t : ℝ => X m S x I t.toNNReal ω :=
  (X_jmeas m hR hI x).comp (measurable_id.prodMk measurable_const)

lemma eps_tmeas (hR : Reg S) (g : Fin 2 → ℝ) (ω : Ω) :
    Measurable fun t : ℝ => g (S.ε t.toNNReal ω) :=
  (epsG_meas S hR.adapt hR.rc g).comp (measurable_id.prodMk measurable_const)

lemma F2_path (hR : Reg S) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ)
    (hx : 0 ≤ x) (Q : Fin 2 → ℝ) (hη : ∀ j, 0 ≤ eta m Q j) (ω : Ω) (T : ℝ) :
    (∫ t in Icc (0 : ℝ) T, Real.exp (-m.ρ * t) *
        (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω - m.c * X m S x I t.toNNReal ω ^ 2)) =
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)).toReal
      - m.c * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        X m S x I t.toNNReal ω ^ 2)).toReal ∧
    (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) *
        X m S x I t.toNNReal ω)) ≠ ⊤ ∧
    (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ≠ ⊤ := by
  obtain ⟨M, hM0, hM⟩ := X_bdd m hR hI x ω T
  have hXm := X_tmeas m hR hI x ω
  have hεm := eps_tmeas hR (eta m Q) ω
  set E : ℝ := |eta m Q 0| + |eta m Q 1|
  have hX0 : ∀ t : ℝ, 0 ≤ X m S x I t.toNNReal ω := fun t => by unfold X; positivity
  have he1 : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (-m.ρ * t) ≤ 1 := fun t ht => by
    rw [Real.exp_le_one_iff]; nlinarith [ht.1]
  set a : ℝ → ℝ := fun t => Real.exp (-m.ρ * t) * eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω
  set b : ℝ → ℝ := fun t => Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2
  have ham : Measurable a := ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hεm).mul hXm
  have hbm : Measurable b := (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul (hXm.pow_const 2)
  have hia : IntegrableOn a (Icc 0 T) := by
    refine Measure.integrableOn_of_bounded (M := E * M) (by simp) ham.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ?_
    simp only [a, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 := he1 t ht; have h2 := hM t ht; have h3 := epsG_bdd (eta m Q) (S.ε t.toNNReal ω)
    have := Real.exp_pos (-m.ρ * t)
    calc Real.exp (-m.ρ * t) * |eta m Q (S.ε t.toNNReal ω)| * |X m S x I t.toNNReal ω|
        ≤ 1 * E * M := by gcongr
      _ = E * M := by ring
  have hib : IntegrableOn b (Icc 0 T) := by
    refine Measure.integrableOn_of_bounded (M := M ^ 2) (by simp) hbm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ?_
    simp only [b, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 := he1 t ht; have h2 := hM t ht
    have := Real.exp_pos (-m.ρ * t)
    rw [abs_pow]
    calc Real.exp (-m.ρ * t) * |X m S x I t.toNNReal ω| ^ 2 ≤ 1 * M ^ 2 := by gcongr
      _ = M ^ 2 := one_mul _
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    simp only [a]; have := hη (S.ε t.toNNReal ω); have := hX0 t; positivity
  have hb0 : ∀ t, 0 ≤ b t := fun t => by simp only [b]; positivity
  have hia' : IntegrableOn a (Ico 0 T) := hia.mono_set Ico_subset_Icc_self
  have hib' : IntegrableOn b (Ico 0 T) := hib.mono_set Ico_subset_Icc_self
  have la := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall ha0) hia'.aestronglyMeasurable
  have lb := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hb0) hib'.aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (fun t => Real.exp (-m.ρ * t) * (eta m Q (S.ε t.toNNReal ω) * X m S x I t.toNNReal ω -
        m.c * X m S x I t.toNNReal ω ^ 2)) = fun t => a t - m.c * b t := by
      funext t; simp only [a, b]; ring
    rw [e1, integral_Icc_eq_integral_Ico, integral_sub hia' (hib'.const_mul _), integral_const_mul,
      la, lb]
  · exact (hia'.lintegral_lt_top).ne
  · exact (hib'.lintegral_lt_top).ne

end FIN2
section FIN3

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Y_zero' (hS : IsSetting m P S) (x : ℝ) (ω : Ω) : Y m S x 0 ω = x := by
  unfold Y; rw [sig_zero, hS.2.2.2.2.2.2.2.2.2 ω]; simp

lemma expMeasure_zero {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (ω : Ω) :
    expMeasure I ω {0} = ENNReal.ofReal (Real.exp (I 0 ω) - 1) := by
  rw [expMeasure_eq hI ω, StieltjesFunction.measure_singleton, stieltjes_coe hI ω 0]
  have hl : Function.leftLim (F_mono hI ω).stieltjesFunction 0 = 1 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [stieltjes_coe hI ω t, F_neg ω ht]
  rw [hl]; congr 2
  simp [F, MFIrrev.Equilibrium.ext]

lemma F3_path (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x)
    (hρ : 0 ≤ m.ρ) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ∂(expMeasure I ω)) =
      ENNReal.ofReal (x * (Real.exp (I 0 ω) - 1)) +
        ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
          ∂(expMeasure I ω) ∧
    (∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
        ∂(expMeasure I ω)) ≠ ⊤ := by
  have hR := reg_of m P S hS
  constructor
  · rw [← Ioc_insert_left hT, lintegral_insert (fun h => lt_irrefl _ h.1), expMeasure_zero hI ω]
    congr 1
    rw [Real.toNNReal_zero, Y_zero' m hS, mul_zero, Real.exp_zero, one_mul,
      ← ENNReal.ofReal_mul hx]
  · have hc : Continuous fun t : ℝ => Y m S x t.toNNReal ω :=
      (Y_cont m hR x ω).comp continuous_real_toNNReal
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ne_top_of_le_ne_top (b := ∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal C ∂(expMeasure I ω)) ?_
      (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
    · rw [setLIntegral_const]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ (measure_mono Icc_subset_Iic_self))
      rw [expMeasure_Iic hI ω]; exact ENNReal.ofReal_ne_top
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Real.exp (-m.ρ * t) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [ht.1]
      have h2 := hC t ht
      rw [Real.norm_eq_abs] at h2
      have h3 : 0 ≤ Y m S x t.toNNReal ω := by unfold Y; positivity
      have := Real.exp_pos (-m.ρ * t)
      calc Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω ≤ 1 * Y m S x t.toNNReal ω := by gcongr
        _ ≤ C := by rw [one_mul]; exact le_trans (le_abs_self _) h2

lemma Ioc_meas (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (T : ℝ) :
    Measurable fun ω => ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) := by
  have hR := reg_of m P S hS
  set G : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-m.ρ * p.2) * Y m S x p.2.toNNReal p.1)
  have hG : Measurable G := by
    have hY : Measurable fun p : Ω × ℝ => Y m S x p.2.toNNReal p.1 :=
      (Y_meas m hR x).comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul hY).ennreal_ofReal
  have hf : Measurable ((Prod.snd ⁻¹' Ioc (0 : ℝ) T).indicator G) :=
    hG.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hc := circT_meas hI _ hf T
  convert hc using 1
  funext ω
  have e : (fun t => (Prod.snd ⁻¹' Ioc (0 : ℝ) T).indicator G (ω, t)) = (Ioc (0 : ℝ) T).indicator
      (fun t => ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)) := by
    funext t; simp [Set.indicator, G]
  rw [e, setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Icc_self]

end FIN3
section FIN4

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma sum_conv (V : Ω → ℝ) (hV0 : ∀ ω, 0 ≤ V ω) (hVm : Measurable V) (g : ℕ → Ω → ℝ)
    (hg0 : ∀ k ω, 0 ≤ g k ω) (hgm : ∀ k, Measurable (g k))
    (hint : ∀ k, Integrable (fun ω => V ω * g k ω) P) (h : ℝ) (hh : 0 ≤ h) (N : ℕ) :
    ∑ k ∈ Finset.range N, h * ∫ ω, V ω * g k ω ∂P =
      (∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
        ENNReal.ofReal h * ENNReal.ofReal (g k ω) ∂P).toReal := by
  have e1 : ∀ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (g k ω) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω) := by
    intro ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (hV0 ω)]; ring
  simp_rw [e1]
  rw [lintegral_finsetSum (f := fun k ω => ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω))
    _ fun k _ => measurable_const.mul (hVm.mul (hgm k)).ennreal_ofReal, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hh, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω => mul_nonneg (hV0 ω) (hg0 k ω)) (hint k).aestronglyMeasurable]
  · intro k _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ((lintegral_ofReal_ne_top_iff_integrable (hint k).aestronglyMeasurable
      (Eventually.of_forall fun ω => mul_nonneg (hV0 ω) (hg0 k ω))).2 (hint k))

lemma exp_grid_ev (a T ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.exp (a * (T / N)) ≤ 1 + ε := by
  have h1 : Tendsto (fun N : ℕ => Real.exp (a * (T / N))) atTop (𝓝 (Real.exp (a * 0))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat T).const_mul a
  rw [mul_zero, Real.exp_zero] at h1
  exact (h1.eventually (Iic_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))

lemma tail_inner_meas (hR : Reg S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x T r : ℝ) :
    Measurable fun ω => ∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if r < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0)) := by
  have hXj := X_jmeas m hR hI x
  have hG : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (-m.ρ * p.1) *
      (if r < X m S x I p.1.toNNReal p.2 then X m S x I p.1.toNNReal p.2 ^ 2 else 0))) := by
    refine ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul ?_).ennreal_ofReal
    exact Measurable.ite (measurableSet_lt measurable_const hXj) (hXj.pow_const 2) measurable_const
  exact hG.lintegral_prod_left'

lemma tail_lim (hS : IsSetting m P S) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I) (x : ℝ) (i : Fin 2)
    (T : ℝ)
    (hfin : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)) ∂P ≠ ⊤) :
    Tendsto (fun r : ℕ => ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P)
      atTop (𝓝 0) := by
  have hR := reg_of m P S hS
  have hXj := X_jmeas m hR hI x
  have h1m : Measurable fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) :=
    ((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).ennreal_ofReal
  have h0 : (0 : ℝ≥0∞) = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by simp
  rw [h0]
  refine tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
    (F := fun (r : ℕ) ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))))
    (fun ω => ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) * X m S x I t.toNNReal ω ^ 2)))
    ?_ ?_ hfin ?_
  · intro r
    exact h1m.mul (tail_inner_meas m hR hI x T r)
  · intro r
    refine Eventually.of_forall fun ω => ?_
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) zero_le
    have := Real.exp_pos (-m.ρ * t)
    split_ifs
    · exact le_rfl
    · rw [mul_zero]; positivity
  · refine Eventually.of_forall fun ω => ?_
    obtain ⟨M, hM0, hM⟩ := X_bdd m hR hI x ω T
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈M⌉₊] with r hr
    have hrM : M < (r : ℝ) := lt_of_le_of_lt (Nat.le_ceil M) (by exact_mod_cast hr)
    have : (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if (r : ℝ) < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ => 0) fun t ht => ?_]
      · simp
      · have := hM t (Ico_subset_Icc_self ht)
        have h2 : ¬ ((r : ℝ) < X m S x I t.toNNReal ω) := by
          push Not; exact le_trans (le_abs_self _) (this.trans hrM.le)
        simp [h2]
    rw [this, mul_zero]

end FIN4
section FIN5

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ctrl_int (hS : IsSetting m P S) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s u : ℝ≥0) (hsu : s ≤ u) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω)))) P ∧
    (∀ ω, 0 ≤ Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω))) ∧
    Measurable (fun ω => Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω *
      (Real.exp (I u ω) - Real.exp (I s ω))) := by
  have := hS.1
  have hR := reg_of m P S hS
  have hXm : ∀ t, Measurable (X m S x I t) := fun t =>
    (X_adapt m hS x I hI.1 t).mono (S.ℱ.le t) le_rfl
  have hIm : ∀ t, Measurable (I t) := fun t => (hI.1 t).mono (S.ℱ.le t) le_rfl
  have hYm : Measurable (Y m S x u) :=
    (Y_meas m hR x).comp (f := fun ω => (u, ω)) (measurable_const.prodMk measurable_id)
  have hmeas : Measurable (fun ω => Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω *
      (Real.exp (I u ω) - Real.exp (I s ω))) :=
    (measurable_const.mul hYm).mul ((hIm _).exp.sub (hIm _).exp)
  have hnn : ∀ ω, 0 ≤ Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω *
      (Real.exp (I u ω) - Real.exp (I s ω)) := fun ω => by
    have hY : 0 ≤ Y m S x u ω := by unfold Y; positivity
    have : Real.exp (I s ω) ≤ Real.exp (I u ω) := Real.exp_le_exp.2 (hI.2.2.1 ω hsu)
    have h2 : 0 ≤ Real.exp (I u ω) - Real.exp (I s ω) := by linarith
    positivity
  refine ⟨?_, hnn, hmeas⟩
  refine Integrable.mono' (int_X1 i _ (hXm u) (hX2 u) hR)
    (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul hmeas).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  have h0 := ind_nn (S := S) i ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hnn ω))]
  refine mul_le_mul_of_nonneg_left ?_ h0
  have hY : 0 ≤ Y m S x u ω := by unfold Y; positivity
  have he1 : Real.exp (-m.ρ * (u : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [NNReal.coe_nonneg u]
  have hd : 0 ≤ Real.exp (I u ω) - Real.exp (I s ω) := by
    have : Real.exp (I s ω) ≤ Real.exp (I u ω) := Real.exp_le_exp.2 (hI.2.2.1 ω hsu)
    linarith
  have hs0 := Real.exp_pos (I s ω)
  rw [X_eq]
  calc Real.exp (-m.ρ * (u : ℝ)) * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω))
      ≤ 1 * Y m S x u ω * (Real.exp (I u ω) - Real.exp (I s ω)) := by gcongr
    _ ≤ Y m S x u ω * Real.exp (I u ω) := by nlinarith

lemma K1 (hS : IsSetting m P S) (hρ : 0 ≤ m.ρ) (hδ : 0 ≤ m.δ) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsControl S I) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (T : ℝ≥0) (N : ℕ) (hN : 0 < N)
    (hLC : ∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ioc (0 : ℝ) T,
      ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P ≠ ⊤) :
    ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∫⁻ t in Ioc (0 : ℝ) T,
        ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ∂(expMeasure I ω) ∂P).toReal := by
  have hR := reg_of m P S hS
  have hle : ∀ k : ℕ, (T * k / N : ℝ≥0) ≤ T * (k + 1) / N := fun k => by gcongr; simp
  have hci := fun k : ℕ => ctrl_int m hS hρ hI x hx i hX2 (T * k / N) (T * (k + 1) / N) (hle k)
  have hcb := MFIrrev.Equilibrium.control_bound m (by linarith) P S hS x hx I hI T N hN
    (fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0) (ind_meas hR i) (ind_nn i) (ind_le i)
  rw [← integral_finset_sum _ fun k _ => (hci k).1]
  have e1 : (fun ω => ∑ k ∈ Finset.range N, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)))) =
      fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * ∑ k ∈ Finset.range N,
        Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
          (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) := by
    funext ω; rw [Finset.mul_sum]
  rw [e1, integral_eq_lintegral_of_nonneg_ae]
  · exact ENNReal.toReal_mono hLC hcb
  · exact Eventually.of_forall fun ω => mul_nonneg (ind_nn i ω)
      (Finset.sum_nonneg fun k _ => (hci k).2.1 ω)
  · refine (((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul
      (Finset.measurable_sum _ fun k _ => (hci k).2.2)).aestronglyMeasurable

end FIN5
section FIN6

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma ind_integrable [IsProbabilityMeasure P] (hR : Reg S) (i : Fin 2) (a : ℝ) :
    Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * a) P := by
  refine Integrable.mono' (integrable_const |a|) ((((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul
    measurable_const)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ind_nn i ω)]
  have := ind_le (S := S) i ω; have := abs_nonneg a; nlinarith

lemma K2pt (hS : IsSetting m P S) (hρ : 0 ≤ m.ρ) {I : ℝ≥0 → Ω → ℝ} (hI : IsControl S I)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) (Q : Fin 2 → ℝ) (hη : ∀ j, 0 ≤ eta m Q j)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) (s : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) (h : ℝ) (hh : 0 ≤ h) (n : ℝ) (hn : 1 ≤ n)
    (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C) :
    -h * ∫ ω, (Real.exp (-m.ρ * r) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
        (eta m Q (S.ε s ω) * X m S x I s ω - m.c * X m S x I s ω ^ 2) ∂P
      + e * h * ∫ ω, (Real.exp (-m.ρ * r) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
        (1 + X m S x I s ω ^ 2) ∂P
      + C * h * ∫ ω, (if n < X m S x I s ω then (Real.exp (-m.ρ * r) *
        (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I s ω ^ 2) else 0) ∂P
    ≤ -(h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * eta m Q (S.ε s ω) * X m S x I s ω) ∂P)
      + m.c * (h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * X m S x I s ω ^ 2) ∂P)
      + e * (h * 1)
      + e * (h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * X m S x I s ω ^ 2) ∂P)
      + 2 * C * (h * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * r) * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0)) ∂P) := by
  have := hS.1
  have hR := reg_of m P S hS
  have hXm : Measurable (X m S x I s) := (X_adapt m hS x I hI.1 s).mono (S.ℱ.le s) le_rfl
  have hεm : Measurable (S.ε s) := (hR.adapt s).mono (S.ℱ.le s) le_rfl
  have h1m : Measurable fun ω => if S.ε 0 ω = i then (1 : ℝ) else 0 :=
    (ind_meas hR i).mono (S.ℱ.le 0) le_rfl
  have hηm : Measurable fun ω => eta m Q (S.ε s ω) := (Measurable.of_discrete (f := eta m Q)).comp hεm
  set ek := Real.exp (-m.ρ * r) with hek
  have hek0 : 0 < ek := Real.exp_pos _
  have hek1 : ek ≤ 1 := by rw [hek, Real.exp_le_one_iff]; nlinarith
  have hX0 : ∀ ω, 0 ≤ X m S x I s ω := fun ω => by unfold X; positivity
  set E := |eta m Q 0| + |eta m Q 1|
  have iX1 := int_X1 i _ hXm (hX2 s) hR
  have iB : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * X m S x I s ω ^ 2)) P :=
    ((hX2 s).const_mul ek).congr (Eventually.of_forall fun ω => by simp only; ring)
  have iA : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (ek * eta m Q (S.ε s ω) * X m S x I s ω)) P := by
    refine Integrable.mono' (iX1.const_mul (ek * E)) (h1m.mul ((measurable_const.mul hηm).mul
      hXm)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have h0 := ind_nn (S := S) i ω
    have hb := epsG_bdd (eta m Q) (S.ε s ω)
    have hηn := hη (S.ε s ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hX0 ω; positivity)]
    have := hX0 ω
    calc (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * eta m Q (S.ε s ω) * X m S x I s ω)
        = ek * eta m Q (S.ε s ω) * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω) := by ring
      _ ≤ ek * E * ((if S.ε 0 ω = i then (1 : ℝ) else 0) * X m S x I s ω) := by
          gcongr; exact le_trans (le_abs_self _) hb
  have iO := ind_integrable hR i (P := P) ek
  have iT : Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (ek * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0))) P := by
    refine Integrable.mono' iB (h1m.mul (measurable_const.mul (Measurable.ite
      (measurableSet_lt measurable_const hXm) (hXm.pow_const 2) measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h0 := ind_nn (S := S) i ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hek0.le) h0
    split_ifs <;> nlinarith [sq_nonneg (X m S x I s ω)]
  have e1 : ∫ ω, (ek * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
      (eta m Q (S.ε s ω) * X m S x I s ω - m.c * X m S x I s ω ^ 2) ∂P =
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * eta m Q (S.ε s ω) * X m S x I s ω) ∂P
      - m.c * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * X m S x I s ω ^ 2) ∂P := by
    rw [← integral_const_mul, ← integral_sub iA (iB.const_mul _)]
    congr 1; funext ω; ring
  have e2 : ∫ ω, (ek * (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I s ω ^ 2) ∂P =
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ek ∂P
      + ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (ek * X m S x I s ω ^ 2) ∂P := by
    rw [← integral_add iO iB]
    congr 1; funext ω; ring
  have hO1 : ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * ek ∂P ≤ 1 := by
    rw [integral_mul_const, ind_int_eq' hR i]
    have : (P (S.ε 0 ⁻¹' {i})).toReal ≤ 1 := by
      have := prob_le_one (μ := P) (s := S.ε 0 ⁻¹' {i})
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    nlinarith [ENNReal.toReal_nonneg (a := P (S.ε 0 ⁻¹' {i}))]
  have e3 : ∫ ω, (if n < X m S x I s ω then (ek * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
      (1 + X m S x I s ω ^ 2) else 0) ∂P ≤
      2 * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
        (ek * (if n < X m S x I s ω then X m S x I s ω ^ 2 else 0)) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (iT.const_mul 2)
      (Eventually.of_forall fun ω => ?_)
    · have h0 := ind_nn (S := S) i ω
      simp only [Pi.zero_apply]
      split_ifs <;> positivity
    · have h0 := ind_nn (S := S) i ω
      simp only
      by_cases hX : n < X m S x I s ω
      · simp only [hX, if_true]
        have : 1 ≤ X m S x I s ω ^ 2 := by nlinarith
        have h2 : 0 ≤ ek * (if S.ε 0 ω = i then (1 : ℝ) else 0) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h2]
      · simp only [hX, if_false]; simp
  rw [e1, e2]
  have hCh : 0 ≤ C * h := mul_nonneg hC hh
  have k3 := mul_le_mul_of_nonneg_left e3 hCh
  have k4 := mul_le_mul_of_nonneg_left hO1 (mul_nonneg he hh)
  nlinarith [k3, k4]

end FIN6
section FIN7

variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma grid_coe (T : ℝ≥0) (N k : ℕ) : ((T * (k : ℝ≥0) / N : ℝ≥0) : ℝ) = (T : ℝ) * k / N := by
  push_cast; ring

lemma grid_nn (T : ℝ≥0) (N k : ℕ) : (T * (k : ℝ≥0) / N : ℝ≥0) = ((T : ℝ) * k / N).toNNReal := by
  rw [← grid_coe, Real.toNNReal_coe]

lemma sum_fin (V : Ω → ℝ) (hV0 : ∀ ω, 0 ≤ V ω) (hVm : Measurable V) (g : ℕ → Ω → ℝ)
    (hg0 : ∀ k ω, 0 ≤ g k ω) (hgm : ∀ k, Measurable (g k))
    (hint : ∀ k, Integrable (fun ω => V ω * g k ω) P) (h : ℝ) (N : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
        ENNReal.ofReal h * ENNReal.ofReal (g k ω) ∂P) ≠ ⊤ := by
  have e1 : ∀ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (g k ω) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω) := by
    intro ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (hV0 ω)]; ring
  simp_rw [e1]
  rw [lintegral_finsetSum (f := fun k ω => ENNReal.ofReal h * ENNReal.ofReal (V ω * g k ω))
    _ fun k _ => measurable_const.mul (hVm.mul (hgm k)).ennreal_ofReal]
  refine ENNReal.sum_ne_top.2 fun k _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact ((lintegral_ofReal_ne_top_iff_integrable (hint k).aestronglyMeasurable
    (Eventually.of_forall fun ω => mul_nonneg (hV0 ω) (hg0 k ω))).2 (hint k))

end FIN7
section FO

lemma null_of_right_null (μ : Measure ℝ) (U : Set ℝ)
    (h : ∀ t ∈ U, ∃ δ : ℝ, 0 < δ ∧ μ (Ico t (t + δ)) = 0) : μ U = 0 := by
  classical
  choose! δ hδ hμ using h
  set O : ℝ → Set ℝ := fun t => if t ∈ U then Ioo t (t + δ t) else ∅ with hO
  have hOo : ∀ t, IsOpen (O t) := fun t => by
    simp only [hO]; split_ifs
    · exact isOpen_Ioo
    · exact isOpen_empty
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  have hW : μ (⋃ t, O t) = 0 := by
    rw [← hT]
    refine (measure_biUnion_null_iff hTc).2 fun t _ => ?_
    simp only [hO]; split_ifs with ht
    · exact measure_mono_null Ioo_subset_Ico_self (hμ t ht)
    · simp
  have hA : (U \ ⋃ t, O t).Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun t => Ioo t (t + δ t)) ?_
      (fun _ _ => isOpen_Ioo) (fun t ht => nonempty_Ioo.2 (by linarith [hδ t ht.1]))
    have key : ∀ t ∈ U \ ⋃ t, O t, ∀ t' ∈ U \ ⋃ t, O t, t < t' →
        Disjoint (Ioo t (t + δ t)) (Ioo t' (t' + δ t')) := by
      intro t ht t' ht' hlt
      have hle : t + δ t ≤ t' := by
        by_contra hc; push_neg at hc
        exact ht'.2 (mem_iUnion.2 ⟨t, show t' ∈ O t by
          rw [hO]; dsimp only; rw [if_pos ht.1]; exact ⟨hlt, hc⟩⟩)
      exact Set.disjoint_left.2 fun y hy hy' => by linarith [hy.2, hy'.1]
    intro t ht t' ht' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key t ht t' ht' hlt
    · exact (key t' ht' t ht hlt).symm
  have hA0 : μ (U \ ⋃ t, O t) = 0 := by
    rw [← Set.biUnion_of_singleton (U \ ⋃ t, O t)]
    refine (measure_biUnion_null_iff hA).2 fun t ht => ?_
    exact measure_mono_null (show ({t} : Set ℝ) ⊆ Ico t (t + δ t) from
      singleton_subset_iff.2 (show t ∈ Ico t (t + δ t) from ⟨le_rfl, by linarith [hδ t ht.1]⟩)) (hμ t ht.1)
  refine measure_mono_null (fun y hy => ?_) (measure_union_null hW hA0)
  by_cases hy' : y ∈ ⋃ t, O t
  · exact Or.inl hy'
  · exact Or.inr ⟨hy, hy'⟩

variable (m : Params) {S : Setting Ω}

noncomputable def gB (S : Setting Ω) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (a (S.ε s ω) / x) + (m.δ * (s : ℝ) + sigSqInt m S s ω / 2) - S.M s ω

lemma barrier_eq (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    barrier m S a x t ω = max 0 (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) := rfl

lemma gB_cont_part (hR : Reg S) (ω : Ω) :
    Continuous fun s : ℝ≥0 => m.δ * (s : ℝ) + sigSqInt m S s ω / 2 - S.M s ω := by
  have := sigSqInt_cont m hR ω
  have := hR.Mcont ω
  fun_prop

lemma gB_le (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    ∃ C, ∀ s : ℝ≥0, s ≤ t → gB m S a x s ω ≤ C := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
    (gB_cont_part m hR ω).continuousOn
  refine ⟨max (Real.log (a 0 / x)) (Real.log (a 1 / x)) + C1, fun s hs => ?_⟩
  have h1 : Real.log (a (S.ε s ω) / x) ≤ max (Real.log (a 0 / x)) (Real.log (a 1 / x)) := by
    rcases Fin.exists_fin_two.mp ⟨S.ε s ω, rfl⟩ with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h2 := hC1 ⟨s, ⟨zero_le, hs⟩, rfl⟩
  unfold gB
  linarith

lemma gB_bdd (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (t : ℝ≥0) :
    BddAbove (Set.range fun s : Icc (0 : ℝ≥0) t => gB m S a x s ω) := by
  obtain ⟨C, hC⟩ := gB_le m hR a x ω t
  exact ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2.2⟩

lemma gB_rc (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) (s : ℝ≥0) :
    ContinuousWithinAt (fun u => gB m S a x u ω) (Ici s) s := by
  obtain ⟨h, hh, hc⟩ := hR.rc ω s
  have hev : (fun u => Real.log (a (S.ε u ω) / x)) =ᶠ[𝓝[≥] s]
      fun _ => Real.log (a (S.ε s ω) / x) := by
    filter_upwards [Ico_mem_nhdsGE (show s < s + h by exact lt_add_of_pos_right s hh)] with u hu
    rw [hc u hu.1 hu.2]
  have h1 : ContinuousWithinAt (fun u => Real.log (a (S.ε u ω) / x)) (Ici s) s :=
    continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have h2 := (gB_cont_part m hR ω).continuousWithinAt (s := Ici s) (x := s)
  have := h1.add h2
  refine this.congr (fun u _ => ?_) ?_ <;> (simp only [Pi.add_apply]; unfold gB; ring)

lemma Y_exp_gB {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x) (s : ℝ≥0) (ω : Ω) :
    Y m S x s ω * Real.exp (gB m S a x s ω) = a (S.ε s ω) := by
  unfold Y gB
  rw [mul_assoc, ← Real.exp_add]
  have e : -(m.δ * (s : ℝ) + sigSqInt m S s ω / 2) + S.M s ω +
      (Real.log (a (S.ε s ω) / x) + (m.δ * (s : ℝ) + sigSqInt m S s ω / 2) - S.M s ω) =
      Real.log (a (S.ε s ω) / x) := by ring
  rw [e, Real.exp_log (div_pos (ha _) hx)]
  field_simp

lemma gB_le_barrier (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    gB m S a x t ω ≤ barrier m S a x t ω := by
  rw [barrier_eq]
  exact le_max_of_le_right (le_ciSup (gB_bdd m hR a x ω t) ⟨t, ⟨zero_le, le_rfl⟩⟩)

lemma barrier_nonneg' (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ barrier m S a x t ω := by rw [barrier_eq]; exact le_max_left _ _

lemma Xb_ge (hR : Reg S) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) (ω : Ω) : a (S.ε t ω) ≤ X m S x (barrier m S a x) t ω := by
  rw [X_eq, ← Y_exp_gB m ha hx t ω]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (gB_le_barrier m hR a x t ω))
    (Y_pos (S := S) m x hx t ω).le

lemma Xb_gt {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) (ω : Ω) (h : a (S.ε t ω) < X m S x (barrier m S a x) t ω) :
    gB m S a x t ω < barrier m S a x t ω := by
  by_contra hc; push_neg at hc
  rw [X_eq, ← Y_exp_gB m ha hx t ω] at h
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hc) (Y_pos (S := S) m x hx t ω).le
  linarith

lemma barrier_le_of (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (s : ℝ≥0) (ω : Ω) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u : ℝ≥0, u ≤ s → gB m S a x u ω ≤ c) : barrier m S a x s ω ≤ c := by
  have : Nonempty (Icc (0 : ℝ≥0) s) := ⟨⟨0, le_rfl, zero_le⟩⟩
  rw [barrier_eq]
  exact max_le hc (ciSup_le fun u => h u u.2.2)

lemma gB_le_barrier' (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) {u s : ℝ≥0} (hus : u ≤ s) (ω : Ω) :
    gB m S a x u ω ≤ barrier m S a x s ω := by
  rw [barrier_eq]
  exact le_max_of_le_right (le_ciSup (gB_bdd m hR a x ω s) ⟨u, ⟨zero_le, hus⟩⟩)

lemma barrier_mono' (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) {t s : ℝ≥0} (hts : t ≤ s) (ω : Ω) :
    barrier m S a x t ω ≤ barrier m S a x s ω :=
  barrier_le_of m hR a x t ω _ (barrier_nonneg' m a x s ω) fun u hu =>
    gB_le_barrier' m hR a x (hu.trans hts) ω

lemma barrier_const_right (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω)
    (h : gB m S a x t ω < barrier m S a x t ω) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s : ℝ≥0, t ≤ s → s < t + δ → barrier m S a x s ω = barrier m S a x t ω := by
  have hev : ∀ᶠ u in 𝓝[≥] t, gB m S a x u ω < barrier m S a x t ω :=
    (gB_rc m hR a x ω t).eventually (Iio_mem_nhds h)
  obtain ⟨u', hu't, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hev
  have hu't' : t < u' := hu't
  refine ⟨u' - t, tsub_pos_of_lt hu't', fun s hts hs => le_antisymm ?_ (barrier_mono' m hR a x hts ω)⟩
  refine barrier_le_of m hR a x s ω _ (barrier_nonneg' m a x t ω) fun u hu => ?_
  rcases le_or_gt u t with hut | hut
  · exact gB_le_barrier' m hR a x hut ω
  · have hs' : s < u' := by
      have := add_tsub_cancel_of_le hu't'.le
      rw [this] at hs; exact hs
    exact (hsub ⟨hut.le, lt_of_le_of_lt hu hs'⟩).le

lemma barrier_left (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) (ht : 0 < t)
    (h : gB m S a x t ω < barrier m S a x t ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ≥0, s < t ∧ barrier m S a x t ω - ε < barrier m S a x s ω := by
  by_cases h0 : barrier m S a x t ω = 0
  · exact ⟨0, ht, by rw [h0]; linarith [barrier_nonneg' (S := S) m a x 0 ω]⟩
  · have hpos : 0 < barrier m S a x t ω := lt_of_le_of_ne (barrier_nonneg' m a x t ω) (Ne.symm h0)
    have hsup : barrier m S a x t ω = ⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω := by
      rw [barrier_eq] at hpos ⊢
      rcases le_total 0 (⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω) with hg | hg
      · exact max_eq_right hg
      · rw [max_eq_left hg] at hpos; exact absurd hpos (lt_irrefl _)
    have : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, le_rfl, zero_le⟩⟩
    set ε' := min ε (barrier m S a x t ω - gB m S a x t ω) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by linarith)
    obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup (f := fun s : Icc (0 : ℝ≥0) t => gB m S a x s ω)
      (show barrier m S a x t ω - ε' < ⨆ s : Icc (0 : ℝ≥0) t, gB m S a x s ω by rw [← hsup]; linarith)
    have hut : (u : ℝ≥0) < t := by
      rcases lt_or_eq_of_le u.2.2 with hlt | heq
      · exact hlt
      · exfalso
        have : gB m S a x t ω ≤ barrier m S a x t ω - ε' := by
          have := min_le_right ε (barrier m S a x t ω - gB m S a x t ω); linarith
        rw [heq] at hu; linarith
    refine ⟨u, hut, ?_⟩
    have := gB_le_barrier m hR a x u ω
    have := min_le_left ε (barrier m S a x t ω - gB m S a x t ω)
    linarith

lemma barrier_zero_eq (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (ω : Ω) :
    barrier m S a x 0 ω = max 0 (gB m S a x 0 ω) := by
  have : Nonempty (Icc (0 : ℝ≥0) 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
  rw [barrier_eq]; congr 1
  refine le_antisymm (ciSup_le fun u => ?_)
    (le_ciSup_of_le (gB_bdd m hR a x ω 0) ⟨0, ⟨le_rfl, le_rfl⟩⟩ le_rfl)
  have : (u : ℝ≥0) = 0 := le_antisymm u.2.2 zero_le
  rw [this]

lemma F_pos_eq (I : ℝ≥0 → Ω → ℝ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    F I ω t = Real.exp (I t.toNNReal ω) := by
  simp [F, MFIrrev.Equilibrium.ext, not_lt.2 ht]

lemma flat_off_pt (hR : Reg S) (a : Fin 2 → ℝ) (x : ℝ) (hbI : IsControl S (barrier m S a x))
    (ω : Ω) (t : ℝ) (ht0 : 0 ≤ t)
    (h : gB m S a x t.toNNReal ω < barrier m S a x t.toNNReal ω) :
    ∃ δ : ℝ, 0 < δ ∧ expMeasure (barrier m S a x) ω (Ico t (t + δ)) = 0 := by
  obtain ⟨δ, hδ, hconst⟩ := barrier_const_right m hR a x t.toNNReal ω h
  refine ⟨δ, by exact_mod_cast hδ, ?_⟩
  rw [expMeasure_eq hbI ω, StieltjesFunction.measure_Ico]
  have hFt : ∀ s : ℝ, t ≤ s → s < t + δ →
      F (barrier m S a x) ω s = F (barrier m S a x) ω t := by
    intro s hts hs
    rw [F_pos_eq _ _ (ht0.trans hts), F_pos_eq _ _ ht0, hconst]
    · exact Real.toNNReal_le_toNNReal hts
    · rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ (ht0.trans hts),
        Real.coe_toNNReal _ ht0]
      exact hs
  have hL1 : Function.leftLim (F_mono hbI ω).stieltjesFunction (t + δ) =
      F (barrier m S a x) ω t := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
    filter_upwards [Ioo_mem_nhdsLT (show t < t + δ by linarith)] with s hs
    rw [stieltjes_coe hbI ω s, hFt s hs.1.le hs.2]
  have hL2 : Function.leftLim (F_mono hbI ω).stieltjesFunction t = F (barrier m S a x) ω t := by
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · subst h0
      have hb0 : barrier m S a x 0 ω = 0 := by
        have h' := h
        simp only [Real.toNNReal_zero] at h'
        rw [barrier_zero_eq m hR] at h' ⊢
        rcases le_total 0 (gB m S a x 0 ω) with hg | hg
        · rw [max_eq_right hg] at h'; exact absurd h' (lt_irrefl _)
        · exact max_eq_left hg
      have hF0 : F (barrier m S a x) ω 0 = 1 := by
        rw [F_pos_eq _ _ le_rfl, Real.toNNReal_zero, hb0, Real.exp_zero]
      rw [hF0]
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [stieltjes_coe hbI ω s, F_neg ω hs]
    · apply leftLim_eq_of_tendsto
      rw [tendsto_order]
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · have hev : ∀ᶠ y in 𝓝 (barrier m S a x t.toNNReal ω), b < Real.exp y := by
          refine (Real.continuous_exp.tendsto _).eventually (Ioi_mem_nhds ?_)
          rwa [F_pos_eq _ _ ht0] at hb
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
        have htp : 0 < t.toNNReal := Real.toNNReal_pos.2 hpos
        obtain ⟨s0, hs0t, hs0⟩ := barrier_left m hR a x t.toNNReal ω htp h (ε / 2) (by positivity)
        have hle := barrier_mono' m hR a x hs0t.le ω
        have hb0 : b < F (barrier m S a x) ω s0 := by
          rw [F_pos_eq _ _ (NNReal.coe_nonneg s0), Real.toNNReal_coe]
          apply hball
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have hs0t' : (s0 : ℝ) < t := by
          have := NNReal.coe_lt_coe.2 hs0t; rwa [Real.coe_toNNReal _ ht0] at this
        filter_upwards [Ioo_mem_nhdsLT hs0t'] with s hs
        rw [stieltjes_coe hbI ω s]
        exact lt_of_lt_of_le hb0 (F_mono hbI ω hs.1.le)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [stieltjes_coe hbI ω s]
        exact lt_of_le_of_lt (F_mono hbI ω (le_of_lt hs)) hb
  rw [hL1, hL2, sub_self, ENNReal.ofReal_zero]

theorem flat_off (hR : Reg S) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x)
    (hbI : IsControl S (barrier m S a x)) (ω : Ω) :
    expMeasure (barrier m S a x) ω
      {t : ℝ | 0 ≤ t ∧ a (S.ε t.toNNReal ω) < X m S x (barrier m S a x) t.toNNReal ω} = 0 :=
  null_of_right_null _ _ fun t ht =>
    flat_off_pt m hR a x hbI ω t ht.1 (Xb_gt m ha hx _ ω ht.2)

end FO

section ERR1
lemma cell_card (T : ℝ) (hT : 0 ≤ T) (N : ℕ) (t : ℝ) :
    ((Finset.range N).filter (fun k : ℕ => t ∈ Ioc (T * k / N) (T * (k + 1) / N))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro j hj k hk
  simp only [Finset.mem_filter, mem_Ioc] at hj hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : T * ((j : ℝ) + 1) / N ≤ T * k / N := by
      gcongr; exact_mod_cast h
    linarith [hj.2.2, hk.2.1]
  · have : T * ((k : ℝ) + 1) / N ≤ T * j / N := by
      gcongr; exact_mod_cast h
    linarith [hj.2.1, hk.2.2]

lemma riemann_right_null (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (G : ℝ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (T : ℝ) (hT : 0 ≤ T) (Gb : ℝ) (hGb : ∀ t ∈ Ioc 0 T, G t ≤ Gb)
    (hrc : ∀ t ∈ Ioc 0 T, ContinuousWithinAt G (Ici t) t)
    (hnull : μ {t | t ∈ Ioc 0 T ∧ 0 < G t} = 0) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      ENNReal.ofReal (G (T * (k + 1) / N)) * μ (Ioc (T * k / N) (T * (k + 1) / N))) atTop (𝓝 0) := by
  set F : ℕ → ℝ → ℝ≥0∞ := fun N t => ∑ k ∈ Finset.range N,
    (Ioc (T * k / N) (T * (k + 1) / N)).indicator (fun _ => ENNReal.ofReal (G (T * (k + 1) / N))) t
    with hF
  have hFm : ∀ N, Measurable (F N) := fun N =>
    Finset.measurable_sum _ fun k _ => (measurable_const.indicator measurableSet_Ioc)
  have hint : ∀ N, ∫⁻ t, F N t ∂μ = ∑ k ∈ Finset.range N,
      ENNReal.ofReal (G (T * (k + 1) / N)) * μ (Ioc (T * k / N) (T * (k + 1) / N)) := by
    intro N
    rw [hF, lintegral_finset_sum _ (fun k _ => measurable_const.indicator measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_indicator_const measurableSet_Ioc]
  simp_rw [← hint]
  -- support in Ioc 0 T
  have hsupp : ∀ N t, t ∉ Ioc 0 T → F N t = 0 := by
    intro N t ht
    rw [hF]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine indicator_of_notMem (fun htk => ht ⟨?_, ?_⟩) _
    · have : 0 ≤ T * k / N := by positivity
      exact lt_of_le_of_lt this htk.1
    · refine htk.2.trans ?_
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · omega
      · rw [div_le_iff₀ (by exact_mod_cast hpos)]
        have : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
        nlinarith
  -- bound
  set bnd : ℝ → ℝ≥0∞ := (Ioc 0 T).indicator (fun _ => ENNReal.ofReal Gb) with hbnd
  have hle_bnd : ∀ N t, F N t ≤ bnd t := by
    intro N t
    by_cases ht : t ∈ Ioc 0 T
    · rw [hbnd, indicator_of_mem ht, hF]; dsimp only
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun k : ℕ => t ∈ Ioc (T * k / N) (T * (k + 1) / N))]
      rw [Finset.sum_eq_zero (s := Finset.filter (fun k : ℕ => ¬ t ∈ Ioc (T * k / N) (T * (k + 1) / N)) _)
        (fun k hk => indicator_of_notMem (Finset.mem_filter.1 hk).2 _), add_zero]
      calc _ ≤ ∑ k ∈ (Finset.range N).filter (fun k : ℕ => t ∈ Ioc (T * k / N) (T * (k + 1) / N)),
              ENNReal.ofReal Gb := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [indicator_of_mem (Finset.mem_filter.1 hk).2]
            refine ENNReal.ofReal_le_ofReal (hGb _ ⟨?_, ?_⟩)
            · have h1 := (Finset.mem_filter.1 hk).2
              exact lt_of_lt_of_le (lt_of_le_of_lt (by positivity) h1.1) h1.2
            · have h1 := (Finset.mem_filter.1 hk).2
              have hkN := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
              have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
              rw [div_le_iff₀ hpos]
              have : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hkN
              nlinarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ENNReal.ofReal Gb := by
            gcongr; exact_mod_cast cell_card T hT N t
        _ = _ := one_mul _
    · rw [hsupp N t ht]; exact bot_le
  have hfin : ∫⁻ t, bnd t ∂μ ≠ ⊤ := by
    rw [hbnd, lintegral_indicator_const measurableSet_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  -- pointwise limsup
  have hls : ∀ t, limsup (fun N => F N t) atTop ≤
      (Ioc 0 T).indicator (fun t => ENNReal.ofReal (G t)) t := by
    intro t
    by_cases ht : t ∈ Ioc 0 T
    · rw [indicator_of_mem ht]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε' : (0:ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ r, t ≤ r → r < t + d → G r < G t + ε := by
        have := (hrc t ht).eventually (gt_mem_nhds (show G t < G t + ε by linarith))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
        obtain ⟨d, hd0, hd⟩ := this
        refine ⟨d, hd0, fun r hr1 hr2 => hd ?_ hr1⟩
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, T / d < N0 := exists_nat_gt _
      refine limsup_le_of_le (by isBoundedDefault) ?_
      rw [eventually_atTop]
      refine ⟨N0 + 1, fun N hN => ?_⟩
      have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hTN : T / N < d := by
        rw [div_lt_iff₀ hNpos]
        rw [div_lt_iff₀ hd0] at hN0
        have : (N0 : ℝ) ≤ N := by exact_mod_cast (show N0 ≤ N by omega)
        nlinarith
      rw [hF]; dsimp only
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun k : ℕ => t ∈ Ioc (T * k / N) (T * (k + 1) / N))]
      rw [Finset.sum_eq_zero (s := Finset.filter (fun k : ℕ => ¬ t ∈ Ioc (T * k / N) (T * (k + 1) / N)) _)
        (fun k hk => indicator_of_notMem (Finset.mem_filter.1 hk).2 _), add_zero]
      calc _ ≤ ∑ k ∈ (Finset.range N).filter (fun k : ℕ => t ∈ Ioc (T * k / N) (T * (k + 1) / N)),
              (ENNReal.ofReal (G t) + ε) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have h1 := (Finset.mem_filter.1 hk).2
            rw [indicator_of_mem h1]
            have e1 : T * ((k : ℝ) + 1) / N = T * k / N + T / N := by ring
            have hlt : G (T * (k + 1) / N) < G t + ε := hd _ h1.2 (by rw [e1]; linarith [h1.1])
            calc ENNReal.ofReal (G (T * (k + 1) / N)) ≤ ENNReal.ofReal (G t + ε) :=
                  ENNReal.ofReal_le_ofReal hlt.le
              _ = ENNReal.ofReal (G t) + ε := by
                  rw [ENNReal.ofReal_add (hG0 t) hε'.le, ENNReal.ofReal_coe_nnreal]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (ENNReal.ofReal (G t) + ε) := by
            gcongr; exact_mod_cast cell_card T hT N t
        _ = _ := one_mul _
    · rw [indicator_of_notMem ht]
      refine le_of_eq ?_
      have : (fun N => F N t) = fun _ => 0 := funext fun N => hsupp N t ht
      rw [this, limsup_const]
  have hzero : ∫⁻ t, (Ioc 0 T).indicator (fun t => ENNReal.ofReal (G t)) t ∂μ = 0 := by
    have hae : (fun t => (Ioc 0 T).indicator (fun t => ENNReal.ofReal (G t)) t) =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht => ?_) hnull
      simp only [mem_setOf_eq, Pi.zero_apply] at ht
      by_cases h : t ∈ Ioc 0 T
      · rw [indicator_of_mem h] at ht
        refine ⟨h, ?_⟩
        by_contra hle; push_neg at hle
        exact ht (ENNReal.ofReal_eq_zero.2 hle)
      · exact absurd (indicator_of_notMem h _) ht
    rw [lintegral_congr_ae hae]; simp
  have hlim := limsup_lintegral_le (μ := μ) bnd hFm (fun N => ae_of_all _ (hle_bnd N)) hfin
  refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt.2 bot_le), fun a ha => ?_⟩
  have h1 : limsup (fun N => ∫⁻ t, F N t ∂μ) atTop < a := by
    refine lt_of_le_of_lt (hlim.trans ?_) ha
    calc ∫⁻ t, limsup (fun N => F N t) atTop ∂μ ≤
        ∫⁻ t, (Ioc 0 T).indicator (fun t => ENNReal.ofReal (G t)) t ∂μ := lintegral_mono hls
      _ = 0 := hzero
  exact eventually_lt_of_limsup_lt h1

end ERR1
section ERR2
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

noncomputable def tauW (u u' : ℝ≥0) (j k : ℕ) : ℝ≥0 := u + ((k : ℝ≥0) / 2 ^ j) * (u' - u)

lemma tauW_le {u u' : ℝ≥0} (hu : u ≤ u') {j k : ℕ} (hk : k ≤ 2 ^ j) : tauW u u' j k ≤ u' := by
  unfold tauW
  have h1 : (k : ℝ≥0) / 2 ^ j ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  calc u + (k : ℝ≥0) / 2 ^ j * (u' - u) ≤ u + 1 * (u' - u) := by gcongr
    _ = u' := by rw [one_mul, add_tsub_cancel_of_le hu]

lemma tauW_approx {u u' : ℝ≥0} (hu : u ≤ u') {s : ℝ≥0} (hs : s ∈ Icc u u') :
    ∃ k : ℕ → ℕ, (∀ j, k j ≤ 2 ^ j) ∧ Tendsto (fun j => tauW u u' j (k j)) atTop (𝓝 s) := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (u' : ℝ) - u := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = (s : ℝ) - u := ⟨_, rfl⟩
  have hd : 0 ≤ d := by rw [hd_def]; exact sub_nonneg.2 (by exact_mod_cast hu)
  have he0 : 0 ≤ e := by rw [he_def]; exact sub_nonneg.2 (by exact_mod_cast hs.1)
  have hed : e ≤ d := by
    rw [he_def, hd_def]; have : (s:ℝ) ≤ u' := by exact_mod_cast hs.2
    linarith
  have hnn : ∀ j : ℕ, 0 ≤ (2:ℝ) ^ j * e / d := fun j =>
    div_nonneg (mul_nonneg (by positivity) he0) hd
  refine ⟨fun j => ⌊(2:ℝ) ^ j * e / d⌋₊, fun j => ?_, ?_⟩
  · apply Nat.floor_le_of_le
    rcases hd.eq_or_lt with h | h
    · rw [← h, div_zero]; positivity
    · rw [mul_div_assoc]; push_cast
      calc (2:ℝ) ^ j * (e / d) ≤ 2 ^ j * 1 := by gcongr; exact (div_le_one h).2 hed
        _ = 2 ^ j := mul_one _
  · rw [← NNReal.tendsto_coe]
    have hcoe : ∀ j : ℕ, ((tauW u u' j ⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ≥0) : ℝ) =
        u + (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) / 2 ^ j * d := by
      intro j; rw [hd_def]; simp [tauW, NNReal.coe_sub hu]
    simp_rw [hcoe]
    have hsu : (s : ℝ) = u + e := by rw [he_def]; ring
    have hb : ∀ j : ℕ, |(u : ℝ) + (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) / 2 ^ j * d - s| ≤ d / 2 ^ j := by
      intro j
      have h2j : (0:ℝ) < 2 ^ j := by positivity
      rcases hd.eq_or_lt with h | h
      · have he : e = 0 := le_antisymm (h ▸ hed) he0
        rw [hsu, he, ← h]; simp
      · obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) := ⟨_, rfl⟩
        rw [← hf]
        have h1 : f ≤ 2 ^ j * e / d := hf ▸ Nat.floor_le (hnn j)
        have h2 : 2 ^ j * e / d < f + 1 := hf ▸ Nat.lt_floor_add_one _
        rw [le_div_iff₀ h] at h1
        rw [div_lt_iff₀ h] at h2
        have k1 : f / 2 ^ j * d ≤ e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h2j]; linarith
        have k2 : e < f / 2 ^ j * d + d / 2 ^ j := by
          rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ h2j]; linarith
        rw [hsu, abs_le]
        constructor <;> linarith [div_nonneg hd h2j.le]
    have hlim : Tendsto (fun j : ℕ => d / 2 ^ j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul d
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      rw [div_pow, one_pow, mul_one_div]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun j => norm_nonneg _) (fun j => by rw [Real.norm_eq_abs]; exact hb j) hlim

lemma supE_meas (hR : Reg S) (c : ℝ) (T : ℝ≥0) :
    Measurable (fun ω => ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω))) := by
  have hfm : ∀ s : ℝ≥0, Measurable fun ω => ENNReal.ofReal (Real.exp (c * S.M s ω)) :=
    fun s => ((hR.Mmeas s).const_mul c).exp.ennreal_ofReal
  have heq : (fun ω => ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω))) =
      fun ω => ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
        ENNReal.ofReal (Real.exp (c * S.M (tauW 0 T j k) ω)) := by
    funext ω
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ => ?_) (iSup_le fun j => iSup_le fun k => ?_)
    · obtain ⟨k, hk, hlim⟩ := tauW_approx (zero_le (a := T)) hs
      have hcont : Continuous fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (c * S.M t ω)) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (hR.Mcont ω)))
      refine le_of_tendsto' ((hcont.tendsto s).comp hlim) fun j => ?_
      exact le_iSup_of_le j (le_iSup_of_le (⟨k j, Nat.lt_succ_of_le (hk j)⟩ : Fin (2 ^ j + 1)) le_rfl)
    · exact le_iSup_of_le (⟨tauW 0 T j k, zero_le (a := _),
        tauW_le (zero_le (a := T)) (Nat.lt_succ_iff.1 k.2)⟩ : Icc (0 : ℝ≥0) T) le_rfl
  rw [heq]
  exact Measurable.iSup fun j => Measurable.iSup fun k => hfm _

lemma M_extr (hR : Reg S) (T : ℝ≥0) (ω : Ω) :
    ∃ s1 ∈ Icc (0 : ℝ≥0) T, ∃ s2 ∈ Icc (0 : ℝ≥0) T,
      ∀ s ∈ Icc (0 : ℝ≥0) T, S.M s2 ω ≤ S.M s ω ∧ S.M s ω ≤ S.M s1 ω := by
  obtain ⟨s1, hs1, h1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le (a := T)))
    (hR.Mcont ω).continuousOn
  obtain ⟨s2, hs2, h2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := T)))
    (hR.Mcont ω).continuousOn
  exact ⟨s1, hs1, s2, hs2, fun s hs => ⟨h2 hs, h1 hs⟩⟩

lemma Y_le_expM (hR : Reg S) (hδ : 0 ≤ m.δ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) (ω : Ω) :
    Y m S x t ω ≤ x * Real.exp (S.M t ω) := by
  unfold Y
  have h0 := (sig_incr m hR ω (zero_le (a := t))).1
  have hz : sigSqInt m S 0 ω = 0 := by simp [sigSqInt]
  rw [hz, sub_zero] at h0
  have : 0 ≤ m.δ * (t : ℝ) := mul_nonneg hδ t.2
  gcongr
  linarith

lemma a_le_max (a : Fin 2 → ℝ) (j : Fin 2) : a j ≤ max (a 0) (a 1) := by
  fin_cases j <;> simp

lemma barrier_exp_le (hR : Reg S) (hδ : 0 ≤ m.δ) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j)
    {x : ℝ} (hx : 0 < x) (T : ℝ≥0) (ω : Ω) (s2 : ℝ≥0)
    (hs2 : ∀ s ∈ Icc (0 : ℝ≥0) T, S.M s2 ω ≤ S.M s ω) :
    Real.exp (barrier m S a x T ω) ≤ 1 + Real.exp (Real.log (max (a 0) (a 1) / x) + m.δ * T
      + smax m * T / 2) * Real.exp (- S.M s2 ω) := by
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2 :=
    ⟨_, rfl⟩
  rw [← hC0]
  have hb : barrier m S a x T ω ≤ max 0 (C0 - S.M s2 ω) := by
    refine barrier_le_of m hR a x T ω _ (le_max_left _ _) (fun u hu => ?_)
    refine le_trans ?_ (le_max_right _ _)
    unfold gB
    have h1 : Real.log (a (S.ε u ω) / x) ≤ Real.log (max (a 0) (a 1) / x) :=
      Real.log_le_log (div_pos (ha _) hx) (div_le_div_of_nonneg_right (a_le_max a _) hx.le)
    have h2 : sigSqInt m S u ω ≤ smax m * T := (sigSqInt_le m hR u ω).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (smax_nonneg m))
    have h3 : m.δ * (u : ℝ) ≤ m.δ * T := mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hδ
    have h4 := hs2 u ⟨zero_le (a := u), hu⟩
    rw [hC0]; linarith
  calc Real.exp (barrier m S a x T ω) ≤ Real.exp (max 0 (C0 - S.M s2 ω)) := Real.exp_le_exp.2 hb
    _ ≤ 1 + Real.exp C0 * Real.exp (- S.M s2 ω) := by
        rw [← Real.exp_add]
        rcases le_total 0 (C0 - S.M s2 ω) with h | h
        · rw [max_eq_right h, show C0 + -S.M s2 ω = C0 - S.M s2 ω by ring]; linarith
        · rw [max_eq_left h, Real.exp_zero]; linarith [Real.exp_pos (C0 + -S.M s2 ω)]

end ERR2

section ERR3
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma gridc0 (T : ℝ≥0) (N k : ℕ) : ((T * k / N : ℝ≥0) : ℝ) = (T : ℝ) * k / N := by
  push_cast; ring

lemma gridc1 (T : ℝ≥0) (N k : ℕ) :
    ((T * (k + 1) / N : ℝ≥0) : ℝ) = (T : ℝ) * ((k : ℝ) + 1) / N := by
  push_cast; ring

lemma gridle' (T : ℝ≥0) {N k : ℕ} (hk : k < N) : T * (k + 1) / N ≤ T := by
  have hN : (0 : ℝ≥0) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_iff₀ hN]
  have : (k : ℝ≥0) + 1 ≤ N := by exact_mod_cast hk
  calc T * ((k : ℝ≥0) + 1) ≤ T * N := by gcongr
    _ = _ := rfl

lemma err_path (hR : Reg S) (hρ : 0 ≤ m.ρ) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j) {x : ℝ}
    (hx : 0 < x) (hbI : IsControl S (barrier m S a x)) (T : ℝ≥0) (ω : Ω) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (barrier m S a x (T * (k + 1) / N) ω) - Real.exp (barrier m S a x (T * k / N) ω)) *
          max (X m S x (barrier m S a x) (T * (k + 1) / N) ω
            - a (S.ε (T * (k + 1) / N) ω)) 0) atTop (𝓝 0) := by
  set I := barrier m S a x with hIdef
  set μ := (F_mono hbI ω).stieltjesFunction.measure with hμ
  set G : ℝ → ℝ := fun t => Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω *
    max (X m S x I t.toNNReal ω - a (S.ε t.toNNReal ω)) 0 with hG
  have hG0 : ∀ t, 0 ≤ G t := fun t => mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Y_pos m x hx _ ω).le) (le_max_right _ _)
  obtain ⟨Mx, hMx0, hMx⟩ := X_bdd m hR hbI x ω T
  obtain ⟨Cy, hCy⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    ((Y_cont m hR x ω).comp continuous_real_toNNReal).continuousOn
  have hGb : ∀ t ∈ Ioc 0 (T : ℝ), G t ≤ 1 * Cy * Mx := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have h1 : Real.exp (-m.ρ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have h2 : Y m S x t.toNNReal ω ≤ Cy := (le_abs_self _).trans (hCy t ht')
    have h3 : max (X m S x I t.toNNReal ω - a (S.ε t.toNNReal ω)) 0 ≤ Mx :=
      max_le (by linarith [ha (S.ε t.toNNReal ω), le_abs_self (X m S x I t.toNNReal ω), hMx t ht'])
        hMx0
    exact mul_le_mul (mul_le_mul h1 h2 (Y_pos m x hx _ ω).le zero_le_one) h3 (le_max_right _ _)
      (mul_nonneg zero_le_one ((Y_pos m x hx _ ω).le.trans h2))
  have hrc : ∀ t ∈ Ioc 0 (T : ℝ), ContinuousWithinAt G (Ici t) t := by
    intro t ht
    have hY : Continuous fun s : ℝ => Y m S x s.toNNReal ω :=
      (Y_cont m hR x ω).comp continuous_real_toNNReal
    have hX : ContinuousWithinAt (fun s : ℝ => X m S x I s.toNNReal ω) (Ici t) t := by
      have he : (fun s : ℝ => X m S x I s.toNNReal ω) =
          fun s => Y m S x s.toNNReal ω * Real.exp (I s.toNNReal ω) := funext fun s => X_eq m x I _ ω
      rw [he]
      exact hY.continuousWithinAt.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (path_rc hbI ω t))
    have hA : ContinuousWithinAt (fun s : ℝ => a (S.ε s.toNNReal ω)) (Ici t) t := by
      obtain ⟨r, hr0, hr⟩ := eps_rc_real hR ω t
      refine (continuousWithinAt_const (b := a (S.ε t.toNNReal ω))).congr_of_eventuallyEq ?_ rfl
      filter_upwards [Ico_mem_nhdsGE (show t < t + r by linarith)] with s hs
      rw [hr s hs.1 hs.2]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.mul
      hY.continuousWithinAt).mul ((hX.sub hA).max continuousWithinAt_const)
  have hnull : μ {t | t ∈ Ioc 0 (T : ℝ) ∧ 0 < G t} = 0 := by
    have hfo := flat_off m hR ha hx hbI ω
    rw [expMeasure_eq hbI ω] at hfo
    refine measure_mono_null (fun t ht => ?_) hfo
    simp only [mem_setOf_eq] at ht ⊢
    refine ⟨ht.1.1.le, ?_⟩
    have h := ht.2
    simp only [hG] at h
    have h' : 0 < max (X m S x I t.toNNReal ω - a (S.ε t.toNNReal ω)) 0 :=
      pos_of_mul_pos_right h (mul_nonneg (Real.exp_pos _).le (Y_pos m x hx _ ω).le)
    rcases lt_max_iff.1 h' with h'' | h''
    · linarith
    · exact absurd h'' (lt_irrefl 0)
  have hmain := riemann_right_null μ G hG0 T T.2 _ hGb hrc hnull
  have hterm : ∀ (N k : ℕ), ENNReal.ofReal (G ((T : ℝ) * ((k : ℝ) + 1) / N)) *
      μ (Ioc ((T : ℝ) * k / N) ((T : ℝ) * ((k : ℝ) + 1) / N)) =
      ENNReal.ofReal (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) := by
    intro N k
    rw [← gridc0, ← gridc1, hμ, ← expMeasure_eq hbI ω, mu_Ioc hbI ω, F_coe, F_coe,
      ← ENNReal.ofReal_mul (hG0 _)]
    congr 1
    simp only [hG, Real.toNNReal_coe]
    ring
  simp_rw [hterm] at hmain
  have hfin : ∀ N, ∑ k ∈ Finset.range N,
      ENNReal.ofReal (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ≠ ⊤ :=
    fun N => ENNReal.sum_ne_top.2 fun k _ => ENNReal.ofReal_ne_top
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmain
  rw [ENNReal.toReal_zero] at this
  refine this.congr fun N => ?_
  simp only [Function.comp]
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ => ENNReal.toReal_ofReal ?_
  have hmono : I (T * k / N) ω ≤ I (T * (k + 1) / N) ω := hbI.2.2.1 ω (by gcongr; simp)
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Y_pos m x hx _ ω).le)
    (sub_nonneg.2 (Real.exp_le_exp.2 hmono))) (le_max_right _ _)

end ERR3

section ERR4
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma err_dom (hR : Reg S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {a : Fin 2 → ℝ} (ha : ∀ j, 0 < a j)
    {x : ℝ} (hx : 0 < x) (hbI : IsControl S (barrier m S a x)) (i : Fin 2) (T : ℝ≥0) (ω : Ω)
    (s1 s2 : ℝ≥0) (hs : ∀ s ∈ Icc (0 : ℝ≥0) T, S.M s2 ω ≤ S.M s ω ∧ S.M s ω ≤ S.M s1 ω) (N : ℕ) :
    ∑ k ∈ Finset.range N, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (barrier m S a x (T * (k + 1) / N) ω) - Real.exp (barrier m S a x (T * k / N) ω)) *
          max (X m S x (barrier m S a x) (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ≤
    2 * x ^ 2 * Real.exp (2 * S.M s1 ω) + x ^ 2 * Real.exp (2 * (Real.log (max (a 0) (a 1) / x)
      + m.δ * T + smax m * T / 2)) * (Real.exp (4 * S.M s1 ω) + Real.exp (-4 * S.M s2 ω)) := by
  set I := barrier m S a x with hIdef
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2 :=
    ⟨_, rfl⟩
  rw [← hC0]
  set E := Real.exp (I T ω) with hE
  set A := x * Real.exp (S.M s1 ω) with hA
  have hA0 : 0 ≤ A := by positivity
  have hE1 : 1 ≤ E := Real.one_le_exp (hbI.2.1 T ω)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  have hterm : ∀ k ∈ Finset.range N, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ≤
      A * (A * E) * (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hmono : I (T * k / N) ω ≤ I (T * (k + 1) / N) ω := hbI.2.2.1 ω (by gcongr; simp)
    set t' : ℝ≥0 := T * (k + 1) / N
    have ht' : t' ≤ T := gridle' T hk'
    have hΔ : 0 ≤ Real.exp (I t' ω) - Real.exp (I (T * k / N) ω) :=
      sub_nonneg.2 (Real.exp_le_exp.2 hmono)
    have hY : Y m S x t' ω ≤ A := (Y_le_expM m hR hδ hx t' ω).trans
      (by rw [hA]; gcongr; exact (hs t' ⟨zero_le (a := t'), ht'⟩).2)
    have hY0 : 0 ≤ Y m S x t' ω := (Y_pos m x hx t' ω).le
    have hX : max (X m S x I t' ω - a (S.ε t' ω)) 0 ≤ A * E := by
      refine max_le ?_ (by positivity)
      rw [X_eq m x I t' ω]
      have : Real.exp (I t' ω) ≤ E := Real.exp_le_exp.2 (hbI.2.2.1 ω ht')
      have := ha (S.ε t' ω)
      nlinarith [Real.exp_pos (I t' ω)]
    have he : Real.exp (-m.ρ * (t' : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [t'.2])
    have hind := ind_le (S := S) i ω
    have hind0 := ind_nn (S := S) i ω
    calc _ ≤ 1 * (1 * A * (Real.exp (I t' ω) - Real.exp (I (T * k / N) ω)) * (A * E)) := by
          gcongr
      _ = _ := by ring
  have htel : ∑ k ∈ Finset.range N, (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))
      ≤ E := by
    have h := Finset.sum_range_sub (fun k : ℕ => Real.exp (I (T * k / N) ω)) N
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [h]
    have hTN : T * (N : ℝ≥0) / N = T := by
      rw [mul_div_assoc, div_self (by exact_mod_cast hN.ne'), mul_one]
    rw [hTN]
    linarith [Real.exp_pos (I (T * ((0 : ℕ) : ℝ≥0) / N) ω)]
  have hbE := barrier_exp_le m hR hδ ha hx T ω s2 (fun s hs' => (hs s hs').1)
  rw [← hC0] at hbE
  calc _ ≤ ∑ k ∈ Finset.range N,
        A * (A * E) * (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) :=
        Finset.sum_le_sum hterm
    _ = A * (A * E) * ∑ k ∈ Finset.range N,
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) := by
        rw [Finset.mul_sum]
    _ ≤ A * (A * E) * E := by gcongr
    _ = A ^ 2 * E ^ 2 := by ring
    _ ≤ A ^ 2 * (1 + Real.exp C0 * Real.exp (-S.M s2 ω)) ^ 2 := by gcongr
    _ ≤ _ := by
        have e1 : A ^ 2 = x ^ 2 * Real.exp (2 * S.M s1 ω) := by
          rw [hA, mul_pow, ← Real.exp_nat_mul]; norm_num
        have e2 : Real.exp (2 * C0) = Real.exp C0 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have e3 : Real.exp (4 * S.M s1 ω) = Real.exp (2 * S.M s1 ω) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have e4 : Real.exp (-4 * S.M s2 ω) = Real.exp (-S.M s2 ω) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [e1, e2, e3, e4]
        have hp1 := Real.exp_pos (2 * S.M s1 ω)
        have hp2 := Real.exp_pos (-S.M s2 ω)
        have hp3 := Real.exp_pos C0
        have hx2 : 0 < x ^ 2 := by positivity
        -- (1+u)^2 ≤ 2 + 2u^2 and 2 p q^2 ≤ p^2 + q^4
        have k1 : (1 + Real.exp C0 * Real.exp (-S.M s2 ω)) ^ 2 ≤
            2 + 2 * (Real.exp C0 * Real.exp (-S.M s2 ω)) ^ 2 := by
          nlinarith [sq_nonneg (1 - Real.exp C0 * Real.exp (-S.M s2 ω))]
        have k2 : 2 * Real.exp (2 * S.M s1 ω) * Real.exp (-S.M s2 ω) ^ 2 ≤
            Real.exp (2 * S.M s1 ω) ^ 2 + Real.exp (-S.M s2 ω) ^ 4 := by
          nlinarith [sq_nonneg (Real.exp (2 * S.M s1 ω) - Real.exp (-S.M s2 ω) ^ 2)]
        have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hx2.le hp1.le)
        have k4 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hx2.le (pow_nonneg hp3.le 2))
        nlinarith [k3, k4]

end ERR4

section ERR5
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

theorem err_tendsto (hS : IsSetting m P S) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {a : Fin 2 → ℝ}
    (ha : ∀ j, 0 < a j) {x : ℝ} (hx : 0 < x) (hbI : IsControl S (barrier m S a x)) (i : Fin 2)
    (T : ℝ≥0) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (barrier m S a x (T * (k + 1) / N) ω) - Real.exp (barrier m S a x (T * k / N) ω)) *
          max (X m S x (barrier m S a x) (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P)
      atTop (𝓝 0) := by
  have hR := reg_of m P S hS
  haveI : IsProbabilityMeasure P := hS.1
  set I := barrier m S a x with hIdef
  set f : ℕ → ℕ → Ω → ℝ := fun N k ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω)) *
          max (X m S x I (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) with hf
  have hf0 : ∀ N k ω, 0 ≤ f N k ω := by
    intro N k ω
    have hmono : I (T * k / N) ω ≤ I (T * (k + 1) / N) ω := hbI.2.2.1 ω (by gcongr; simp)
    exact mul_nonneg (ind_nn (S := S) i ω) (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Y_pos m x hx _ ω).le) (sub_nonneg.2 (Real.exp_le_exp.2 hmono))) (le_max_right _ _))
  have hIm : ∀ t, Measurable (I t) := fun t => (hbI.1 t).mono (S.ℱ.le t) le_rfl
  have hYm : ∀ t, Measurable (Y m S x t) := fun t =>
    (Y_meas m hR x).comp (measurable_const.prodMk measurable_id)
  have hXm : ∀ t, Measurable (X m S x I t) := by
    intro t
    have : X m S x I t = fun ω => Y m S x t ω * Real.exp (I t ω) := funext fun ω => X_eq m x I t ω
    rw [this]; exact (hYm t).mul (hIm t).exp
  have hAm : ∀ t, Measurable fun ω => a (S.ε t ω) := fun t =>
    (Measurable.of_discrete (f := a)).comp ((hR.adapt t).mono (S.ℱ.le t) le_rfl)
  have hfm : ∀ N k, Measurable (f N k) := by
    intro N k
    exact ((ind_meas hR i).mono (S.ℱ.le 0) le_rfl).mul
      (((measurable_const.mul (hYm _)).mul ((hIm _).exp.sub (hIm _).exp)).mul
        (((hXm _).sub (hAm _)).max measurable_const))
  -- the dominating function
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = Real.log (max (a 0) (a 1) / x) + m.δ * T + smax m * T / 2 :=
    ⟨_, rfl⟩
  set Sp : ℝ → Ω → ℝ≥0∞ := fun c ω => ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω))
    with hSp
  set D : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (2 * x ^ 2) * Sp 2 ω +
    ENNReal.ofReal (x ^ 2 * Real.exp (2 * C0)) * (Sp 4 ω + Sp (-4) ω) with hD
  have hDb : ∀ N ω, ENNReal.ofReal (∑ k ∈ Finset.range N, f N k ω) ≤ D ω := by
    intro N ω
    obtain ⟨s1, hs1, s2, hs2, hs⟩ := M_extr hR T ω
    have h := err_dom m hR hδ hρ ha hx hbI i T ω s1 s2 hs N
    rw [← hC0] at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    have p1 : (0:ℝ) ≤ 2 * x ^ 2 := by positivity
    have p2 : (0:ℝ) ≤ x ^ 2 * Real.exp (2 * C0) := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul p1,
      ENNReal.ofReal_mul p2, ENNReal.ofReal_add (by positivity) (by positivity)]
    have q : ∀ c (s : ℝ≥0), s ∈ Icc (0 : ℝ≥0) T →
        ENNReal.ofReal (Real.exp (c * S.M s ω)) ≤ Sp c ω := fun c s hs =>
      le_iSup (fun s : Icc (0 : ℝ≥0) T => ENNReal.ofReal (Real.exp (c * S.M s ω))) ⟨s, hs⟩
    show _ ≤ ENNReal.ofReal (2 * x ^ 2) * Sp 2 ω +
      ENNReal.ofReal (x ^ 2 * Real.exp (2 * C0)) * (Sp 4 ω + Sp (-4) ω)
    gcongr
    · exact q 2 s1 hs1
    · exact q 4 s1 hs1
    · exact q (-4) s2 hs2
  have hSfin : ∀ c, ∫⁻ ω, Sp c ω ∂P ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exp_sup_bound m P S hS c T)
  have hDfin : ∫⁻ ω, D ω ∂P ≠ ⊤ := by
    have e1 : ∫⁻ ω, D ω ∂P = ∫⁻ ω, ENNReal.ofReal (2 * x ^ 2) * Sp 2 ω ∂P +
        ∫⁻ ω, ENNReal.ofReal (x ^ 2 * Real.exp (2 * C0)) * (Sp 4 ω + Sp (-4) ω) ∂P :=
      lintegral_add_left ((supE_meas hR 2 T).const_mul _) _
    have e2 : ∫⁻ ω, ENNReal.ofReal (2 * x ^ 2) * Sp 2 ω ∂P =
        ENNReal.ofReal (2 * x ^ 2) * ∫⁻ ω, Sp 2 ω ∂P :=
      lintegral_const_mul (f := fun ω => Sp 2 ω) _ (supE_meas hR 2 T)
    have e3 : ∫⁻ ω, ENNReal.ofReal (x ^ 2 * Real.exp (2 * C0)) * (Sp 4 ω + Sp (-4) ω) ∂P =
        ENNReal.ofReal (x ^ 2 * Real.exp (2 * C0)) * ∫⁻ ω, (Sp 4 ω + Sp (-4) ω) ∂P :=
      lintegral_const_mul (f := fun ω => Sp 4 ω + Sp (-4) ω) _
        ((supE_meas hR 4 T).add (supE_meas hR (-4) T))
    have e4 : ∫⁻ ω, (Sp 4 ω + Sp (-4) ω) ∂P = ∫⁻ ω, Sp 4 ω ∂P + ∫⁻ ω, Sp (-4) ω ∂P :=
      lintegral_add_left (supE_meas hR 4 T) _
    rw [e1, e2, e3, e4]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSfin 2),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hSfin 4, hSfin (-4)⟩)⟩
  have hlin : ∀ N k, k ∈ Finset.range N → ∫⁻ ω, ENNReal.ofReal (f N k ω) ∂P ≠ ⊤ := by
    intro N k hk
    refine ne_top_of_le_ne_top hDfin (lintegral_mono fun ω => ?_)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hDb N ω)
    exact Finset.single_le_sum (fun j _ => hf0 N j ω) hk
  have hsum : ∀ N, ∑ k ∈ Finset.range N, ∫ ω, f N k ω ∂P =
      (∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range N, f N k ω) ∂P).toReal := by
    intro N
    rw [Finset.sum_congr rfl (fun k _ => integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (hf0 N k)) (hfm N k).aestronglyMeasurable), ← ENNReal.toReal_sum (hlin N),
      ← lintegral_finset_sum _ (fun k _ => (hfm N k).ennreal_ofReal)]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hf0 N k ω)]
  have hlim : ∀ ω, Tendsto (fun N => ENNReal.ofReal (∑ k ∈ Finset.range N, f N k ω)) atTop
      (𝓝 0) := by
    intro ω
    have h := (tendsto_const_nhds (x := (if S.ε 0 ω = i then (1 : ℝ) else 0))).mul
      (err_path m hR hρ ha hx hbI T ω)
    rw [mul_zero] at h
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun N => ?_
    show ENNReal.ofReal (_ * _) = _
    rw [Finset.mul_sum]
  have hdct := tendsto_lintegral_of_dominated_convergence D
    (fun N => (Finset.measurable_sum _ fun k _ => hfm N k).ennreal_ofReal)
    (fun N => ae_of_all _ (hDb N)) hDfin (ae_of_all _ hlim)
  rw [lintegral_zero] at hdct
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdct
  rw [ENNReal.toReal_zero] at this
  exact this.congr fun N => (hsum N).symm

end ERR5

end MFIrrevOS

open MFIrrevOS MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) (T : ℝ≥0) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
        (Real.exp (barrier m S a x (T * (k + 1) / N) ω) - Real.exp (barrier m S a x (T * k / N) ω)) *
          max (X m S x (barrier m S a x) (T * (k + 1) / N) ω - a (S.ε (T * (k + 1) / N) ω)) 0) ∂P)
      atTop (𝓝 0) :=
  err_tendsto m hS hδ.le hρ.le ha hx (barrier_isControl m P S hS a x) i T
