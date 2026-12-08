-- Prove2me | solution 1 for MFIrrev.Equilibrium.tail_riemann_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:54:13.257354+00:00
-- url     : https://prove2.me/submissions/51f818a4-6241-4002-9048-6cbaf36f720a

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
end MFIrrevOS

open MFIrrevOS MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 ≤ m.δ) (hρ : 0 ≤ m.ρ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (x : ℝ) (hx : 0 ≤ x) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I) (V : Ω → ℝ) (hVm : Measurable[S.ℱ 0] V)
    (hV0 : ∀ ω, 0 ≤ V ω) (hfin : ∀ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (V ω * X m S x I s ω ^ 2) ∂P ≠ ⊤)
    (n : ℝ) (hn : 0 < n) (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N)
    (h2 : Real.exp (2 * m.δ * (T / N)) ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (V ω) * ∑ k ∈ Finset.range N,
      ENNReal.ofReal (T / N) * ENNReal.ofReal (Real.exp (-m.ρ * (T * k / N)) *
        (if n < X m S x I (T * k / N).toNNReal ω then X m S x I (T * k / N).toNNReal ω ^ 2 else 0)) ∂P ≤
    ENNReal.ofReal (4 * Real.exp (m.ρ * (T / N))) *
      ∫⁻ ω, ENNReal.ofReal (V ω) * (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.exp (-m.ρ * t) *
        (if n / 2 < X m S x I t.toNNReal ω then X m S x I t.toNNReal ω ^ 2 else 0))) ∂P :=
  tail_riemann_up m hS hδ hρ hI x hx V hVm hV0 hfin n hn T hT N hN h2
