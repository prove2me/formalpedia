-- Prove2me | solution 1 for MFIrrev.Equilibrium.barrier_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:51:00.610173+00:00
-- url     : https://prove2.me/submissions/88809aa6-9b5a-4b02-9d15-5abae5dfd270

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral
import Theorems.hex_9c.hex_7a.Thm_MFIrrev_Equilibrium_window_exp_sup

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevSM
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


/-- dyadic grid point `u + (k / 2^j)(u' - u)` -/
noncomputable def tau (u u' : ℝ≥0) (j k : ℕ) : ℝ≥0 := u + ((k : ℝ≥0) / 2 ^ j) * (u' - u)

lemma tau_mono (u u' : ℝ≥0) (j : ℕ) : Monotone (tau u u' j) := fun a b hab => by
  unfold tau
  have : (a : ℝ≥0) ≤ b := by exact_mod_cast hab
  gcongr

lemma tau_zero (u u' : ℝ≥0) (j : ℕ) : tau u u' j 0 = u := by simp [tau]

lemma tau_le {u u' : ℝ≥0} (hu : u ≤ u') {j k : ℕ} (hk : k ≤ 2 ^ j) : tau u u' j k ≤ u' := by
  unfold tau
  have h1 : (k : ℝ≥0) / 2 ^ j ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  calc u + (k : ℝ≥0) / 2 ^ j * (u' - u) ≤ u + 1 * (u' - u) := by gcongr
    _ = u' := by rw [one_mul, add_tsub_cancel_of_le hu]

lemma tau_double (u u' : ℝ≥0) (j k : ℕ) : tau u u' (j + 1) (2 * k) = tau u u' j k := by
  unfold tau
  congr 2
  rw [pow_succ, Nat.cast_mul, Nat.cast_two, mul_comm (2:ℝ≥0) (k : ℝ≥0),
    mul_div_mul_right _ _ (two_ne_zero)]

lemma tau_approx {u u' : ℝ≥0} (hu : u ≤ u') {s : ℝ≥0} (hs : s ∈ Icc u u') :
    ∃ k : ℕ → ℕ, (∀ j, k j ≤ 2 ^ j) ∧ Tendsto (fun j => tau u u' j (k j)) atTop (𝓝 s) := by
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
    have hcoe : ∀ j : ℕ, ((tau u u' j ⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ≥0) : ℝ) =
        u + (⌊(2:ℝ) ^ j * e / d⌋₊ : ℝ) / 2 ^ j * d := by
      intro j; rw [hd_def]; simp [tau, NNReal.coe_sub hu]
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


lemma M_adapt (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (t : ℝ≥0) :
    Measurable[S.ℱ t] (S.M t) := by
  have h1 := ((ito_exp_martingale m P S hS 1).1 t).measurable
  have h2 := ((ito_exp_martingale m P S hS 2).1 t).measurable
  have e : S.M t = fun ω => 2 * Real.log (Real.exp (1 * S.M t ω - 1 ^ 2 / 2 * sigSqInt m S t ω)) -
      Real.log (Real.exp (2 * S.M t ω - 2 ^ 2 / 2 * sigSqInt m S t ω)) / 2 := by
    funext ω; rw [Real.log_exp, Real.log_exp]; ring
  rw [e]
  exact (h1.log.const_mul 2).sub (h2.log.div_const 2)

/-- `W_s = δ s + Σ_s / 2 - M_s` -/
noncomputable def W (m : Params) (S : Setting Ω) (s : ℝ≥0) (ω : Ω) : ℝ :=
  m.δ * s + sigSqInt m S s ω / 2 - S.M s ω

lemma W_cont (m : Params) {S : Setting Ω} (hR : Reg S) (ω : Ω) : Continuous fun s => W m S s ω := by
  unfold W
  exact ((continuous_const.mul NNReal.continuous_coe).add
    ((sigSqInt_cont m hR ω).div_const 2)).sub (hR.Mcont ω)

lemma W_zero (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (ω : Ω) :
    W m S 0 ω = 0 := by
  unfold W
  simp [sigSqInt, hS.2.2.2.2.2.2.2.2.2 ω]

lemma X_bd (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (T : ℝ≥0) (ω : Ω) :
    ∃ s ∈ Icc (0 : ℝ≥0) T, X m S x (barrier m S a x) T ω ^ 2 ≤
      (max x (max (a 0) (a 1))) ^ 2 * Real.exp (2 * (W m S s ω - W m S T ω)) := by
  have hR := reg_of m P S hS
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0:ℝ≥0) ≤ T))
    (W_cont m hR ω).continuousOn
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = max x (max (a 0) (a 1)) := ⟨_, rfl⟩
  rw [← hA0]
  have hA0x : x ≤ A0 := hA0 ▸ le_max_left _ _
  have haA : ∀ j, a j ≤ A0 := fun j => by
    rw [hA0]; fin_cases j
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hlog0 : 0 ≤ Real.log (A0 / x) := Real.log_nonneg ((one_le_div hx).2 hA0x)
  have hmax' : ∀ r ∈ Icc (0 : ℝ≥0) T, W m S r ω ≤ W m S s ω := fun r hr => isMaxOn_iff.1 hmax r hr
  have hbar : barrier m S a x T ω ≤ Real.log (A0 / x) + W m S s ω := by
    unfold barrier
    refine max_le ?_ ?_
    · have := hmax' 0 ⟨le_rfl, zero_le⟩
      rw [W_zero m hS] at this
      linarith
    · haveI : Nonempty (Icc (0:ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
      refine ciSup_le fun r => ?_
      have h1 : Real.log (a (S.ε r ω) / x) ≤ Real.log (A0 / x) :=
        Real.log_le_log (div_pos (ha _) hx) (div_le_div_of_nonneg_right (haA _) hx.le)
      have h2 := hmax' r r.2
      have e : W m S r ω = m.δ * ((r : ℝ≥0) : ℝ) + sigSqInt m S r ω / 2 - S.M r ω := rfl
      linarith
  refine ⟨s, hs, ?_⟩
  have hA0pos : 0 < A0 := hx.trans_le hA0x
  have hX : X m S x (barrier m S a x) T ω ≤ A0 * Real.exp (W m S s ω - W m S T ω) := by
    unfold X
    have e : -(m.δ * T + sigSqInt m S T ω / 2) + S.M T ω = -W m S T ω := by unfold W; ring
    rw [e]
    calc x * Real.exp (-W m S T ω + barrier m S a x T ω)
        ≤ x * Real.exp (-W m S T ω + (Real.log (A0 / x) + W m S s ω)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hx.le
      _ = A0 * Real.exp (W m S s ω - W m S T ω) := by
          rw [show -W m S T ω + (Real.log (A0 / x) + W m S s ω) =
              Real.log (A0 / x) + (W m S s ω - W m S T ω) by ring, Real.exp_add,
            Real.exp_log (div_pos hA0pos hx)]
          field_simp
  have hX0 : 0 ≤ X m S x (barrier m S a x) T ω := by
    unfold X; exact mul_nonneg hx.le (Real.exp_pos _).le
  calc X m S x (barrier m S a x) T ω ^ 2 ≤ (A0 * Real.exp (W m S s ω - W m S T ω)) ^ 2 :=
        pow_le_pow_left₀ hX0 hX 2
    _ = A0 ^ 2 * Real.exp (2 * (W m S s ω - W m S T ω)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma win_pt (m : Params) (hδ : 0 ≤ m.δ) {S : Setting Ω} (hR : Reg S) {α β T s : ℝ≥0}
    (hαs : α ≤ s) (hsβ : s ≤ β) (hβT : β ≤ T) (ω : Ω) :
    Real.exp (2 * (W m S s ω - W m S T ω)) ≤
      Real.exp ((smax m - 2 * m.δ) * ((T : ℝ) - β)) *
      (Real.exp (2 * S.M T ω - 2 ^ 2 / 2 * sigSqInt m S T ω) /
        Real.exp (2 * S.M β ω - 2 ^ 2 / 2 * sigSqInt m S β ω)) *
      (Real.exp (4 * (S.M β ω - S.M α ω)) + Real.exp (-4 * (S.M s ω - S.M α ω))) := by
  obtain ⟨_, hS2⟩ := sig_incr m hR ω hβT
  obtain ⟨hS3, _⟩ := sig_incr m hR ω hsβ
  have hsβ' : (s : ℝ) ≤ β := by exact_mod_cast hsβ
  have key : Real.exp (2 * (W m S s ω - W m S T ω)) =
      Real.exp (2 * (W m S s ω - W m S β ω)) *
      (Real.exp ((sigSqInt m S T ω - sigSqInt m S β ω) - 2 * m.δ * ((T : ℝ) - β)) *
        (Real.exp (2 * S.M T ω - 2 ^ 2 / 2 * sigSqInt m S T ω) /
          Real.exp (2 * S.M β ω - 2 ^ 2 / 2 * sigSqInt m S β ω))) := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold W; ring
  have k2 : Real.exp (2 * (W m S s ω - W m S β ω)) ≤
      Real.exp (4 * (S.M β ω - S.M α ω)) + Real.exp (-4 * (S.M s ω - S.M α ω)) := by
    have h1 : Real.exp (2 * (W m S s ω - W m S β ω)) ≤
        Real.exp (2 * (S.M β ω - S.M α ω)) * Real.exp (-2 * (S.M s ω - S.M α ω)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      unfold W
      have : m.δ * (s : ℝ) ≤ m.δ * β := mul_le_mul_of_nonneg_left hsβ' hδ
      linarith
    have e1 : Real.exp (4 * (S.M β ω - S.M α ω)) = Real.exp (2 * (S.M β ω - S.M α ω)) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have e2 : Real.exp (-4 * (S.M s ω - S.M α ω)) = Real.exp (-2 * (S.M s ω - S.M α ω)) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e1, e2]
    nlinarith [sq_nonneg (Real.exp (2 * (S.M β ω - S.M α ω)) - Real.exp (-2 * (S.M s ω - S.M α ω))),
      Real.exp_pos (2 * (S.M β ω - S.M α ω)), Real.exp_pos (-2 * (S.M s ω - S.M α ω))]
  have k3 : Real.exp ((sigSqInt m S T ω - sigSqInt m S β ω) - 2 * m.δ * ((T : ℝ) - β)) ≤
      Real.exp ((smax m - 2 * m.δ) * ((T : ℝ) - β)) := by
    apply Real.exp_le_exp.2; nlinarith
  rw [key]
  have hq : 0 ≤ Real.exp (2 * S.M T ω - 2 ^ 2 / 2 * sigSqInt m S T ω) /
      Real.exp (2 * S.M β ω - 2 ^ 2 / 2 * sigSqInt m S β ω) := by positivity
  calc _ ≤ (Real.exp (4 * (S.M β ω - S.M α ω)) + Real.exp (-4 * (S.M s ω - S.M α ω))) *
        (Real.exp ((smax m - 2 * m.δ) * ((T : ℝ) - β)) *
          (Real.exp (2 * S.M T ω - 2 ^ 2 / 2 * sigSqInt m S T ω) /
            Real.exp (2 * S.M β ω - 2 ^ 2 / 2 * sigSqInt m S β ω))) :=
        mul_le_mul k2 (mul_le_mul_of_nonneg_right k3 hq) (by positivity) (by positivity)
    _ = _ := by ring

lemma geom_bd (δ v T : ℝ) (hδ : 0 < δ) (hv : 0 ≤ v) (hT : 0 ≤ T) (N : ℕ) (hN : (N : ℝ) ≤ T)
    (β : ℕ → ℝ) (hβnn : ∀ n, 0 ≤ β n) (hβ0 : ∀ n, β n ≤ T) (hβ1 : ∀ n, β n ≤ n + 1) :
    ∑ n ∈ Finset.range (N + 1), Real.exp ((v - 2 * δ) * (T - β n)) ≤
      Real.exp (2 * δ) / (1 - Real.exp (-2 * δ)) * Real.exp (v * T) := by
  set r := Real.exp (-2 * δ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.2 (show -2 * δ < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hterm : ∀ n ∈ Finset.range (N + 1), Real.exp ((v - 2 * δ) * (T - β n)) ≤
      Real.exp (v * T) * Real.exp (2 * δ) * r ^ (N - n) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hc : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := Nat.cast_sub hnN
    rw [hc]
    have h1 : 0 ≤ T - β n := by linarith [hβ0 n]
    have h2 : v * (T - β n) ≤ v * T := mul_le_mul_of_nonneg_left (by linarith [hβnn n]) hv
    have h3 : (N : ℝ) - n - 1 ≤ T - β n := by linarith [hβ1 n]
    nlinarith
  have hgeom : ∑ n ∈ Finset.range (N + 1), r ^ (N - n) ≤ 1 / (1 - r) := by
    have := Finset.sum_range_reflect (fun k => r ^ k) (N + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, geom_sum_eq hr1.ne]
    rw [show (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) by
      rw [← neg_sub, ← neg_sub 1 r, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (N + 1)]) (by linarith)
  calc ∑ n ∈ Finset.range (N + 1), Real.exp ((v - 2 * δ) * (T - β n))
      ≤ ∑ n ∈ Finset.range (N + 1), Real.exp (v * T) * Real.exp (2 * δ) * r ^ (N - n) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (v * T) * Real.exp (2 * δ) * ∑ n ∈ Finset.range (N + 1), r ^ (N - n) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (v * T) * Real.exp (2 * δ) * (1 / (1 - r)) := by gcongr
    _ = _ := by ring

theorem sm_main (m : Params) (hδ : 0 < m.δ) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ C : ℝ, ∀ T : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂(Pcond P S i) ≤
        ENNReal.ofReal (C * Real.exp (2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * T)) := by
  have hP : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  have hv : 0 ≤ smax m := smax_nonneg m
  have hsm : smax m = max (m.σ 0 ^ 2) (m.σ 1 ^ 2) := rfl
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = max x (max (a 0) (a 1)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 5 * Real.exp (4 ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.exp (2 * m.δ) / (1 - Real.exp (-2 * m.δ)) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]; apply div_nonneg (Real.exp_pos _).le
    have := Real.exp_lt_exp.2 (show -2 * m.δ < 0 by linarith)
    rw [Real.exp_zero] at this; linarith
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = A0 ^ 2 * (2 * K) * G := ⟨_, rfl⟩
  have hp0 : P (S.ε 0 ⁻¹' {i}) ≠ 0 := (hS.2.2.2.2.1 i).ne'
  refine ⟨(P (S.ε 0 ⁻¹' {i}))⁻¹.toReal * C0, fun T => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ,
      Z = fun t ω => Real.exp (2 * S.M t ω - 2 ^ 2 / 2 * sigSqInt m S t ω) := ⟨_, rfl⟩
  have hZe : ∀ t ω, Real.exp (2 * S.M t ω - 2 ^ 2 / 2 * sigSqInt m S t ω) = Z t ω :=
    fun t ω => by rw [hZ]
  have hZpos : ∀ t ω, 0 < Z t ω := fun t ω => by rw [hZ]; exact Real.exp_pos _
  have hZad : ∀ t, Measurable[S.ℱ t] (Z t) := fun t => by
    rw [hZ]; exact ((ito_exp_martingale m P S hS 2).1 t).measurable
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ≥0, α = fun n : ℕ => min (n : ℝ≥0) T := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ≥0, β = fun n : ℕ => min ((n : ℝ≥0) + 1) T := ⟨_, rfl⟩
  have hαβ : ∀ n, α n ≤ β n := fun n => by
    rw [hα, hβ]; exact min_le_min le_self_add le_rfl
  have hβα1 : ∀ n, β n ≤ α n + 1 := fun n => by
    rw [hα, hβ]; dsimp only; rw [← min_add_add_right]; exact min_le_min le_rfl le_self_add
  have hβT : ∀ n, β n ≤ T := fun n => by rw [hβ]; exact min_le_right _ _
  have hβn : ∀ n, β n ≤ (n : ℝ≥0) + 1 := fun n => by rw [hβ]; exact min_le_left _ _
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Ω → ℝ≥0∞, D = fun n ω => ⨆ j, ⨆ k : Fin (2 ^ j + 1),
      ENNReal.ofReal (Real.exp (-4 * (S.M (tau (α n) (β n) j k) ω - S.M (α n) ω))) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Ω → ℝ≥0∞, V = fun n ω =>
      ENNReal.ofReal (Real.exp (4 * (S.M (β n) ω - S.M (α n) ω))) + D n ω := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ,
      e = fun n => Real.exp ((smax m - 2 * m.δ) * ((T : ℝ) - β n)) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 ≤ e n := fun n => by rw [he]; exact (Real.exp_pos _).le
  have hMβ : ∀ n {t : ℝ≥0}, t ≤ β n → Measurable[S.ℱ (β n)] (S.M t) := fun n t ht =>
    (M_adapt m hS t).mono (S.ℱ.mono ht) le_rfl
  have hDad : ∀ n, Measurable[S.ℱ (β n)] (D n) := fun n => by
    rw [hD]; dsimp only
    exact Measurable.iSup fun j => Measurable.iSup fun k =>
      (((hMβ n (tau_le (hαβ n) (Nat.lt_succ_iff.1 k.2))).sub (hMβ n (hαβ n))).const_mul
        (-4)).exp.ennreal_ofReal
  have hVad : ∀ n, Measurable[S.ℱ (β n)] (V n) := fun n => by
    rw [hV]; dsimp only
    exact ((((hMβ n le_rfl).sub (hMβ n (hαβ n))).const_mul 4).exp.ennreal_ofReal).add (hDad n)
  have hUad : ∀ n, Measurable[S.ℱ (β n)]
      (fun ω => V n ω * ENNReal.ofReal (1 / Z (β n) ω)) := fun n =>
    (hVad n).mul ((hZad (β n)).const_div 1).ennreal_ofReal
  have hBm : ∀ n, Measurable fun ω => ENNReal.ofReal (e n) *
      ((V n ω * ENNReal.ofReal (1 / Z (β n) ω)) * ENNReal.ofReal (Z T ω)) := fun n =>
    (((hUad n).mono (S.ℱ.le _) le_rfl).mul
      ((hZad T).mono (S.ℱ.le T) le_rfl).ennreal_ofReal).const_mul _
  -- pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ≤
      ENNReal.ofReal (A0 ^ 2) * ∑ n ∈ Finset.range (⌊T⌋₊ + 1),
        ENNReal.ofReal (e n) * ((V n ω * ENNReal.ofReal (1 / Z (β n) ω)) *
          ENNReal.ofReal (Z T ω)) := by
    intro ω
    obtain ⟨s, hs, hX⟩ := X_bd m hS a ha x hx T ω
    rw [← hA0] at hX
    obtain ⟨n0, hn0d⟩ : ∃ n0, n0 = ⌊s⌋₊ := ⟨_, rfl⟩
    have hn0 : n0 ∈ Finset.range (⌊T⌋₊ + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (hn0d ▸ Nat.floor_le_floor hs.2))
    have hαs : α n0 ≤ s := by
      rw [hα]; exact (min_le_left _ _).trans (hn0d ▸ Nat.floor_le (zero_le))
    have hsβ : s ≤ β n0 := by
      rw [hβ]; exact le_min (hn0d ▸ (Nat.lt_floor_add_one s).le) hs.2
    have hw := win_pt m hδ.le hR hαs hsβ (hβT n0) ω
    simp only [hZe] at hw
    have hDs : ENNReal.ofReal (Real.exp (-4 * (S.M s ω - S.M (α n0) ω))) ≤ D n0 ω := by
      obtain ⟨k, hk, hlim⟩ := tau_approx (hαβ n0) ⟨hαs, hsβ⟩
      have hcont : Continuous fun t => ENNReal.ofReal (Real.exp (-4 * (S.M t ω - S.M (α n0) ω))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul ((hR.Mcont ω).sub continuous_const)))
      refine le_of_tendsto' ((hcont.tendsto s).comp hlim) fun j => ?_
      rw [hD]
      exact le_trans (le_iSup (fun k' : Fin (2 ^ j + 1) => ENNReal.ofReal
          (Real.exp (-4 * (S.M (tau (α n0) (β n0) j k') ω - S.M (α n0) ω))))
          ⟨k j, Nat.lt_succ_of_le (hk j)⟩)
        (le_iSup (fun j => ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal
          (Real.exp (-4 * (S.M (tau (α n0) (β n0) j k) ω - S.M (α n0) ω)))) j)
    obtain ⟨E4, hE4⟩ : ∃ r, r = Real.exp (4 * (S.M (β n0) ω - S.M (α n0) ω)) := ⟨_, rfl⟩
    obtain ⟨Em, hEm⟩ : ∃ r, r = Real.exp (-4 * (S.M s ω - S.M (α n0) ω)) := ⟨_, rfl⟩
    rw [← hE4, ← hEm] at hw
    rw [← hEm] at hDs
    have hE40 : 0 ≤ E4 := by rw [hE4]; exact (Real.exp_pos _).le
    have hEm0 : 0 ≤ Em := by rw [hEm]; exact (Real.exp_pos _).le
    have hZb := hZpos (β n0) ω
    have hZT := hZpos T ω
    have hV0 : V n0 ω = ENNReal.ofReal E4 + D n0 ω := by rw [hV, hE4]
    calc ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2)
        ≤ ENNReal.ofReal (A0 ^ 2 * (e n0 * ((E4 + Em) * (1 / Z (β n0) ω) * Z T ω))) := by
          apply ENNReal.ofReal_le_ofReal
          refine hX.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          rw [he]; refine hw.trans (le_of_eq ?_); ring
      _ = ENNReal.ofReal (A0 ^ 2) * (ENNReal.ofReal (e n0) *
            ((ENNReal.ofReal E4 + ENNReal.ofReal Em) * ENNReal.ofReal (1 / Z (β n0) ω) *
              ENNReal.ofReal (Z T ω))) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (he0 n0),
            ENNReal.ofReal_mul (show 0 ≤ (E4 + Em) * (1 / Z (β n0) ω) by positivity),
            ENNReal.ofReal_mul (show 0 ≤ E4 + Em by positivity), ENNReal.ofReal_add hE40 hEm0]
      _ ≤ ENNReal.ofReal (A0 ^ 2) * (ENNReal.ofReal (e n0) *
            ((V n0 ω * ENNReal.ofReal (1 / Z (β n0) ω)) * ENNReal.ofReal (Z T ω))) := by
          rw [hV0]; gcongr
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun n => ENNReal.ofReal (e n) *
            ((V n ω * ENNReal.ofReal (1 / Z (β n) ω)) * ENNReal.ofReal (Z T ω)))
            (fun _ _ => zero_le) hn0
  -- integral of each window term
  have hint : ∀ n, ∫⁻ ω, ENNReal.ofReal (e n) * ((V n ω * ENNReal.ofReal (1 / Z (β n) ω)) *
      ENNReal.ofReal (Z T ω)) ∂P ≤ ENNReal.ofReal (e n) * ENNReal.ofReal (2 * K) := by
    intro n
    have hm : Measurable fun ω => V n ω * ENNReal.ofReal (1 / Z (β n) ω) * ENNReal.ofReal (Z T ω) :=
      ((hUad n).mono (S.ℱ.le _) le_rfl).mul ((hZad T).mono (S.ℱ.le T) le_rfl).ennreal_ofReal
    rw [lintegral_const_mul _ hm]
    gcongr
    have h1 := exp_mart_lintegral m P S hS 2 (hβT n) _ (hUad n)
    simp only [hZe] at h1
    rw [h1]
    have h2 : ∀ ω, V n ω * ENNReal.ofReal (1 / Z (β n) ω) * ENNReal.ofReal (Z (β n) ω) = V n ω := by
      intro ω
      have := hZpos (β n) ω
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
        inv_mul_cancel₀ this.ne', ENNReal.ofReal_one, mul_one]
    simp_rw [h2]
    have w1 := window_exp_sup m P S hS 4 (hαβ n) (hβα1 n)
    have w2 := window_exp_sup m P S hS (-4) (hαβ n) (hβα1 n)
    rw [← hK] at w1
    rw [neg_sq, ← hK] at w2
    have hE4m : Measurable fun ω => ENNReal.ofReal (Real.exp (4 * (S.M (β n) ω - S.M (α n) ω))) :=
      (((hR.Mmeas _).sub (hR.Mmeas _)).const_mul 4).exp.ennreal_ofReal
    rw [hV]; dsimp only
    rw [lintegral_add_left hE4m, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, two_mul]
    gcongr
    · refine le_trans (lintegral_mono fun ω => ?_) w1
      exact le_iSup (fun s : Icc (α n) (β n) =>
        ENNReal.ofReal (Real.exp (4 * (S.M s ω - S.M (α n) ω)))) ⟨β n, hαβ n, le_rfl⟩
    · refine le_trans (lintegral_mono fun ω => ?_) w2
      rw [hD]; dsimp only
      refine iSup_le fun j => iSup_le fun k => ?_
      exact le_iSup (fun s : Icc (α n) (β n) =>
        ENNReal.ofReal (Real.exp (-4 * (S.M s ω - S.M (α n) ω))))
        ⟨tau (α n) (β n) j k, (tau_zero (α n) (β n) j).symm.le.trans
          (tau_mono _ _ j (Nat.zero_le _)), tau_le (hαβ n) (Nat.lt_succ_iff.1 k.2)⟩
  -- sum of the geometric weights
  have hgeom := geom_bd m.δ (smax m) T hδ hv T.2 ⌊T⌋₊
    (by have := Nat.floor_le (zero_le : (0:ℝ≥0) ≤ T); exact_mod_cast this)
    (fun n => (β n : ℝ)) (fun n => (β n).2) (fun n => by exact_mod_cast hβT n)
    (fun n => by have := hβn n; exact_mod_cast this)
  rw [← hG] at hgeom
  have hPbound : ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂P ≤
      ENNReal.ofReal (C0 * Real.exp (2 * smax m * T)) := by
    calc ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (A0 ^ 2) * ∑ n ∈ Finset.range (⌊T⌋₊ + 1),
            ENNReal.ofReal (e n) * ((V n ω * ENNReal.ofReal (1 / Z (β n) ω)) *
              ENNReal.ofReal (Z T ω)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (A0 ^ 2) * ∑ n ∈ Finset.range (⌊T⌋₊ + 1),
            ∫⁻ ω, ENNReal.ofReal (e n) * ((V n ω * ENNReal.ofReal (1 / Z (β n) ω)) *
              ENNReal.ofReal (Z T ω)) ∂P := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun n _ => hBm n),
            lintegral_finset_sum _ fun n _ => hBm n]
      _ ≤ ENNReal.ofReal (A0 ^ 2) * ∑ n ∈ Finset.range (⌊T⌋₊ + 1),
            ENNReal.ofReal (e n) * ENNReal.ofReal (2 * K) := by
          gcongr with n; exact hint n
      _ = ENNReal.ofReal (A0 ^ 2 * ((∑ n ∈ Finset.range (⌊T⌋₊ + 1), e n) * (2 * K))) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun n _ => he0 n),
            ← ENNReal.ofReal_mul (Finset.sum_nonneg fun n _ => he0 n),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal (C0 * Real.exp (2 * smax m * T)) := by
          apply ENNReal.ofReal_le_ofReal
          have hsum : ∑ n ∈ Finset.range (⌊T⌋₊ + 1), e n ≤ G * Real.exp (smax m * T) := by
            rw [he]; exact hgeom
          have hexp : Real.exp (smax m * T) ≤ Real.exp (2 * smax m * T) :=
            Real.exp_le_exp.2 (by nlinarith [T.2])
          rw [hC0]
          calc A0 ^ 2 * ((∑ n ∈ Finset.range (⌊T⌋₊ + 1), e n) * (2 * K))
              ≤ A0 ^ 2 * ((G * Real.exp (smax m * T)) * (2 * K)) := by gcongr
            _ ≤ A0 ^ 2 * ((G * Real.exp (2 * smax m * T)) * (2 * K)) := by gcongr
            _ = A0 ^ 2 * (2 * K) * G * Real.exp (2 * smax m * T) := by ring
  rw [← hsm]
  calc ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂(Pcond P S i)
      = (P (S.ε 0 ⁻¹' {i}))⁻¹ * ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2)
          ∂(P.restrict (S.ε 0 ⁻¹' {i})) := by
        unfold Pcond ProbabilityTheory.cond
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ (P (S.ε 0 ⁻¹' {i}))⁻¹ * ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂P := by
        gcongr; exact Measure.restrict_le_self
    _ ≤ (P (S.ε 0 ⁻¹' {i}))⁻¹ * ENNReal.ofReal (C0 * Real.exp (2 * smax m * T)) := by gcongr
    _ = ENNReal.ofReal ((P (S.ε 0 ⁻¹' {i}))⁻¹.toReal * C0 * Real.exp (2 * smax m * T)) := by
        rw [mul_assoc ((P (S.ε 0 ⁻¹' {i}))⁻¹.toReal), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hp0)]

end WIN
end MFIrrevSM

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ C : ℝ, ∀ T : ℝ≥0,
      ∫⁻ ω, ENNReal.ofReal (X m S x (barrier m S a x) T ω ^ 2) ∂(Pcond P S i) ≤
        ENNReal.ofReal (C * Real.exp (2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * T)) :=
  MFIrrevSM.sm_main m hδ P S hS a ha x hx i
