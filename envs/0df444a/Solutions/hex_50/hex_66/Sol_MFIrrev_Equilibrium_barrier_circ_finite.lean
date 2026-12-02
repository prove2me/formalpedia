-- Prove2me | solution 1 for MFIrrev.Equilibrium.barrier_circ_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:58:00.153385+00:00
-- url     : https://prove2.me/submissions/f780bb7b-8dd0-4a4f-b105-ae008defced4

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral
import Theorems.hex_9c.hex_7a.Thm_MFIrrev_Equilibrium_window_exp_sup
import Theorems.hex_7d.hex_8c.Thm_MFIrrev_Equilibrium_barrier_second_moment
import Theorems.hex_3a.hex_55.Thm_MFIrrev_Equilibrium_barrier_isControl

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevCF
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


end WIN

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

section CF
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma pcond_le {P : Measure Ω} {S : Setting Ω} (i : Fin 2) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(Pcond P S i) ≤ (P (S.ε 0 ⁻¹' {i}))⁻¹ * ∫⁻ ω, f ω ∂P := by
  unfold Pcond ProbabilityTheory.cond
  rw [lintegral_smul_measure, smul_eq_mul]
  gcongr; exact Measure.restrict_le_self

lemma cf_pt (m : Params) (hδ : 0 ≤ m.δ) {S : Setting Ω} (hR : Reg S) (x : ℝ) (hx : 0 < x)
    (I : ℝ≥0 → Ω → ℝ) {u s u' : ℝ≥0} (hus : u ≤ s) (hsu : s ≤ u') (hu1 : u' ≤ u + 1) (ω : Ω) :
    Y m S x s ω ≤ Real.exp (-(I u' ω)) * Real.exp (m.δ + smax m / 2) *
      (X m S x I u' ω ^ 2 + Real.exp (-4 * (S.M u' ω - S.M u ω)) +
        Real.exp (4 * (S.M s ω - S.M u ω))) := by
  obtain ⟨_, hS2⟩ := sig_incr m hR ω hsu
  have hsu' : (s : ℝ) ≤ u' := by exact_mod_cast hsu
  have hu1' : (u' : ℝ) ≤ u + 1 := by exact_mod_cast hu1
  have hus' : (u : ℝ) ≤ s := by exact_mod_cast hus
  have hY : Y m S x s ω = Real.exp (-(I u' ω)) * X m S x I u' ω *
      Real.exp (W m S u' ω - W m S s ω) := by
    have e1 : Real.exp (-(I u' ω)) * X m S x I u' ω * Real.exp (W m S u' ω - W m S s ω) =
        x * Real.exp (-(I u' ω) + (-(m.δ * u' + sigSqInt m S u' ω / 2) + S.M u' ω + I u' ω) +
          (W m S u' ω - W m S s ω)) := by
      unfold X
      rw [show Real.exp (-(I u' ω)) * (x * Real.exp (-(m.δ * u' + sigSqInt m S u' ω / 2) +
          S.M u' ω + I u' ω)) * Real.exp (W m S u' ω - W m S s ω) =
          x * (Real.exp (-(I u' ω)) * Real.exp (-(m.δ * u' + sigSqInt m S u' ω / 2) +
            S.M u' ω + I u' ω) * Real.exp (W m S u' ω - W m S s ω)) by ring,
        ← Real.exp_add, ← Real.exp_add]
    rw [e1]; unfold Y W; congr 2; ring
  have hW : Real.exp (W m S u' ω - W m S s ω) ≤ Real.exp (m.δ + smax m / 2) *
      (Real.exp (-(S.M u' ω - S.M u ω)) * Real.exp (S.M s ω - S.M u ω)) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; unfold W
    have h1 : m.δ * ((u' : ℝ) - s) ≤ m.δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ
    have h2 : smax m * ((u' : ℝ) - s) ≤ smax m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (smax_nonneg m)
    linarith
  have hb : Real.exp (-4 * (S.M u' ω - S.M u ω)) = Real.exp (-(S.M u' ω - S.M u ω)) ^ 4 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hc : Real.exp (4 * (S.M s ω - S.M u ω)) = Real.exp (S.M s ω - S.M u ω) ^ 4 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have ha0 : 0 ≤ X m S x I u' ω := by unfold X; exact mul_nonneg hx.le (Real.exp_pos _).le
  rw [hY, hb, hc]
  obtain ⟨A, hA⟩ : ∃ A, A = X m S x I u' ω := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (-(S.M u' ω - S.M u ω)) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = Real.exp (S.M s ω - S.M u ω) := ⟨_, rfl⟩
  rw [← hA]; rw [← hA] at ha0
  rw [← hB, ← hCc] at hW ⊢
  have hB0 : 0 ≤ B := by rw [hB]; exact (Real.exp_pos _).le
  have hC0 : 0 ≤ Cc := by rw [hCc]; exact (Real.exp_pos _).le
  have hE := Real.exp_pos (-(I u' ω))
  have hF := Real.exp_pos (m.δ + smax m / 2)
  calc Real.exp (-(I u' ω)) * A * Real.exp (W m S u' ω - W m S s ω)
      ≤ Real.exp (-(I u' ω)) * A * (Real.exp (m.δ + smax m / 2) * (B * Cc)) :=
        mul_le_mul_of_nonneg_left hW (mul_nonneg hE.le ha0)
    _ = Real.exp (-(I u' ω)) * Real.exp (m.δ + smax m / 2) * (A * B * Cc) := by ring
    _ ≤ Real.exp (-(I u' ω)) * Real.exp (m.δ + smax m / 2) * (A ^ 2 + B ^ 4 + Cc ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hE.le hF.le)
        nlinarith [sq_nonneg (A - B * Cc), sq_nonneg (B ^ 2 - Cc ^ 2), sq_nonneg A,
          mul_nonneg hB0 hC0, pow_nonneg hB0 4, pow_nonneg hC0 4]

theorem cf_main (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∫⁻ ω, circInt m S x (barrier m S a x) m.ρ ω ∂(Pcond P S i) < ⊤ := by
  have hP : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  have hv : 0 ≤ smax m := smax_nonneg m
  have hsm : smax m = max (m.σ 0 ^ 2) (m.σ 1 ^ 2) := rfl
  have hI := barrier_isControl m P S hS a x
  obtain ⟨C, hC⟩ := barrier_second_moment m hδ P S hS a ha x hx i
  obtain ⟨I, hIdef⟩ : ∃ I, I = barrier m S a x := ⟨_, rfl⟩
  rw [← hIdef] at hI hC ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 5 * Real.exp (4 ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hp0 : P (S.ε 0 ⁻¹' {i}) ≠ 0 := (hS.2.2.2.2.1 i).ne'
  obtain ⟨pr, hpr⟩ : ∃ pr : ℝ, pr = (P (S.ε 0 ⁻¹' {i}))⁻¹.toReal := ⟨_, rfl⟩
  have hpr0 : 0 ≤ pr := by rw [hpr]; exact ENNReal.toReal_nonneg
  have hpinv : (P (S.ε 0 ⁻¹' {i}))⁻¹ = ENNReal.ofReal pr := by
    rw [hpr, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hp0)]
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Ω → ℝ≥0∞, D = fun (n : ℕ) ω => ⨆ j, ⨆ k : Fin (2 ^ j + 1),
      ENNReal.ofReal (Real.exp (4 * (S.M (tau (n : ℝ≥0) ((n : ℝ≥0) + 1) j k) ω -
        S.M (n : ℝ≥0) ω))) := ⟨_, rfl⟩
  have hDm : ∀ n, Measurable (D n) := fun n => by
    rw [hD]; dsimp only
    exact Measurable.iSup fun j => Measurable.iSup fun k =>
      (((hR.Mmeas _).sub (hR.Mmeas _)).const_mul 4).exp.ennreal_ofReal
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ,
      c = fun n : ℕ => Real.exp (-m.ρ * n) * Real.exp (m.δ + smax m / 2) := ⟨_, rfl⟩
  have hc0 : ∀ n, 0 ≤ c n := fun n => by rw [hc]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Ω → ℝ≥0∞, g = fun n ω => ENNReal.ofReal (c n) *
      (ENNReal.ofReal (X m S x I ((n : ℝ≥0) + 1) ω ^ 2) +
        ENNReal.ofReal (Real.exp (-4 * (S.M ((n : ℝ≥0) + 1) ω - S.M (n : ℝ≥0) ω))) + D n ω) :=
    ⟨_, rfl⟩
  have hXm : ∀ t, Measurable fun ω => X m S x I t ω := fun t => by
    unfold X
    exact measurable_const.mul ((((measurable_const.add
      ((sigSqInt_meas m hR t).div_const 2)).neg.add (hR.Mmeas t)).add
        ((hI.1 t).mono (S.ℱ.le t) le_rfl)).exp)
  have hAm : ∀ n : ℕ, Measurable fun ω => ENNReal.ofReal (X m S x I ((n : ℝ≥0) + 1) ω ^ 2) :=
    fun n => ((hXm _).pow_const 2).ennreal_ofReal
  have hBm : ∀ n : ℕ, Measurable fun ω =>
      ENNReal.ofReal (Real.exp (-4 * (S.M ((n : ℝ≥0) + 1) ω - S.M (n : ℝ≥0) ω))) :=
    fun n => (((hR.Mmeas _).sub (hR.Mmeas _)).const_mul (-4)).exp.ennreal_ofReal
  have hgm : ∀ n, Measurable (g n) := fun n => by
    rw [hg]; dsimp only
    exact (((hAm n).add (hBm n)).add (hDm n)).const_mul _
  -- pointwise
  have hpt : ∀ ω, circInt m S x I m.ρ ω ≤ ∑' n, g n ω := by
    intro ω
    unfold circInt
    have hcover : Ici (0:ℝ) ⊆ ⋃ n : ℕ, Icc (n : ℝ) (n + 1) := by
      intro t ht
      exact Set.mem_iUnion.2 ⟨⌊t⌋₊, Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
    refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans
      (ENNReal.tsum_le_tsum fun n => ?_))
    have hmass : expMeasure I ω (Icc (n : ℝ) (n + 1)) ≤
        ENNReal.ofReal (Real.exp (I ((n : ℝ≥0) + 1) ω)) := by
      refine (measure_mono Icc_subset_Iic_self).trans ?_
      rw [expMeasure_Iic hI ω]
      apply ENNReal.ofReal_le_ofReal
      have hn : ¬ ((n : ℝ) + 1 < 0) := not_lt.2 (by positivity)
      have htn : ((n : ℝ) + 1).toNNReal = (n : ℝ≥0) + 1 := by
        rw [show ((n : ℝ) + 1) = (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) by push_cast; ring,
          Real.toNNReal_coe]
      have : F I ω ((n : ℝ) + 1) = Real.exp (I ((n : ℝ≥0) + 1) ω) := by
        simp only [F, MFIrrev.Equilibrium.ext, hn, if_false, htn]
      rw [this]; linarith
    have hbound : ∀ t ∈ Icc (n : ℝ) (n + 1),
        ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω) ≤
          ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω))) * g n ω := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1
      have hns : (n : ℝ≥0) ≤ t.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]; exact_mod_cast ht.1
      have hsn : t.toNNReal ≤ (n : ℝ≥0) + 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]; push_cast; exact ht.2
      have hpt' := cf_pt m hδ.le hR x hx I hns hsn le_rfl ω
      have hY0 : 0 ≤ Y m S x t.toNNReal ω := by unfold Y; exact mul_nonneg hx.le (Real.exp_pos _).le
      have hD4 : ENNReal.ofReal (Real.exp (4 * (S.M t.toNNReal ω - S.M (n : ℝ≥0) ω))) ≤ D n ω := by
        obtain ⟨k, hk, hlim⟩ := tau_approx (le_self_add : (n : ℝ≥0) ≤ n + 1) ⟨hns, hsn⟩
        have hcont : Continuous fun s => ENNReal.ofReal
            (Real.exp (4 * (S.M s ω - S.M (n : ℝ≥0) ω))) :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul ((hR.Mcont ω).sub continuous_const)))
        refine le_of_tendsto' ((hcont.tendsto _).comp hlim) fun j => ?_
        rw [hD]
        exact le_trans (le_iSup (fun k' : Fin (2 ^ j + 1) => ENNReal.ofReal
            (Real.exp (4 * (S.M (tau (n : ℝ≥0) ((n : ℝ≥0) + 1) j k') ω - S.M (n : ℝ≥0) ω))))
            ⟨k j, Nat.lt_succ_of_le (hk j)⟩)
          (le_iSup (fun j => ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal
            (Real.exp (4 * (S.M (tau (n : ℝ≥0) ((n : ℝ≥0) + 1) j k) ω - S.M (n : ℝ≥0) ω)))) j)
      obtain ⟨A2, hA2⟩ : ∃ r, r = X m S x I ((n : ℝ≥0) + 1) ω ^ 2 := ⟨_, rfl⟩
      obtain ⟨B4, hB4⟩ : ∃ r,
          r = Real.exp (-4 * (S.M ((n : ℝ≥0) + 1) ω - S.M (n : ℝ≥0) ω)) := ⟨_, rfl⟩
      obtain ⟨C4, hC4⟩ : ∃ r, r = Real.exp (4 * (S.M t.toNNReal ω - S.M (n : ℝ≥0) ω)) :=
        ⟨_, rfl⟩
      rw [← hA2, ← hB4, ← hC4] at hpt'
      rw [← hC4] at hD4
      have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
      have hB40 : 0 ≤ B4 := by rw [hB4]; positivity
      have hC40 : 0 ≤ C4 := by rw [hC4]; positivity
      have hreal : Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω ≤
          Real.exp (-(I ((n : ℝ≥0) + 1) ω)) * (c n * (A2 + B4 + C4)) := by
        have h1 : Real.exp (-m.ρ * t) ≤ Real.exp (-m.ρ * n) :=
          Real.exp_le_exp.2 (by nlinarith [ht.1])
        calc Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω
            ≤ Real.exp (-m.ρ * n) * Y m S x t.toNNReal ω := mul_le_mul_of_nonneg_right h1 hY0
          _ ≤ Real.exp (-m.ρ * n) * (Real.exp (-(I ((n : ℝ≥0) + 1) ω)) *
                Real.exp (m.δ + smax m / 2) * (A2 + B4 + C4)) :=
              mul_le_mul_of_nonneg_left hpt' (Real.exp_pos _).le
          _ = _ := by rw [hc]; ring
      calc ENNReal.ofReal (Real.exp (-m.ρ * t) * Y m S x t.toNNReal ω)
          ≤ ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω)) * (c n * (A2 + B4 + C4))) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω))) * (ENNReal.ofReal (c n) *
              (ENNReal.ofReal A2 + ENNReal.ofReal B4 + ENNReal.ofReal C4)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (hc0 n),
              ENNReal.ofReal_add (by positivity) hC40, ENNReal.ofReal_add hA20 hB40]
        _ ≤ ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω))) * g n ω := by
            rw [hg]; dsimp only; rw [← hA2, ← hB4]; gcongr
    calc ∫⁻ t in Icc (n : ℝ) (n + 1), ENNReal.ofReal (Real.exp (-m.ρ * t) *
          Y m S x t.toNNReal ω) ∂(expMeasure I ω)
        ≤ ∫⁻ t in Icc (n : ℝ) (n + 1), ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω))) *
            g n ω ∂(expMeasure I ω) := setLIntegral_mono' measurableSet_Icc hbound
      _ = ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω))) * g n ω *
            expMeasure I ω (Icc (n : ℝ) (n + 1)) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(I ((n : ℝ≥0) + 1) ω))) * g n ω *
            ENNReal.ofReal (Real.exp (I ((n : ℝ≥0) + 1) ω)) := by gcongr
      _ = g n ω := by
          rw [mul_comm _ (g n ω), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  -- integrals
  have hint : ∀ n : ℕ, ∫⁻ ω, g n ω ∂(Pcond P S i) ≤ ENNReal.ofReal (c n) *
      (ENNReal.ofReal (C * Real.exp (2 * smax m * ((n : ℝ) + 1))) +
        ENNReal.ofReal pr * ENNReal.ofReal K + ENNReal.ofReal pr * ENNReal.ofReal K) := by
    intro n
    rw [hg]; dsimp only
    have hs3 : Measurable fun ω => ENNReal.ofReal (X m S x I ((n : ℝ≥0) + 1) ω ^ 2) +
        ENNReal.ofReal (Real.exp (-4 * (S.M ((n : ℝ≥0) + 1) ω - S.M (n : ℝ≥0) ω))) + D n ω :=
      ((hAm n).add (hBm n)).add (hDm n)
    have hs2 : Measurable fun ω => ENNReal.ofReal (X m S x I ((n : ℝ≥0) + 1) ω ^ 2) +
        ENNReal.ofReal (Real.exp (-4 * (S.M ((n : ℝ≥0) + 1) ω - S.M (n : ℝ≥0) ω))) :=
      (hAm n).add (hBm n)
    rw [lintegral_const_mul _ hs3, lintegral_add_left hs2, lintegral_add_left (hAm n)]
    have w1 := window_exp_sup m P S hS 4 (le_self_add : (n : ℝ≥0) ≤ n + 1) le_rfl
    have w2 := window_exp_sup m P S hS (-4) (le_self_add : (n : ℝ≥0) ≤ n + 1) le_rfl
    rw [← hK] at w1
    rw [neg_sq, ← hK] at w2
    gcongr
    · have := hC ((n : ℝ≥0) + 1)
      rw [← hsm] at this
      refine this.trans (le_of_eq ?_)
      congr 3
    · refine (pcond_le i _).trans ?_
      rw [hpinv]
      gcongr
      refine le_trans (lintegral_mono fun ω => ?_) w2
      exact le_iSup (fun s : Icc (n : ℝ≥0) ((n : ℝ≥0) + 1) =>
        ENNReal.ofReal (Real.exp (-4 * (S.M s ω - S.M (n : ℝ≥0) ω))))
        ⟨(n : ℝ≥0) + 1, le_self_add, le_rfl⟩
    · refine (pcond_le i _).trans ?_
      rw [hpinv]
      gcongr
      refine le_trans (lintegral_mono fun ω => ?_) w1
      rw [hD]; dsimp only
      refine iSup_le fun j => iSup_le fun k => ?_
      exact le_iSup (fun s : Icc (n : ℝ≥0) ((n : ℝ≥0) + 1) =>
        ENNReal.ofReal (Real.exp (4 * (S.M s ω - S.M (n : ℝ≥0) ω))))
        ⟨tau (n : ℝ≥0) ((n : ℝ≥0) + 1) j k, (tau_zero _ _ j).symm.le.trans
          (tau_mono _ _ j (Nat.zero_le _)), tau_le le_self_add (Nat.lt_succ_iff.1 k.2)⟩
  -- geometric series
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (2 * smax m - m.ρ) := ⟨_, rfl⟩
  have hr1 : r < 1 := by
    rw [hr]; have := Real.exp_lt_exp.2 (show 2 * smax m - m.ρ < 0 by rw [hsm]; linarith)
    rwa [Real.exp_zero] at this
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.exp (m.δ + smax m / 2) *
      (max C 0 * Real.exp (2 * smax m) + 2 * (pr * K)) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hterm : ∀ n : ℕ, ENNReal.ofReal (c n) *
      (ENNReal.ofReal (C * Real.exp (2 * smax m * ((n : ℝ) + 1))) +
        ENNReal.ofReal pr * ENNReal.ofReal K + ENNReal.ofReal pr * ENNReal.ofReal K) ≤
      ENNReal.ofReal Q * ENNReal.ofReal r ^ n := by
    intro n
    have hCp : ENNReal.ofReal (C * Real.exp (2 * smax m * ((n : ℝ) + 1))) ≤
        ENNReal.ofReal (max C 0 * Real.exp (2 * smax m * ((n : ℝ) + 1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have e1 : Real.exp (-m.ρ * n) * Real.exp (2 * smax m * ((n : ℝ) + 1)) =
        Real.exp (2 * smax m) * r ^ n := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-m.ρ * n) ≤ r ^ n := by
      rw [hr, ← Real.exp_nat_mul]; apply Real.exp_le_exp.2
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hreal : c n * (max C 0 * Real.exp (2 * smax m * ((n : ℝ) + 1)) + pr * K + pr * K) ≤
        Q * r ^ n := by
      rw [hc, hQ]
      have hm0 : 0 ≤ max C 0 := le_max_right _ _
      have hpk : 0 ≤ pr * K := mul_nonneg hpr0 hK0
      have hF := Real.exp_pos (m.δ + smax m / 2)
      calc Real.exp (-m.ρ * n) * Real.exp (m.δ + smax m / 2) *
            (max C 0 * Real.exp (2 * smax m * ((n : ℝ) + 1)) + pr * K + pr * K)
          = Real.exp (m.δ + smax m / 2) * (max C 0 * (Real.exp (-m.ρ * n) *
              Real.exp (2 * smax m * ((n : ℝ) + 1))) + 2 * (pr * K) * Real.exp (-m.ρ * n)) := by
            ring
        _ ≤ Real.exp (m.δ + smax m / 2) * (max C 0 * (Real.exp (2 * smax m) * r ^ n) +
              2 * (pr * K) * r ^ n) := by
            rw [e1]; gcongr
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal (c n) *
          (ENNReal.ofReal (max C 0 * Real.exp (2 * smax m * ((n : ℝ) + 1))) +
            ENNReal.ofReal pr * ENNReal.ofReal K + ENNReal.ofReal pr * ENNReal.ofReal K) := by
          gcongr
      _ = ENNReal.ofReal (c n * (max C 0 * Real.exp (2 * smax m * ((n : ℝ) + 1)) +
            pr * K + pr * K)) := by
          rw [← ENNReal.ofReal_mul hpr0, ENNReal.ofReal_mul (hc0 n),
            ENNReal.ofReal_add (by positivity) (mul_nonneg hpr0 hK0),
            ENNReal.ofReal_add (by positivity) (mul_nonneg hpr0 hK0)]
      _ ≤ ENNReal.ofReal (Q * r ^ n) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal Q * ENNReal.ofReal r ^ n := by
          rw [ENNReal.ofReal_mul hQ0, ENNReal.ofReal_pow hr0]
  calc ∫⁻ ω, circInt m S x I m.ρ ω ∂(Pcond P S i)
      ≤ ∫⁻ ω, ∑' n, g n ω ∂(Pcond P S i) := lintegral_mono hpt
    _ = ∑' n, ∫⁻ ω, g n ω ∂(Pcond P S i) := lintegral_tsum fun n => (hgm n).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal Q * ENNReal.ofReal r ^ n :=
        ENNReal.tsum_le_tsum fun n => (hint n).trans (hterm n)
    _ = ENNReal.ofReal Q * (1 - ENNReal.ofReal r)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.inv_lt_top.2 (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hr1)))

end CF
end MFIrrevCF

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hρ : 0 < m.ρ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∫⁻ ω, circInt m S x (barrier m S a x) m.ρ ω ∂(Pcond P S i) < ⊤ :=
  MFIrrevCF.cf_main m hδ hρ hA21 P S hS a ha x hx i
