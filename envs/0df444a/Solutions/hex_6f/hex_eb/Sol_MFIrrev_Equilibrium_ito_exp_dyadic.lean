-- Prove2me | solution 1 for MFIrrev.Equilibrium.ito_exp_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:06:31.460017+00:00
-- url     : https://prove2.me/submissions/4100ce27-4e2c-4bd1-a43e-1e749feb5e36

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_b6.hex_92.Thm_MFIrrev_Equilibrium_step_exponential_cond
import Theorems.hex_4e.hex_ae.Thm_MFIrrev_Equilibrium_step_sum_tail_bound

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevDYA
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

/-- The regime path stopped at a deterministic time `u` is jointly measurable. -/
lemma epsStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) : Measurable (fun p : ℝ × Ω' => g (ε (min p.1.toNNReal u) p.2)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω' => g (ε (min (kk n (fl n p.1)) u) p.2)) := by
    intro n
    have h1 : Measurable (fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2)) (fun k => ?_)
      show Measurable fun y => g (ε (min (kk n k) u) y)
      exact (measurable_of_countable g).comp (hA _ (min_le_right _ _))
    have h2 : Measurable (fun p : ℝ × Ω' => (fl n p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      unfold fl
      exact Nat.measurable_floor.comp ((measurable_const.mul measurable_id).comp measurable_fst)
    exact Measurable.comp (g := fun q : ℕ × Ω' => g (ε (min (kk n q.1) u) q.2))
      (f := fun p : ℝ × Ω' => (fl n p.1, p.2)) h1 h2
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]
  intro p
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge p.1.toNNReal u with hlt | hge
  · obtain ⟨h, hh, hc⟩ := hrc p.2 p.1.toNNReal
    have hev1 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < u :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt)
    have hev2 : ∀ᶠ n : ℕ in atTop, kk n (fl n p.1) < p.1.toNNReal + h :=
      ((kk_tendsto p.1).mono_right nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hh))
    filter_upwards [hev1, hev2] with n hn1 hn2
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_left hn1.le, min_eq_left hlt.le,
      hc (kk n (fl n p.1)) (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1)) hn2]
  · refine Eventually.of_forall fun n => ?_
    have : u ≤ kk n (fl n p.1) :=
      hge.trans (le_of_lt (by exact_mod_cast (kk_fl_bounds n p.1).1))
    show g (ε (min p.1.toNNReal u) p.2) = g (ε (min (kk n (fl n p.1)) u) p.2)
    rw [min_eq_right this, min_eq_right hge]

/-- `ω ↦ ∫₀ᵘ g(ε_s ω) ds` is measurable for any σ-algebra making `ε_t`, `t ≤ u`, measurable. -/
lemma intStop_meas {Ω' : Type} [m0 : MeasurableSpace Ω'] (ε : ℝ≥0 → Ω' → Fin 2) (u : ℝ≥0)
    (hA : ∀ t, t ≤ u → Measurable (ε t))
    (hrc : ∀ (ω : Ω') (t : ℝ≥0), ∃ h : ℝ≥0, 0 < h ∧ ∀ s, t ≤ s → s < t + h → ε s ω = ε t ω)
    (g : Fin 2 → ℝ) :
    Measurable (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) := by
  have he : (fun ω => ∫ s in (0 : ℝ)..(u : ℝ), g (ε s.toNNReal ω)) =
      fun ω => ∫ s in Ioc (0 : ℝ) u, g (ε (min s.toNNReal u) ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have : s.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [min_eq_left this]
  rw [he]
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ω : Ω') (s : ℝ) => g (ε (min s.toNNReal u) ω)) :=
    ((epsStop_meas ε u hA hrc g).comp measurable_swap).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) u))).measurable


section Cells
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- real dyadic grid point `i T / 2ⁿ` -/
noncomputable def gp (T : ℝ≥0) (n i : ℕ) : ℝ := (i : ℝ) * (T : ℝ) / 2 ^ n

lemma gp_succ (T : ℝ≥0) (n i : ℕ) : gp T n (i + 1) = ((i : ℝ) + 1) * (T : ℝ) / 2 ^ n := by
  unfold gp; push_cast; ring

lemma gp_zero (T : ℝ≥0) (n : ℕ) : gp T n 0 = 0 := by simp [gp]

lemma gp_full (T : ℝ≥0) (n : ℕ) : gp T n (2 ^ n) = (T : ℝ) := by
  unfold gp; push_cast; field_simp

lemma gp_len (T : ℝ≥0) (n i : ℕ) : gp T n (i + 1) - gp T n i = (T : ℝ) / 2 ^ n := by
  unfold gp; push_cast; ring

lemma gp_mono (T : ℝ≥0) (n : ℕ) {i j : ℕ} (h : i ≤ j) : gp T n i ≤ gp T n j := by
  unfold gp
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) T.coe_nonneg

lemma gp_nonneg (T : ℝ≥0) (n i : ℕ) : 0 ≤ gp T n i := by
  unfold gp; have := T.coe_nonneg; positivity

lemma cell_disj (t : ℝ≥0) (n : ℕ) {j k : ℕ} (hjk : j < k) (u : ℝ)
    (hj : (j : ℝ) * (t : ℝ) / (2 : ℝ) ^ n < u ∧ u ≤ ((j : ℝ) + 1) * (t : ℝ) / (2 : ℝ) ^ n)
    (hk : (k : ℝ) * (t : ℝ) / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * (t : ℝ) / (2 : ℝ) ^ n) : False := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have : ((j : ℝ) + 1) * (t : ℝ) / (2 : ℝ) ^ n ≤ (k : ℝ) * (t : ℝ) / (2 : ℝ) ^ n := by
    apply div_le_div_of_nonneg_right _ h2.le
    exact mul_le_mul_of_nonneg_right hjk' ht
  linarith [hj.2, hk.1]

/-- the step function is constant on each cell -/
lemma sv_on_cell (T : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) {i : ℕ} (hi : i < 2 ^ n) {u : ℝ}
    (hu : u ∈ Ioc (gp T n i) (gp T n (i + 1))) :
    EthierKurtz.itoStepValue T n c u ω = c i ω := by
  have hc : (i : ℝ) * (T : ℝ) / (2 : ℝ) ^ n < u ∧ u ≤ ((i : ℝ) + 1) * (T : ℝ) / (2 : ℝ) ^ n := by
    have h := hu
    rw [mem_Ioc, gp_succ] at h
    exact ⟨h.1, h.2⟩
  unfold EthierKurtz.itoStepValue
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) (fun k _ hne => ?_)]
  · exact if_pos hc
  · refine if_neg (fun hk => ?_)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact cell_disj T n hlt u hk hc
    · exact cell_disj T n hlt u hc hk

lemma cell_meas (t : ℝ≥0) (n k : ℕ) (c : ℝ) :
    Measurable fun u : ℝ => if (k : ℝ) * (t : ℝ) / (2 : ℝ) ^ n < u ∧
      u ≤ ((k : ℝ) + 1) * (t : ℝ) / (2 : ℝ) ^ n then c else 0 :=
  Measurable.ite (measurableSet_Ioc (a := (k : ℝ) * (t : ℝ) / (2 : ℝ) ^ n)
    (b := ((k : ℝ) + 1) * (t : ℝ) / (2 : ℝ) ^ n)) measurable_const measurable_const

lemma sv_meas (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) :
    Measurable fun u => EthierKurtz.itoStepValue t n a u ω := by
  unfold EthierKurtz.itoStepValue
  exact Finset.measurable_sum _ fun k _ => cell_meas t n k (a k ω)

lemma sv_bdd (t : ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) (u : ℝ) :
    |EthierKurtz.itoStepValue t n a u ω| ≤ ∑ k ∈ Finset.range (2 ^ n), |a k ω| := by
  unfold EthierKurtz.itoStepValue
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp

lemma int_cells (T : ℝ≥0) (n K : ℕ) (g : ℝ → ℝ) (hg : ∀ a b, IntervalIntegrable g volume a b) :
    ∫ u in (0 : ℝ)..gp T n K, g u = ∑ i ∈ Finset.range K, ∫ u in gp T n i..gp T n (i + 1), g u := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := gp T n) (fun i _ => hg _ _), gp_zero]

lemma cell_congr {lo hi : ℝ} (h : lo ≤ hi) {f g : ℝ → ℝ} (hfg : ∀ u ∈ Ioc lo hi, f u = g u) :
    ∫ u in lo..hi, f u = ∫ u in lo..hi, g u := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  exact setIntegral_congr_fun measurableSet_Ioc hfg

lemma cell_const {lo hi : ℝ} (h : lo ≤ hi) (c : ℝ) :
    ∫ _ in lo..hi, c = c * (hi - lo) := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- truncation -/
noncomputable def clamp (c0 x : ℝ) : ℝ := max (-c0) (min c0 x)

lemma clamp_abs {c0 : ℝ} (hc : 0 ≤ c0) (x : ℝ) : |clamp c0 x| ≤ c0 := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clamp_sq {c0 y : ℝ} (hy : |y| ≤ c0) (x : ℝ) : (clamp c0 x - y) ^ 2 ≤ (x - y) ^ 2 := by
  have h := abs_le.1 hy
  unfold clamp
  rcases le_total x c0 with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-c0) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2]; nlinarith [h.1, h.2]
  · rw [min_eq_left h1, max_eq_right (by linarith)]; nlinarith [h.1, h.2]

lemma clamp_sq2 {c0 y : ℝ} (hy : |y| ≤ c0) (x : ℝ) : (x - clamp c0 x) ^ 2 ≤ (x - y) ^ 2 := by
  have h := abs_le.1 hy
  unfold clamp
  rcases le_total x c0 with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-c0) x with h2 | h2
    · rw [max_eq_right h2]; simp; positivity
    · rw [max_eq_left h2]; nlinarith [h.1, h.2]
  · rw [min_eq_left h1, max_eq_right (by linarith)]; nlinarith [h.1, h.2]

lemma clamp_meas {c0 : ℝ} {f : Ω → ℝ} {F : MeasurableSpace Ω} (hf : Measurable[F] f) :
    Measurable[F] fun ω => clamp c0 (f ω) := by
  unfold clamp
  exact measurable_const.max (measurable_const.min hf)

/-- the squared approximation error, written cell by cell -/
lemma Q_cells (T : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) (H : ℝ → ℝ) (hHm : Measurable H)
    (c0 : ℝ) (hH : ∀ u, |H u| ≤ c0) :
    ∫ u in (0 : ℝ)..(T : ℝ), (EthierKurtz.itoStepValue T n c u ω - H u) ^ 2 =
      ∑ i ∈ Finset.range (2 ^ n), ∫ u in gp T n i..gp T n (i + 1), (c i ω - H u) ^ 2 := by
  rw [← gp_full T n, int_cells]
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact cell_congr (gp_mono T n (Nat.le_add_right i 1)) fun u hu => by
      rw [sv_on_cell T n c ω (Finset.mem_range.1 hi) hu]
  · intro a b
    refine intervalIntegrable_of_bdd (((sv_meas T n c ω).sub hHm).pow_const 2)
      ((∑ k ∈ Finset.range (2 ^ n), |c k ω| + c0) ^ 2) (fun u => ?_) a b
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add (sv_bdd T n c ω u) (hH u))

lemma sqH_ii (H : ℝ → ℝ) (hHm : Measurable H) (c0 : ℝ) (hH : ∀ u, |H u| ≤ c0) (x : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun u => (x - H u) ^ 2) volume a b := by
  refine intervalIntegrable_of_bdd ((measurable_const.sub hHm).pow_const 2) ((|x| + c0) ^ 2)
    (fun u => ?_) a b
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add le_rfl (hH u))) 2

lemma cellsum_le (T : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) (H : ℝ → ℝ) (K : ℕ) (hK : K ≤ 2 ^ n)
    (hHm : Measurable H) (c0 : ℝ) (hH : ∀ u, |H u| ≤ c0) :
    ∑ i ∈ Finset.range K, ∫ u in gp T n i..gp T n (i + 1), (c i ω - H u) ^ 2 ≤
      ∫ u in (0 : ℝ)..(T : ℝ), (EthierKurtz.itoStepValue T n c u ω - H u) ^ 2 := by
  rw [Q_cells T n c ω H hHm c0 hH]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun i _ _ =>
    intervalIntegral.integral_nonneg (gp_mono T n (Nat.le_add_right i 1)) fun u _ => sq_nonneg _

/-- (P1) truncation error is dominated by the approximation error -/
lemma trunc_le (T : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) (H : ℝ → ℝ) (hHm : Measurable H)
    (c0 : ℝ) (hH : ∀ u, |H u| ≤ c0) (K : ℕ) (hK : K ≤ 2 ^ n) :
    ∑ i ∈ Finset.range K, (c i ω - clamp c0 (c i ω)) ^ 2 * ((T : ℝ) / 2 ^ n) ≤
      ∫ u in (0 : ℝ)..(T : ℝ), (EthierKurtz.itoStepValue T n c u ω - H u) ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (cellsum_le T n c ω H K hK hHm c0 hH)
  rw [← gp_len T n i, ← cell_const (gp_mono T n (Nat.le_add_right i 1))]
  exact intervalIntegral.integral_mono_on (gp_mono T n (Nat.le_add_right i 1))
    intervalIntegrable_const (sqH_ii H hHm c0 hH _ _ _) fun u _ => clamp_sq2 (hH u) _

lemma amgm (x y ε : ℝ) (hε : 0 < ε) : |2 * x * y| ≤ x ^ 2 / ε + ε * y ^ 2 := by
  have h1 : 0 ≤ (x - ε * y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have h2 : 0 ≤ (x + ε * y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have e1 : (x - ε * y) ^ 2 / ε = x ^ 2 / ε + ε * y ^ 2 - 2 * x * y := by field_simp; ring
  have e2 : (x + ε * y) ^ 2 / ε = x ^ 2 / ε + ε * y ^ 2 + 2 * x * y := by field_simp; ring
  rw [abs_le]; constructor <;> linarith

lemma sqdiff_le (x y η : ℝ) (hη : 0 < η) :
    |x ^ 2 - y ^ 2| ≤ (1 + 1 / η) * (x - y) ^ 2 + η * y ^ 2 := by
  have h := amgm (x - y) y η hη
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * (x - y) * y := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have : (x - y) ^ 2 / η = 1 / η * (x - y) ^ 2 := by ring
  linarith

/-- (P2) the discrete quadratic variation of the truncated integrand -/
lemma qv_le (T : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) (H : ℝ → ℝ) (hHm : Measurable H)
    (c0 : ℝ) (hc0 : 0 ≤ c0) (hH : ∀ u, |H u| ≤ c0) (K : ℕ) (hK : K ≤ 2 ^ n) (η : ℝ) (hη : 0 < η) :
    |∑ i ∈ Finset.range K, clamp c0 (c i ω) ^ 2 * ((T : ℝ) / 2 ^ n) -
        ∫ u in (0 : ℝ)..gp T n K, H u ^ 2| ≤
      (1 + 1 / η) * (∫ u in (0 : ℝ)..(T : ℝ), (EthierKurtz.itoStepValue T n c u ω - H u) ^ 2) +
        η * c0 ^ 2 * (T : ℝ) := by
  have hH2 : ∀ a b, IntervalIntegrable (fun u => H u ^ 2) volume a b := fun a b =>
    intervalIntegrable_of_bdd (hHm.pow_const 2) (c0 ^ 2) (fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hH u) 2) a b
  rw [int_cells T n K _ hH2, ← Finset.sum_sub_distrib]
  have hcell : ∀ i ∈ Finset.range K,
      |clamp c0 (c i ω) ^ 2 * ((T : ℝ) / 2 ^ n) - ∫ u in gp T n i..gp T n (i + 1), H u ^ 2| ≤
        (1 + 1 / η) * (∫ u in gp T n i..gp T n (i + 1), (c i ω - H u) ^ 2) +
          η * c0 ^ 2 * ((T : ℝ) / 2 ^ n) := by
    intro i _
    have hle := gp_mono T n (Nat.le_add_right i 1)
    rw [← gp_len T n i, ← cell_const hle, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hH2 _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have e : (1 + 1 / η) * (∫ u in gp T n i..gp T n (i + 1), (c i ω - H u) ^ 2) +
        η * c0 ^ 2 * (gp T n (i + 1) - gp T n i) =
        ∫ u in gp T n i..gp T n (i + 1), ((1 + 1 / η) * (c i ω - H u) ^ 2 + η * c0 ^ 2) := by
      rw [intervalIntegral.integral_add ((sqH_ii H hHm c0 hH _ _ _).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, cell_const hle]
    rw [e]
    refine intervalIntegral.integral_mono_on hle ?_ ?_ fun u _ => ?_
    · exact (intervalIntegrable_const.sub (hH2 _ _)).abs
    · exact ((sqH_ii H hHm c0 hH _ _ _).const_mul _).add intervalIntegrable_const
    · refine (sqdiff_le _ _ η hη).trans ?_
      have h1 := clamp_sq (hH u) (c i ω)
      have h2 : H u ^ 2 ≤ c0 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH u) 2
      have h3 : 0 ≤ 1 + 1 / η := by positivity
      nlinarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  have hs := cellsum_le T n c ω H K hK hHm c0 hH
  have hsum : ∑ i ∈ Finset.range K, ((1 + 1 / η) * (∫ u in gp T n i..gp T n (i + 1),
      (c i ω - H u) ^ 2) + η * c0 ^ 2 * ((T : ℝ) / 2 ^ n)) =
      (1 + 1 / η) * (∑ i ∈ Finset.range K, ∫ u in gp T n i..gp T n (i + 1), (c i ω - H u) ^ 2) +
        (K : ℝ) * (η * c0 ^ 2 * ((T : ℝ) / 2 ^ n)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  have hK' : (K : ℝ) * (η * c0 ^ 2 * ((T : ℝ) / 2 ^ n)) ≤ η * c0 ^ 2 * (T : ℝ) := by
    have hKr : (K : ℝ) ≤ 2 ^ n := by exact_mod_cast hK
    have hT : 0 ≤ (T : ℝ) := T.coe_nonneg
    have : (K : ℝ) * ((T : ℝ) / 2 ^ n) ≤ (T : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc (K : ℝ) * (η * c0 ^ 2 * ((T : ℝ) / 2 ^ n)) = η * c0 ^ 2 * ((K : ℝ) * ((T : ℝ) / 2 ^ n)) := by
          ring
      _ ≤ η * c0 ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : 0 ≤ 1 + 1 / η := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs h3]

/-- regrouping a sum over `L * j` indices into blocks of length `j` -/
lemma sum_regroup (F : ℕ → ℝ) (j L : ℕ) :
    ∑ i ∈ Finset.range (L * j), F i = ∑ l ∈ Finset.range L, ∑ r ∈ Finset.range j, F (l * j + r) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma div_block {j l r : ℕ} (hr : r < j) : (l * j + r) / j = l := by
  have hj : 0 < j := lt_of_le_of_lt (Nat.zero_le _) hr
  rw [add_comm, Nat.add_mul_div_right _ _ hj, Nat.div_eq_of_lt hr, zero_add]

end Cells

section Tim
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma tim_sub {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun n ω => f n ω - g ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  simpa only [Real.dist_eq, sub_zero] using h ε hε

lemma tim_shift {μ : Measure Ω} {X : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure μ X atTop g)
    (k : ℕ) : TendstoInMeasure μ (fun n => X (n + k)) atTop g :=
  fun ε hε => (h ε hε).comp (tendsto_add_atTop_nat k)

lemma tim_le {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ n ω, |X n ω| ≤ C * |Y n ω|) (hY : TendstoInMeasure μ Y atTop (fun _ => 0)) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY (ε / C) (div_pos hε hC))
    (fun _ => zero_le) (fun n => measure_mono fun ω hω => ?_)
  simp only [mem_setOf_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [div_le_iff₀ hC]
  have := h n ω
  rw [mul_comm] at this
  linarith

lemma tim_comb {μ : Measure Ω} {X Y Z : ℕ → Ω → ℝ} (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0)) (h : ∀ n ω, |Z n ω| ≤ |X n ω| + |Y n ω|) :
    TendstoInMeasure μ Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  have h2 := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    (fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
  simp only [mem_setOf_eq, mem_union, Real.dist_eq, sub_zero] at hω ⊢
  by_contra hc
  push_neg at hc
  have := h n ω
  linarith [hc.1, hc.2]

lemma tim_of_bound {μ : Measure Ω} {X Q : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ η : ℝ, 0 < η → ∀ n ω, |X n ω| ≤ (1 + 1 / η) * Q n ω + η * C)
    (hQ : TendstoInMeasure μ Q atTop (fun _ => 0)) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hQ ⊢
  intro ε hε
  have hη : 0 < ε / (2 * (C + 1)) := by positivity
  have hηC : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hA : 0 < 1 + 1 / (ε / (2 * (C + 1))) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hQ (ε / 2 / (1 + 1 / (ε / (2 * (C + 1))))) (by positivity)) (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [mem_setOf_eq, Real.dist_eq, sub_zero] at hω ⊢
  have h1 := h _ hη n ω
  rw [div_le_iff₀ hA]
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (Q n ω)) hA.le
  nlinarith

lemma tim_tail {μ : Measure Ω} {X V : ℕ → Ω → ℝ}
    (h : ∀ n (ε δ : ℝ), 0 < ε → 0 < δ → μ {ω | ε ≤ |X n ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * δ)))) + μ {ω | δ < V n ω})
    (hV : TendstoInMeasure μ V atTop (fun _ => 0)) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hV ⊢
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with rfl | htop
  · exact Eventually.of_forall fun _ => le_top
  have hr0 : 0 < e.toReal := ENNReal.toReal_pos he.ne' htop
  have hx0 : 0 < |Real.log (e.toReal / 4)| + 1 := by positivity
  have hδ0 : 0 < ε ^ 2 / (2 * (|Real.log (e.toReal / 4)| + 1)) := by positivity
  have hexp : Real.exp (-(ε ^ 2 / (2 * (ε ^ 2 / (2 * (|Real.log (e.toReal / 4)| + 1)))))) ≤
      e.toReal / 4 := by
    have e1 : ε ^ 2 / (2 * (ε ^ 2 / (2 * (|Real.log (e.toReal / 4)| + 1)))) =
        |Real.log (e.toReal / 4)| + 1 := by
      field_simp
    rw [e1]
    calc Real.exp (-(|Real.log (e.toReal / 4)| + 1)) ≤ Real.exp (Real.log (e.toReal / 4)) := by
          apply Real.exp_le_exp.2; linarith [neg_abs_le (Real.log (e.toReal / 4))]
      _ = e.toReal / 4 := Real.exp_log (by positivity)
  have hV' := hV _ hδ0
  simp only [Real.dist_eq, sub_zero] at hV'
  rw [ENNReal.tendsto_nhds_zero] at hV'
  filter_upwards [hV' (ENNReal.ofReal (e.toReal / 2)) (ENNReal.ofReal_pos.2 (by positivity))]
    with n hn
  calc μ {ω | ε ≤ |X n ω|}
      ≤ 2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * (ε ^ 2 / (2 * (|Real.log (e.toReal / 4)| + 1)))))))
        + μ {ω | ε ^ 2 / (2 * (|Real.log (e.toReal / 4)| + 1)) < V n ω} := h n ε _ hε hδ0
    _ ≤ 2 * ENNReal.ofReal (e.toReal / 4) + ENNReal.ofReal (e.toReal / 2) := by
        refine add_le_add (by gcongr) ((measure_mono fun ω hω => ?_).trans hn)
        simp only [mem_setOf_eq] at hω ⊢
        exact hω.le.trans (le_abs_self _)
    _ = ENNReal.ofReal (2 * (e.toReal / 4) + e.toReal / 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ = e := by rw [show 2 * (e.toReal / 4) + e.toReal / 2 = e.toReal by ring,
          ENNReal.ofReal_toReal htop]

lemma tends_of_D {D X : ℕ → ℝ} (hD : Tendsto D atTop (𝓝 0)) (h : ∀ i, |X i| ≤ D i) :
    Tendsto X atTop (𝓝 0) :=
  squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact h i) hD

end Tim

section Sums
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

noncomputable def SS (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, c k ω *
    (B (((k : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n) ω - B ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω)

noncomputable def VV (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, c k ω ^ 2 * ((t : ℝ) / 2 ^ n)

noncomputable def LL (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (c k ω * (B (((k : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n) ω - B ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω)
      - 1 / 2 * c k ω ^ 2 * ((t : ℝ) / 2 ^ n))

noncomputable def cutK (K : ℕ) (c : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := if k < K then c k ω else 0

lemma LL_eq (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (K : ℕ) (q : ℝ) (ω : Ω) :
    LL B t n (fun k ω => q * c k ω) K ω = q * SS B t n c K ω - q ^ 2 / 2 * VV t n c K ω := by
  unfold LL SS VV
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma SS_decomp (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c d : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    SS B t n c K ω = SS B t n d K ω + SS B t n (fun k ω => c k ω - d k ω) K ω := by
  unfold SS
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma VV_nonneg (t : ℝ≥0) (n : ℕ) (c : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : 0 ≤ VV t n c K ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by have := t.coe_nonneg; positivity)

lemma LL_meas (B : ℝ≥0 → Ω → ℝ) (hB : ∀ x, Measurable (B x)) (t : ℝ≥0) (n : ℕ)
    (c : ℕ → Ω → ℝ) (K : ℕ) (hc : ∀ k, k < K → Measurable (c k)) :
    Measurable fun ω => Real.exp (LL B t n c K ω) := by
  unfold LL
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun k hk => ?_)
  have hck := hc k (Finset.mem_range.1 hk)
  exact (hck.mul ((hB _).sub (hB _))).sub ((hck.pow_const 2).const_mul _ |>.mul_const _)

lemma tp_s (t : ℝ≥0) (n k j l : ℕ) :
    ((l * j : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k) =
      (l : ℝ≥0) * ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) / (2 : ℝ≥0) ^ n := by
  apply NNReal.eq
  push_cast
  rw [pow_add]
  field_simp

lemma gp_s (t : ℝ≥0) (n k j l : ℕ) :
    gp t (n + k) (l * j) = gp ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) n l := by
  unfold gp
  push_cast
  rw [pow_add]
  field_simp

/-- regrouping the coarse stochastic sum on the fine grid -/
lemma regroup_B (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n k j : ℕ) (d : ℕ → Ω → ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum B ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) n d ω =
      SS B t (n + k) (fun i ω => d (i / j) ω) (2 ^ n * j) ω := by
  unfold EthierKurtz.itoStepSum SS
  rw [sum_regroup]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ∀ r ∈ Finset.range j, d ((l * j + r) / j) ω *
      (B (((↑(l * j + r) : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ (n + k)) ω -
        B ((↑(l * j + r) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k)) ω) =
      d l ω * (B (((l * j + (r + 1) : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k)) ω -
        B (((l * j + r : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k)) ω) := by
    intro r hr
    rw [div_block (Finset.mem_range.1 hr)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_assoc]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum,
    Finset.sum_range_sub (fun r => B (((l * j + r : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k)) ω)]
  have h1 : ((l : ℝ≥0) + 1) * ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) / (2 : ℝ≥0) ^ n =
      ((l * j + j : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k) := by
    rw [show l * j + j = (l + 1) * j by ring, tp_s]
    push_cast; ring
  have h0 : (l : ℝ≥0) * ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) / (2 : ℝ≥0) ^ n =
      ((l * j + 0 : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k) := by
    rw [add_zero, tp_s]
  rw [h1, h0]

/-- (P3) consistency of the `t`-grid approximants with the `s`-grid approximants -/
lemma cons_le (t : ℝ≥0) (n k j : ℕ) (hj : j ≤ 2 ^ k) (c d : ℕ → Ω → ℝ) (ω : Ω) (H : ℝ → ℝ)
    (hHm : Measurable H) (c0 : ℝ) (hH : ∀ u, |H u| ≤ c0) :
    ∑ i ∈ Finset.range (2 ^ n * j), (c i ω - d (i / j) ω) ^ 2 * ((t : ℝ) / 2 ^ (n + k)) ≤
      2 * (∫ u in (0 : ℝ)..(t : ℝ), (EthierKurtz.itoStepValue t (n + k) c u ω - H u) ^ 2) +
      2 * ∫ u in (0 : ℝ)..(((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ),
        (EthierKurtz.itoStepValue ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) n d u ω - H u) ^ 2 := by
  have hK : 2 ^ n * j ≤ 2 ^ (n + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hj
  have hcell : ∀ i ∈ Finset.range (2 ^ n * j),
      (c i ω - d (i / j) ω) ^ 2 * ((t : ℝ) / 2 ^ (n + k)) ≤
      2 * (∫ u in gp t (n + k) i..gp t (n + k) (i + 1), (c i ω - H u) ^ 2) +
      2 * (∫ u in gp t (n + k) i..gp t (n + k) (i + 1), (d (i / j) ω - H u) ^ 2) := by
    intro i _
    have hle := gp_mono t (n + k) (Nat.le_add_right i 1)
    have e : 2 * (∫ u in gp t (n + k) i..gp t (n + k) (i + 1), (c i ω - H u) ^ 2) +
        2 * (∫ u in gp t (n + k) i..gp t (n + k) (i + 1), (d (i / j) ω - H u) ^ 2) =
        ∫ u in gp t (n + k) i..gp t (n + k) (i + 1),
          (2 * (c i ω - H u) ^ 2 + 2 * (d (i / j) ω - H u) ^ 2) := by
      rw [intervalIntegral.integral_add ((sqH_ii H hHm c0 hH _ _ _).const_mul _)
        ((sqH_ii H hHm c0 hH _ _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [e, ← gp_len t (n + k) i, ← cell_const hle]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (((sqH_ii H hHm c0 hH _ _ _).const_mul _).add ((sqH_ii H hHm c0 hH _ _ _).const_mul _))
      fun u _ => ?_
    nlinarith [sq_nonneg (c i ω + d (i / j) ω - 2 * H u)]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := cellsum_le t (n + k) c ω H _ hK hHm c0 hH
  have h2 : ∑ i ∈ Finset.range (2 ^ n * j),
      ∫ u in gp t (n + k) i..gp t (n + k) (i + 1), (d (i / j) ω - H u) ^ 2 =
      ∫ u in (0 : ℝ)..(((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ),
        (EthierKurtz.itoStepValue ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) n d u ω - H u) ^ 2 := by
    rw [Q_cells _ n d ω H hHm c0 hH, sum_regroup]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : ∀ r ∈ Finset.range j,
        ∫ u in gp t (n + k) (l * j + r)..gp t (n + k) (l * j + r + 1),
          (d ((l * j + r) / j) ω - H u) ^ 2 =
        ∫ u in gp t (n + k) (l * j + r)..gp t (n + k) (l * j + (r + 1)), (d l ω - H u) ^ 2 := by
      intro r hr
      rw [div_block (Finset.mem_range.1 hr)]
      rfl
    rw [Finset.sum_congr rfl e, intervalIntegral.sum_integral_adjacent_intervals
      (a := fun r => gp t (n + k) (l * j + r)) (fun r _ => sqH_ii H hHm c0 hH _ _ _)]
    simp only [add_zero]
    rw [gp_s, show l * j + j = (l + 1) * j by ring, gp_s]
  rw [h2]
  linarith

end Sums

section Expo
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma tail_K (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0)
    (n : ℕ) (c : ℕ → Ω → ℝ) (K : ℕ) (hK : K ≤ 2 ^ n)
    (hc : ∀ k : ℕ, k < K → Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (c k))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | ε ≤ |SS S.B t n c K ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * δ)))) + P {ω | δ < VV t n c K ω} := by
  have hm : ∀ k : ℕ, k < 2 ^ n →
      Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (cutK K c k) := by
    intro k _
    by_cases hk : k < K
    · have e : cutK K c k = c k := funext fun ω => if_pos hk
      rw [e]; exact hc k hk
    · have e : cutK K c k = fun _ => 0 := funext fun ω => if_neg hk
      rw [e]; exact measurable_const
  have h : P {ω | ε ≤ |SS S.B t n (cutK K c) K ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * δ)))) + P {ω | δ < VV t n (cutK K c) K ω} :=
    step_sum_tail_bound m P S hS t n (cutK K c) hm K hK ε δ hε hδ
  have e1 : ∀ ω, SS S.B t n (cutK K c) K ω = SS S.B t n c K ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by
      rw [cutK, if_pos (Finset.mem_range.1 hk)]
  have e2 : ∀ ω, VV t n (cutK K c) K ω = VV t n c K ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by
      rw [cutK, if_pos (Finset.mem_range.1 hk)]
  simp only [e1, e2] at h
  exact h

/-- second moment of a discrete exponential with bounded coefficients -/
lemma Zsq (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (t : ℝ≥0) (n : ℕ)
    (c : ℕ → Ω → ℝ)
    (hc : ∀ k : ℕ, k < 2 ^ n → Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (c k))
    (C : ℝ) (hC : ∀ k ω, |c k ω| ≤ C) (I : ℕ) (hI : I ≤ 2 ^ n) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (LL S.B t n c I ω) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (C ^ 2 * t)) := by
  haveI := hS.1
  have hc2 : ∀ k : ℕ, k < 2 ^ n →
      Measurable[S.ℱ ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n)] (fun ω => 2 * c k ω) :=
    fun k hk => (hc k hk).const_mul 2
  have h1 : ∫⁻ ω in univ, ENNReal.ofReal (Real.exp (LL S.B t n (fun k ω => 2 * c k ω) I ω)) ∂P =
      ∫⁻ ω in univ, ENNReal.ofReal (Real.exp (LL S.B t n (fun k ω => 2 * c k ω) 0 ω)) ∂P :=
    step_exponential_cond m P S hS t n _ hc2 0 I (Nat.zero_le _) hI univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h1
  have h0 : ∫⁻ ω, ENNReal.ofReal (Real.exp (LL S.B t n (fun k ω => 2 * c k ω) 0 ω)) ∂P = 1 := by
    simp [LL]
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (LL S.B t n c I ω) ^ 2) ≤
      ENNReal.ofReal (Real.exp (LL S.B t n (fun k ω => 2 * c k ω) I ω)) *
        ENNReal.ofReal (Real.exp (C ^ 2 * t)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sq, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have e : LL S.B t n c I ω + LL S.B t n c I ω =
        LL S.B t n (fun k ω => 2 * c k ω) I ω + VV t n c I ω := by
      unfold LL VV
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ω)
    have hV : VV t n c I ω ≤ C ^ 2 * t := by
      unfold VV
      have hh : 0 ≤ (t : ℝ) / 2 ^ n := by have := t.coe_nonneg; positivity
      calc ∑ k ∈ Finset.range I, c k ω ^ 2 * ((t : ℝ) / 2 ^ n)
          ≤ ∑ k ∈ Finset.range I, C ^ 2 * ((t : ℝ) / 2 ^ n) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ hh
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k ω) 2
        _ = (I : ℝ) * (C ^ 2 * ((t : ℝ) / 2 ^ n)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C ^ 2 * t := by
            have hIr : (I : ℝ) ≤ 2 ^ n := by exact_mod_cast hI
            have hT : 0 ≤ (t : ℝ) := t.coe_nonneg
            have : (I : ℝ) * ((t : ℝ) / 2 ^ n) ≤ (t : ℝ) := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
            calc (I : ℝ) * (C ^ 2 * ((t : ℝ) / 2 ^ n)) = C ^ 2 * ((I : ℝ) * ((t : ℝ) / 2 ^ n)) := by
                  ring
              _ ≤ C ^ 2 * t := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (LL S.B t n c I ω) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (LL S.B t n (fun k ω => 2 * c k ω) I ω)) *
          ENNReal.ofReal (Real.exp (C ^ 2 * t)) ∂P := lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (LL S.B t n (fun k ω => 2 * c k ω) I ω)) ∂P) *
          ENNReal.ofReal (Real.exp (C ^ 2 * t)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (C ^ 2 * t)) := by rw [h1, h0, one_mul]

end Expo

section Final
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- integrability from a second-moment bound -/
lemma int_of_sq {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ B) : Integrable f μ := by
  refine ⟨hf, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∫⁻ ω, (1 + ENNReal.ofReal (f ω ^ 2)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (f ω), sq_abs (f ω)]
    _ = μ univ + ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, lt_of_le_of_lt h hB.lt_top⟩

/-- Fatou for second moments -/
lemma sq_fatou {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable (f n))
    {B : ℝ≥0∞} (hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂μ ≤ B := by
  calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂μ
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω ^ 2)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        have : Tendsto (fun n => ENNReal.ofReal (f n ω ^ 2)) atTop
            (𝓝 (ENNReal.ofReal (g ω ^ 2))) := ENNReal.tendsto_ofReal (hω.pow 2)
        exact this.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ) atTop :=
        lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp ((hf n).pow_const 2))
    _ ≤ liminf (fun _ : ℕ => B) atTop := liminf_le_liminf (Eventually.of_forall hb)
    _ = B := liminf_const B

/-- `L¹` convergence from a.e. convergence and a uniform second-moment bound -/
lemma L1_conv {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂μ ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hgi : Integrable g μ := int_of_sq hg.aestronglyMeasurable hB (sq_fatou hf hb hlim)
  have hfi : ∀ n, Integrable (f n) μ := fun n => int_of_sq (hf n).aestronglyMeasurable hB (hb n)
  have hui : UnifIntegrable f 1 μ := by
    refine unifIntegrable_of' le_rfl ENNReal.one_ne_top (fun n => (hf n).stronglyMeasurable) ?_
    intro ε hε
    set b := B.toReal with hb_def
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    set C : ℝ≥0 := Real.toNNReal (b / ε + 1) with hC
    have hCr : (C : ℝ) = b / ε + 1 := Real.coe_toNNReal _ (by positivity)
    have hC0 : (0 : ℝ) < C := by rw [hCr]; positivity
    refine ⟨C, by exact_mod_cast hC0, fun n => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ x, ‖{x | C ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (1 / C) * ENNReal.ofReal (f n x ^ 2) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [Set.indicator_apply]
          split_ifs with h
          · rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm]
            apply ENNReal.ofReal_le_ofReal
            have h' : (C : ℝ) ≤ |f n x| := by
              have := NNReal.coe_le_coe.2 h
              simpa [Real.norm_eq_abs] using this
            rw [Real.norm_eq_abs, ← sq_abs, div_mul_eq_mul_div, one_mul, le_div_iff₀ hC0]
            nlinarith [abs_nonneg (f n x)]
          · simp
      _ = ENNReal.ofReal (1 / C) * ∫⁻ x, ENNReal.ofReal (f n x ^ 2) ∂μ :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((hf n).pow_const 2))
      _ ≤ ENNReal.ofReal (1 / C) * B := by gcongr; exact hb n
      _ = ENNReal.ofReal (b / C) := by
          rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity), ← hb_def]
          ring_nf
      _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ hC0, hCr, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
          linarith
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hgi) hui hlim
  refine tendsto_integral_of_L1 g hg.aestronglyMeasurable (Eventually.of_forall hfi) ?_
  simpa [eLpNorm_one_eq_lintegral_enorm] using hL

lemma B_adapted' (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (r : ℝ≥0) :
    Measurable[S.ℱ r] (S.B r) := by
  refine Measurable.of_comap_le ?_
  rw [hS.2.2.2.2.2.2.1 r]
  exact le_sup_of_le_left (le_iSup₂_of_le (f := fun s (_ : s ≤ r) =>
    MeasurableSpace.comap (S.B s) inferInstance ⊔ MeasurableSpace.comap (S.ε s) inferInstance)
    r le_rfl le_sup_left)

noncomputable def Hf (m : Params) (S : Setting Ω) (ω : Ω) (u : ℝ) : ℝ := m.σ (S.ε u.toNNReal ω)

noncomputable def Qf (m : Params) (S : Setting Ω) (T : ℝ≥0) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..(T : ℝ), (EthierKurtz.itoStepValue T n c u ω - Hf m S ω u) ^ 2

noncomputable def clampSeq (c0 : ℝ) (a : ℕ → ℕ → Ω → ℝ) (k n i : ℕ) (ω : Ω) : ℝ :=
  clamp c0 (a (n + k) i ω)

lemma abs_split {x y z M : ℝ} (e : y = x + z) : |x - M| ≤ |y - M| + |z| := by
  rw [e]
  calc |x - M| = |(x + z - M) - z| := by congr 1; ring
    _ ≤ |x + z - M| + |z| := abs_sub _ _

lemma abs_split2 {x y z M : ℝ} (e : x = y + z) : |x - M| ≤ |y - M| + |z| := by
  rw [e]
  calc |y + z - M| = |(y - M) + z| := by congr 1; ring
    _ ≤ |y - M| + |z| := abs_add_le _ _

lemma hKs_eq (t : ℝ≥0) (n k j : ℕ) :
    ((2 ^ n * j : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k) = (j : ℝ≥0) * t / (2 : ℝ≥0) ^ k := by
  rw [tp_s, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

theorem dya_main (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q : ℝ) (t : ℝ≥0) (k j : ℕ) (hj : j ≤ 2 ^ k) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k)] A) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (q ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * t)) ∧
    ∫ ω in A, Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) ∂P =
      ∫ ω in A, Real.exp (q * S.M ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) ω
        - q ^ 2 / 2 * sigSqInt m S ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) ω) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s = (j : ℝ≥0) * t / (2 : ℝ≥0) ^ k := ⟨_, rfl⟩
  rw [← hs] at hA ⊢
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = max |m.σ 0| |m.σ 1| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c0 := hc0def ▸ (abs_nonneg _).trans (le_max_left _ _)
  have hσ : ∀ i : Fin 2, |m.σ i| ≤ c0 := by
    intro i; rw [hc0def]; fin_cases i <;> simp
  have hH : ∀ ω u, |Hf m S ω u| ≤ c0 := fun ω u => hσ _
  have hHm : ∀ ω, Measurable (Hf m S ω) := fun ω => epsG_path hR (fun i => m.σ i) ω
  have hc0sq : c0 ^ 2 ≤ max (m.σ 0 ^ 2) (m.σ 1 ^ 2) := by
    rcases max_choice |m.σ 0| |m.σ 1| with h | h
    · rw [hc0def, h, sq_abs]; exact le_max_left _ _
    · rw [hc0def, h, sq_abs]; exact le_max_right _ _
  have hBm : ∀ r, Measurable (S.B r) := fun r => (B_adapted' m hS r).mono (S.ℱ.le r) le_rfl
  obtain ⟨a, ha, -, hQt, hSt⟩ := hS.2.2.2.2.2.2.2.1.2 t
  obtain ⟨b, hb, -, hQs, hSs⟩ := hS.2.2.2.2.2.2.2.1.2 s
  have hQt' : TendstoInMeasure P (fun n ω => Qf m S t (a n) n ω) atTop (fun _ => 0) := hQt
  have hQs' : TendstoInMeasure P (fun n ω => Qf m S s (b n) n ω) atTop (fun _ => 0) := hQs
  have hKf : ∀ n, 2 ^ n * j ≤ 2 ^ (n + k) := fun n => by
    rw [pow_add]; exact Nat.mul_le_mul_left _ hj
  -- truncation errors
  have htr : ∀ K : ℕ → ℕ, (∀ n, K n ≤ 2 ^ (n + k)) → TendstoInMeasure P
      (fun n ω => SS S.B t (n + k) (fun i ω => a (n + k) i ω - clampSeq c0 a k n i ω) (K n) ω)
      atTop (fun _ => 0) := by
    intro K hK
    refine tim_tail (V := fun n ω =>
        VV t (n + k) (fun i ω => a (n + k) i ω - clampSeq c0 a k n i ω) (K n) ω)
      (fun n ε δ hε hδ => tail_K m P S hS t (n + k) _ (K n) (hK n)
        (fun i hi => (ha (n + k) i (lt_of_lt_of_le hi (hK n))).sub
          (clamp_meas (ha (n + k) i (lt_of_lt_of_le hi (hK n))))) ε δ hε hδ) ?_
    refine tim_le one_pos (fun n ω => ?_) (tim_shift hQt' k)
    rw [one_mul, abs_of_nonneg (VV_nonneg _ _ _ _ _)]
    exact (trunc_le t (n + k) (a (n + k)) ω (Hf m S ω) (hHm ω) c0 (hH ω) (K n) (hK n)).trans
      (le_abs_self _)
  -- the four error processes
  obtain ⟨X1, hX1⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = SS S.B t (n + k) (clampSeq c0 a k n) (2 ^ (n + k)) ω - S.M t ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = VV t (n + k) (clampSeq c0 a k n) (2 ^ (n + k)) ω - sigSqInt m S t ω :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = SS S.B t (n + k) (clampSeq c0 a k n) (2 ^ n * j) ω - S.M s ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = VV t (n + k) (clampSeq c0 a k n) (2 ^ n * j) ω - sigSqInt m S s ω :=
    ⟨_, fun _ _ => rfl⟩
  have TX1 : TendstoInMeasure P X1 atTop (fun _ => 0) := by
    refine tim_comb (tim_shift (tim_sub hSt) k) (htr (fun n => 2 ^ (n + k)) (fun n => le_rfl))
      (fun n ω => ?_)
    rw [hX1]
    exact abs_split (SS_decomp S.B t (n + k) (a (n + k)) (clampSeq c0 a k n) (2 ^ (n + k)) ω)
  have TY1 : TendstoInMeasure P Y1 atTop (fun _ => 0) := by
    refine tim_of_bound (C := c0 ^ 2 * (t : ℝ)) (by positivity) (fun η hη n ω => ?_)
      (tim_shift hQt' k)
    have h := qv_le t (n + k) (a (n + k)) ω (Hf m S ω) (hHm ω) c0 hc0 (hH ω) (2 ^ (n + k)) le_rfl
      η hη
    rw [gp_full] at h
    rw [hY1, show η * (c0 ^ 2 * (t : ℝ)) = η * c0 ^ 2 * t by ring]
    exact h
  have TY2 : TendstoInMeasure P Y2 atTop (fun _ => 0) := by
    refine tim_of_bound (C := c0 ^ 2 * (t : ℝ)) (by positivity) (fun η hη n ω => ?_)
      (tim_shift hQt' k)
    have h := qv_le t (n + k) (a (n + k)) ω (Hf m S ω) (hHm ω) c0 hc0 (hH ω) (2 ^ n * j) (hKf n)
      η hη
    rw [gp_s, gp_full, ← hs] at h
    rw [hY2, show η * (c0 ^ 2 * (t : ℝ)) = η * c0 ^ 2 * t by ring]
    exact h
  have TX2 : TendstoInMeasure P X2 atTop (fun _ => 0) := by
    have T1 : TendstoInMeasure P (fun n ω =>
        SS S.B t (n + k) (fun i ω => b n (i / j) ω) (2 ^ n * j) ω - S.M s ω) atTop (fun _ => 0) := by
      refine tim_le one_pos (fun n ω => ?_) (tim_sub hSs)
      rw [one_mul, hs, regroup_B]
    have Tq : TendstoInMeasure P (fun n ω => Qf m S t (a (n + k)) (n + k) ω + Qf m S s (b n) n ω)
        atTop (fun _ => 0) :=
      tim_comb (tim_shift hQt' k) hQs' (fun n ω => abs_add_le _ _)
    have T2 : TendstoInMeasure P (fun n ω =>
        SS S.B t (n + k) (fun i ω => a (n + k) i ω - b n (i / j) ω) (2 ^ n * j) ω)
        atTop (fun _ => 0) := by
      refine tim_tail (V := fun n ω =>
          VV t (n + k) (fun i ω => a (n + k) i ω - b n (i / j) ω) (2 ^ n * j) ω)
        (fun n ε δ hε hδ => tail_K m P S hS t (n + k) _ (2 ^ n * j) (hKf n) (fun i hi => ?_)
          ε δ hε hδ) ?_
      · have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
        have hdiv : i / j < 2 ^ n := (Nat.div_lt_iff_lt_mul hj0).2 hi
        have hle : ((i / j : ℕ) : ℝ≥0) * s / (2 : ℝ≥0) ^ n ≤ (i : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k) := by
          rw [hs, ← tp_s]
          gcongr
          exact_mod_cast Nat.div_mul_le_self i j
        exact (ha (n + k) i (lt_of_lt_of_le hi (hKf n))).sub
          ((hb n (i / j) hdiv).mono (S.ℱ.mono hle) le_rfl)
      · refine tim_le two_pos (fun n ω => ?_) Tq
        rw [abs_of_nonneg (VV_nonneg _ _ _ _ _)]
        have h := cons_le t n k j hj (a (n + k)) (b n) ω (Hf m S ω) (hHm ω) c0 (hH ω)
        rw [← hs] at h
        have h' : VV t (n + k) (fun i ω => a (n + k) i ω - b n (i / j) ω) (2 ^ n * j) ω ≤
            2 * Qf m S t (a (n + k)) (n + k) ω + 2 * Qf m S s (b n) n ω := h
        linarith [le_abs_self (Qf m S t (a (n + k)) (n + k) ω + Qf m S s (b n) n ω)]
    have T23 : TendstoInMeasure P (fun n ω =>
        SS S.B t (n + k) (fun i ω => a (n + k) i ω - b n (i / j) ω) (2 ^ n * j) ω -
          SS S.B t (n + k) (fun i ω => a (n + k) i ω - clampSeq c0 a k n i ω) (2 ^ n * j) ω)
        atTop (fun _ => 0) :=
      tim_comb T2 (htr (fun n => 2 ^ n * j) hKf) (fun n ω => abs_sub _ _)
    refine tim_comb T1 T23 (fun n ω => ?_)
    rw [hX2]
    apply abs_split2
    have e1 := SS_decomp S.B t (n + k) (a (n + k)) (fun i ω => b n (i / j) ω) (2 ^ n * j) ω
    have e2 := SS_decomp S.B t (n + k) (a (n + k)) (clampSeq c0 a k n) (2 ^ n * j) ω
    linarith
  -- combined error and an a.e. subsequence
  obtain ⟨D, hD⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = (|X1 n ω| + |Y1 n ω|) + (|X2 n ω| + |Y2 n ω|) := ⟨_, fun _ _ => rfl⟩
  have TD : TendstoInMeasure P D atTop (fun _ => 0) := by
    have Ta := tim_comb TX1 TY1 (Z := fun n ω => |X1 n ω| + |Y1 n ω|)
      (fun n ω => le_of_eq (abs_of_nonneg (by positivity)))
    have Tb := tim_comb TX2 TY2 (Z := fun n ω => |X2 n ω| + |Y2 n ω|)
      (fun n ω => le_of_eq (abs_of_nonneg (by positivity)))
    refine tim_comb Ta Tb (fun n ω => ?_)
    rw [hD]; exact abs_add_le _ _
  obtain ⟨ns, -, hns⟩ := TD.exists_seq_tendsto_ae
  -- the discrete exponentials
  obtain ⟨Zt, hZt⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = Real.exp (LL S.B t (n + k) (fun i ω => q * clampSeq c0 a k n i ω) (2 ^ (n + k)) ω) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Zs, hZs⟩ : ∃ f : ℕ → Ω → ℝ, ∀ n ω,
      f n ω = Real.exp (LL S.B t (n + k) (fun i ω => q * clampSeq c0 a k n i ω) (2 ^ n * j) ω) :=
    ⟨_, fun _ _ => rfl⟩
  have hcm : ∀ n i : ℕ, i < 2 ^ (n + k) → Measurable[S.ℱ ((i : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k))]
      (fun ω => q * clampSeq c0 a k n i ω) := fun n i hi => (clamp_meas (ha (n + k) i hi)).const_mul q
  have hZtm : ∀ n, Measurable (Zt n) := fun n => by
    rw [show Zt n = _ from funext (hZt n)]
    exact LL_meas S.B hBm t (n + k) _ _ fun i hi => (hcm n i hi).mono (S.ℱ.le _) le_rfl
  have hZsm : ∀ n, Measurable (Zs n) := fun n => by
    rw [show Zs n = _ from funext (hZs n)]
    exact LL_meas S.B hBm t (n + k) _ _ fun i hi =>
      (hcm n i (lt_of_lt_of_le hi (hKf n))).mono (S.ℱ.le _) le_rfl
  have hcb : ∀ n i ω, |q * clampSeq c0 a k n i ω| ≤ |q| * c0 := fun n i ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (clamp_abs hc0 _) (abs_nonneg q)
  have hbt : ∀ n, ∫⁻ ω, ENNReal.ofReal (Zt n ω ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp ((|q| * c0) ^ 2 * t)) := fun n => by
    simp only [hZt]
    exact Zsq m P S hS t (n + k) _ (hcm n) (|q| * c0) (hcb n) _ le_rfl
  have hbs : ∀ n, ∫⁻ ω, ENNReal.ofReal (Zs n ω ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp ((|q| * c0) ^ 2 * t)) := fun n => by
    simp only [hZs]
    exact Zsq m P S hS t (n + k) _ (hcm n) (|q| * c0) (hcb n) _ (hKf n)
  have heqZ : ∀ n, ∫ ω in A, Zt n ω ∂P = ∫ ω in A, Zs n ω ∂P := fun n => by
    have hA' : MeasurableSet[S.ℱ (((2 ^ n * j : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ (n + k))] A := by
      rw [hKs_eq, ← hs]; exact hA
    have h := step_exponential_cond m P S hS t (n + k) (fun i ω => q * clampSeq c0 a k n i ω)
      (hcm n) (2 ^ n * j) (2 ^ (n + k)) (hKf n) le_rfl A hA'
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by rw [hZt]; exact (Real.exp_pos _).le)
        (hZtm n).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => by rw [hZs]; exact (Real.exp_pos _).le)
        (hZsm n).aestronglyMeasurable]
    congr 1
    simp only [hZt, hZs]
    exact h
  -- pointwise convergence along the subsequence
  have hconv : ∀ᵐ ω ∂P,
      Tendsto (fun i => Zt (ns i) ω) atTop
        (𝓝 (Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω))) ∧
      Tendsto (fun i => Zs (ns i) ω) atTop
        (𝓝 (Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω))) := by
    filter_upwards [hns] with ω hω
    have b1 : ∀ i, |X1 (ns i) ω| ≤ D (ns i) ω := fun i => by
      rw [hD]; linarith [abs_nonneg (Y1 (ns i) ω), abs_nonneg (X2 (ns i) ω), abs_nonneg (Y2 (ns i) ω)]
    have b2 : ∀ i, |Y1 (ns i) ω| ≤ D (ns i) ω := fun i => by
      rw [hD]; linarith [abs_nonneg (X1 (ns i) ω), abs_nonneg (X2 (ns i) ω), abs_nonneg (Y2 (ns i) ω)]
    have b3 : ∀ i, |X2 (ns i) ω| ≤ D (ns i) ω := fun i => by
      rw [hD]; linarith [abs_nonneg (Y1 (ns i) ω), abs_nonneg (X1 (ns i) ω), abs_nonneg (Y2 (ns i) ω)]
    have b4 : ∀ i, |Y2 (ns i) ω| ≤ D (ns i) ω := fun i => by
      rw [hD]; linarith [abs_nonneg (Y1 (ns i) ω), abs_nonneg (X2 (ns i) ω), abs_nonneg (X1 (ns i) ω)]
    have c1 := (tends_of_D hω b1).add_const (S.M t ω)
    have c2 := (tends_of_D hω b2).add_const (sigSqInt m S t ω)
    have c3 := (tends_of_D hω b3).add_const (S.M s ω)
    have c4 := (tends_of_D hω b4).add_const (sigSqInt m S s ω)
    simp only [hX1, hY1, hX2, hY2, sub_add_cancel, zero_add] at c1 c2 c3 c4
    constructor
    · simp only [hZt, LL_eq]
      exact ((c1.const_mul q).sub (c2.const_mul (q ^ 2 / 2))).rexp
    · simp only [hZs, LL_eq]
      exact ((c3.const_mul q).sub (c4.const_mul (q ^ 2 / 2))).rexp
  have hEtm : Measurable fun ω => Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) :=
    Real.measurable_exp.comp (((M_meas m P S hS t).const_mul q).sub
      ((sigSqInt_meas m hR t).const_mul _))
  have hEsm : Measurable fun ω => Real.exp (q * S.M s ω - q ^ 2 / 2 * sigSqInt m S s ω) :=
    Real.measurable_exp.comp (((M_meas m P S hS s).const_mul q).sub
      ((sigSqInt_meas m hR s).const_mul _))
  constructor
  · refine (sq_fatou (fun i => hZtm (ns i)) (fun i => hbt (ns i)) (hconv.mono fun ω h => h.1)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0sq (sq_nonneg q)) t.coe_nonneg
  · have hLt := L1_conv (μ := P.restrict A) (fun i => hZtm (ns i)) hEtm ENNReal.ofReal_ne_top
      (fun i => (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hbt (ns i)))
      (ae_restrict_of_ae (hconv.mono fun ω h => h.1))
    have hLs := L1_conv (μ := P.restrict A) (fun i => hZsm (ns i)) hEsm ENNReal.ofReal_ne_top
      (fun i => (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hbs (ns i)))
      (ae_restrict_of_ae (hconv.mono fun ω h => h.2))
    exact tendsto_nhds_unique hLt (hLs.congr fun i => (heqZ (ns i)).symm)

end Final

end MFIrrevDYA

open MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q : ℝ) (t : ℝ≥0) (k j : ℕ) (hj : j ≤ 2 ^ k) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k)] A) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.exp (q ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * t)) ∧
    ∫ ω in A, Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) ∂P =
      ∫ ω in A, Real.exp (q * S.M ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) ω
        - q ^ 2 / 2 * sigSqInt m S ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ k) ω) ∂P :=
  MFIrrevDYA.dya_main m P S hS q t k j hj A hA
