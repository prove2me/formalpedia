-- Prove2me | solution 1 for MFIrrev.Equilibrium.exp_sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:20:50.430646+00:00
-- url     : https://prove2.me/submissions/a7ff49ec-f195-4171-96b3-1ec85073a2c4

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_33.hex_b9.Thm_MFIrrev_Equilibrium_ito_exp_martingale
import Theorems.hex_4d.hex_03.Thm_MFIrrev_Equilibrium_exp_mart_lintegral

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevWIN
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

lemma pw_bound (m : Params) {S : Setting Ω} (hR : Reg S) (c : ℝ) (ω : Ω) {u s : ℝ≥0} {L : ℝ}
    (hus : u ≤ s) (hs1 : (s : ℝ) ≤ u + L) :
    Real.exp (c * (S.M s ω - S.M u ω)) ≤ Real.exp (c ^ 2 * smax m * L) *
      Real.exp (c * (S.M s ω - S.M u ω) - c ^ 2 * (sigSqInt m S s ω - sigSqInt m S u ω)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  obtain ⟨h0, h1⟩ := sig_incr m hR ω hus
  have h3 : ((s : ℝ) - u) ≤ L := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (smax_nonneg m)
  have h2 : sigSqInt m S s ω - sigSqInt m S u ω ≤ smax m * L := by linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
  nlinarith

lemma weak_type (m : Params) {P : Measure Ω} {S : Setting Ω} (hS : IsSetting m P S) (q : ℝ)
    {u : ℝ≥0} (t : ℕ → ℝ≥0) (ht : Monotone t) (hut : u ≤ t 0) (K : ℕ) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal l * P {ω | ∃ k ≤ K, l <
      Real.exp (q * S.M (t k) ω - q ^ 2 / 2 * sigSqInt m S (t k) ω) /
        Real.exp (q * S.M u ω - q ^ 2 / 2 * sigSqInt m S u ω)} ≤ 1 := by
  have : IsProbabilityMeasure P := hS.1
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0 → Ω → ℝ,
      Z = fun t ω => Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) := ⟨_, rfl⟩
  have hmart : Martingale Z S.ℱ P := hZ ▸ ito_exp_martingale m P S hS q
  have hZe : ∀ t ω, Real.exp (q * S.M t ω - q ^ 2 / 2 * sigSqInt m S t ω) = Z t ω :=
    fun t ω => by rw [hZ]
  simp_rw [hZe]
  have hZpos : ∀ t ω, 0 < Z t ω := fun t ω => by rw [hZ]; exact Real.exp_pos _
  have hZad : ∀ t, Measurable[S.ℱ t] (Z t) := fun t => (hmart.1 t).measurable
  have hZm : ∀ t, Measurable (Z t) := fun t => (hZad t).mono (S.ℱ.le t) le_rfl
  have heml : ∀ {a b : ℝ≥0}, a ≤ b → ∀ U : Ω → ℝ≥0∞, Measurable[S.ℱ a] U →
      ∫⁻ ω, U ω * ENNReal.ofReal (Z b ω) ∂P = ∫⁻ ω, U ω * ENNReal.ofReal (Z a ω) ∂P := by
    intro a b hab U hU
    have := exp_mart_lintegral m P S hS q hab U hU
    simpa only [hZe] using this
  obtain ⟨w, hw⟩ : ∃ w : Ω → ℝ≥0∞, w = fun ω => ENNReal.ofReal (1 / Z u ω) := ⟨_, rfl⟩
  have hwm : ∀ a, u ≤ a → Measurable[S.ℱ a] w := fun a ha => by
    rw [hw]; exact (((hZad u).mono (S.ℱ.mono ha) le_rfl).const_div 1).ennreal_ofReal
  have hwZ : ∀ t ω, ENNReal.ofReal (Z t ω / Z u ω) = w ω * ENNReal.ofReal (Z t ω) := by
    intro t ω
    rw [hw, ← ENNReal.ofReal_mul (by have := hZpos u ω; positivity)]
    congr 1; field_simp
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → Ω → ℝ, R = fun k ω => Z (t k) ω / Z u ω := ⟨_, rfl⟩
  have hRm : ∀ i k, i ≤ k → Measurable[S.ℱ (t k)] (R i) := fun i k hik => by
    rw [hRdef]
    exact ((hZad (t i)).mono (S.ℱ.mono (ht hik)) le_rfl).div
      ((hZad u).mono (S.ℱ.mono (hut.trans (ht (Nat.zero_le k)))) le_rfl)
  have hEset : {ω | ∃ k ≤ K, l < Z (t k) ω / Z u ω} = {ω | ∃ k ≤ K, l < R k ω} := by
    rw [hRdef]
  rw [hEset]
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set Ω,
      A = fun k => {ω | l < R k ω} ∩ ⋂ i : Fin k, {ω | R i ω ≤ l} := ⟨_, rfl⟩
  have hAm : ∀ k, MeasurableSet[S.ℱ (t k)] (A k) := fun k => by
    rw [hA]
    exact (measurableSet_lt measurable_const (hRm k k le_rfl)).inter
      (MeasurableSet.iInter fun i => measurableSet_le (hRm i k i.2.le) measurable_const)
  have hAm' : ∀ k, MeasurableSet (A k) := fun k => S.ℱ.le _ _ (hAm k)
  have hdisj : ∀ k k', k < k' → Disjoint (A k) (A k') := by
    intro k k' hkk
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [hA] at h1 h2
    have := (Set.mem_iInter.1 h2.2) ⟨k, hkk⟩
    simp only [Set.mem_setOf_eq] at this
    exact absurd h1.1 (not_lt.2 this)
  have hcover : {ω | ∃ k ≤ K, l < R k ω} ⊆ ⋃ k ∈ Finset.range (K + 1), A k := by
    rintro ω ⟨k, hk, hlk⟩
    classical
    have hex : ∃ k, l < R k ω := ⟨k, hlk⟩
    refine Set.mem_biUnion (x := Nat.find hex) ?_ ?_
    · simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le ((Nat.find_min' hex hlk).trans hk)
    · rw [hA]
      refine ⟨Nat.find_spec hex, Set.mem_iInter.2 fun i => ?_⟩
      exact not_lt.1 (Nat.find_min hex i.2)
  -- each piece
  have hpiece : ∀ k ∈ Finset.range (K + 1), ENNReal.ofReal l * P (A k) ≤
      ∫⁻ ω, (A k).indicator w ω * ENNReal.ofReal (Z (t K) ω) ∂P := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [heml (ht hkK) _ ((hwm _ (hut.trans (ht (Nat.zero_le k)))).indicator (hAm k)),
      ← lintegral_indicator_const (hAm' k)]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ A k
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← hwZ]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hA] at h
      have := h.1
      simp only [Set.mem_setOf_eq] at this
      rw [hRdef] at this
      exact this.le
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  have hsum_le : ∀ ω, ∑ k ∈ Finset.range (K + 1), (A k).indicator w ω ≤ w ω := by
    intro ω
    by_cases h : ∃ k ∈ Finset.range (K + 1), ω ∈ A k
    · obtain ⟨k, hk, hωk⟩ := h
      rw [Finset.sum_eq_single_of_mem k hk (fun j _ hjk => Set.indicator_of_notMem (fun hωj => by
        rcases lt_or_gt_of_ne hjk with h' | h'
        · exact Set.disjoint_left.1 (hdisj j k h') hωj hωk
        · exact Set.disjoint_left.1 (hdisj k j h') hωk hωj) _)]
      exact Set.indicator_le_self _ _ _
    · push_neg at h
      rw [Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (h k hk) _]
      exact zero_le
  have hwmeas : Measurable w := hwm u le_rfl |>.mono (S.ℱ.le u) le_rfl
  calc ENNReal.ofReal l * P {ω | ∃ k ≤ K, l < R k ω}
      ≤ ENNReal.ofReal l * P (⋃ k ∈ Finset.range (K + 1), A k) := by gcongr
    _ ≤ ENNReal.ofReal l * ∑ k ∈ Finset.range (K + 1), P (A k) := by
        gcongr; exact measure_biUnion_finset_le _ _
    _ = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal l * P (A k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1), ∫⁻ ω, (A k).indicator w ω * ENNReal.ofReal (Z (t K) ω) ∂P :=
        Finset.sum_le_sum hpiece
    _ = ∫⁻ ω, ∑ k ∈ Finset.range (K + 1), (A k).indicator w ω * ENNReal.ofReal (Z (t K) ω) ∂P :=
        (lintegral_finset_sum _ fun k _ =>
          (hwmeas.indicator (hAm' k)).mul (hZm _).ennreal_ofReal).symm
    _ ≤ ∫⁻ ω, w ω * ENNReal.ofReal (Z (t K) ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul' (hsum_le ω) le_rfl
    _ = ∫⁻ ω, w ω * ENNReal.ofReal (Z u ω) ∂P :=
        heml (hut.trans (ht (Nat.zero_le K))) w (hwm u le_rfl)
    _ = ∫⁻ ω, 1 ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← hwZ, div_self (hZpos u ω).ne', ENNReal.ofReal_one]
    _ = 1 := by simp

lemma geom_two (n : ℕ) : ∑ i ∈ Finset.range n, (2:ℝ) ^ (i + 1) = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma lc_real (n : ℕ) (y : ℝ) (hy : y ≤ 2 ^ n) :
    y ≤ 1 + ∑ i ∈ Finset.range n, (if (2:ℝ) ^ i < y then (2:ℝ) ^ (i + 1) else 0) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : y ≤ 2 ^ n
    · have := ih h
      have h0 : 0 ≤ (if (2:ℝ) ^ n < y then (2:ℝ) ^ (n + 1) else 0) := by
        split_ifs <;> positivity
      linarith
    · push_neg at h
      have hall : ∀ i ∈ Finset.range n,
          (if (2:ℝ) ^ i < y then (2:ℝ) ^ (i + 1) else 0) = 2 ^ (i + 1) := by
        intro i hi
        have : (2:ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
        rw [if_pos (lt_of_le_of_lt this h)]
      rw [Finset.sum_congr rfl hall, geom_two, if_pos h]
      have : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have e : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [e] at hy ⊢
      linarith

lemma lc_enn {P : Measure Ω} [IsProbabilityMeasure P] (Y : Ω → ℝ≥0∞) (hY : Measurable Y)
    (hfin : ∀ ω, Y ω ≠ ⊤)
    (htail : ∀ i : ℕ, P {ω | (2:ℝ≥0∞) ^ i < Y ω} ≤ (4⁻¹ : ℝ≥0∞) ^ i) :
    ∫⁻ ω, Y ω ∂P ≤ 5 := by
  have hpt : ∀ ω, Y ω ≤ 1 + ∑' i : ℕ, 2 ^ (i + 1) * {ω | (2:ℝ≥0∞) ^ i < Y ω}.indicator 1 ω := by
    intro ω
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ω).toReal (by norm_num : (1:ℝ) < 2)
    have h := lc_real n (Y ω).toReal hn.le
    have hiff : ∀ i : ℕ, (2:ℝ) ^ i < (Y ω).toReal ↔ (2:ℝ≥0∞) ^ i < Y ω := by
      intro i
      rw [show (2:ℝ≥0∞) ^ i = ENNReal.ofReal (2 ^ i) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
        ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hfin ω)]
    calc Y ω = ENNReal.ofReal (Y ω).toReal := (ENNReal.ofReal_toReal (hfin ω)).symm
      _ ≤ ENNReal.ofReal (1 + ∑ i ∈ Finset.range n,
            (if (2:ℝ) ^ i < (Y ω).toReal then (2:ℝ) ^ (i + 1) else 0)) :=
          ENNReal.ofReal_le_ofReal h
      _ = 1 + ∑ i ∈ Finset.range n, 2 ^ (i + 1) * {ω | (2:ℝ≥0∞) ^ i < Y ω}.indicator 1 ω := by
          rw [ENNReal.ofReal_add zero_le_one
              (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity),
            ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg
              (fun i _ => by split_ifs <;> positivity)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hh : (2:ℝ≥0∞) ^ i < Y ω
          · rw [if_pos ((hiff i).2 hh),
              Set.indicator_of_mem (show ω ∈ {ω | (2:ℝ≥0∞) ^ i < Y ω} from hh)]
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
            simp
          · rw [if_neg (fun h' => hh ((hiff i).1 h')),
              Set.indicator_of_notMem (show ω ∉ {ω | (2:ℝ≥0∞) ^ i < Y ω} from hh)]
            simp
      _ ≤ _ := add_le_add le_rfl (ENNReal.sum_le_tsum _)
  have hEm : ∀ i : ℕ, MeasurableSet {ω | (2:ℝ≥0∞) ^ i < Y ω} := fun i =>
    measurableSet_lt measurable_const hY
  have h24 : (2:ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc ∫⁻ ω, Y ω ∂P
      ≤ ∫⁻ ω, 1 + ∑' i : ℕ, 2 ^ (i + 1) * {ω | (2:ℝ≥0∞) ^ i < Y ω}.indicator 1 ω ∂P :=
        lintegral_mono hpt
    _ = 1 + ∑' i : ℕ, 2 ^ (i + 1) * P {ω | (2:ℝ≥0∞) ^ i < Y ω} := by
        have hmi : ∀ i : ℕ, AEMeasurable (fun ω => (2:ℝ≥0∞) ^ (i + 1) *
            {ω | (2:ℝ≥0∞) ^ i < Y ω}.indicator 1 ω) P := fun i =>
          ((measurable_one.indicator (hEm i)).const_mul _).aemeasurable
        rw [lintegral_add_left measurable_const, lintegral_tsum hmi]
        simp only [lintegral_const, measure_univ, mul_one]
        congr 1
        refine tsum_congr fun i => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hEm i)),
          lintegral_indicator_one (hEm i)]
    _ ≤ 1 + ∑' i : ℕ, 2 ^ (i + 1) * (4⁻¹ : ℝ≥0∞) ^ i := by
        gcongr with i; exact htail i
    _ = 1 + ∑' i : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ i := by
        congr 1; refine tsum_congr fun i => ?_
        rw [pow_succ, mul_comm ((2:ℝ≥0∞) ^ i) 2, mul_assoc, ← mul_pow, h24]
    _ = 5 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        norm_num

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

theorem win_main (m : Params) (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) (c : ℝ)
    {u u' : ℝ≥0} {L : ℝ} (hu : u ≤ u') (hu1 : (u' : ℝ) ≤ u + L) :
    ∫⁻ ω, ⨆ s : Icc u u', ENNReal.ofReal (Real.exp (c * (S.M s ω - S.M u ω))) ∂P ≤
      ENNReal.ofReal (5 * Real.exp (c ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * L)) := by
  have hP : IsProbabilityMeasure P := hS.1
  have hR := reg_of m P S hS
  obtain ⟨f, hf⟩ : ∃ f : ℝ≥0 → Ω → ℝ≥0∞,
      f = fun s ω => ENNReal.ofReal (Real.exp (c * (S.M s ω - S.M u ω))) := ⟨_, rfl⟩
  have hfe : ∀ s ω, ENNReal.ofReal (Real.exp (c * (S.M s ω - S.M u ω))) = f s ω :=
    fun s ω => by rw [hf]
  simp_rw [hfe]
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Ω → ℝ≥0∞,
      G = fun j ω => ⨆ k : Fin (2 ^ j + 1), f (tau u u' j k) ω := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ → Ω → ℝ, y = fun j k ω =>
      Real.exp (c * (S.M (tau u u' j k) ω - S.M u ω) -
        c ^ 2 * (sigSqInt m S (tau u u' j k) ω - sigSqInt m S u ω)) := ⟨_, rfl⟩
  have hfm : ∀ s, Measurable (f s) := fun s => by
    rw [hf]; exact (((hR.Mmeas _).sub (hR.Mmeas u)).const_mul c).exp.ennreal_ofReal
  have hym : ∀ j k, Measurable (y j k) := fun j k => by
    rw [hy]
    exact ((((hR.Mmeas _).sub (hR.Mmeas u)).const_mul c).sub
      (((sigSqInt_meas m hR _).sub (sigSqInt_meas m hR u)).const_mul _)).exp
  have hGm : ∀ j, Measurable (G j) := fun j => by
    rw [hG]; exact Measurable.iSup fun k => hfm _
  have hGmono : Monotone G := by
    refine monotone_nat_of_le_succ fun j ω => ?_
    rw [hG]
    refine iSup_le fun k => ?_
    have hk : 2 * (k : ℕ) < 2 ^ (j + 1) + 1 := by have := k.2; rw [pow_succ]; omega
    refine le_trans (le_of_eq ?_)
      (le_iSup (fun k' : Fin (2 ^ (j + 1) + 1) => f (tau u u' (j + 1) k') ω) ⟨2 * k, hk⟩)
    simp only [tau_double]
  have hpt : ∀ ω, (⨆ s : Icc u u', f s ω) ≤ ⨆ j, G j ω := by
    intro ω
    refine iSup_le fun ⟨s, hs⟩ => ?_
    obtain ⟨k, hk, hlim⟩ := tau_approx hu hs
    have hcont : Continuous fun t => f t ω := by
      rw [hf]
      exact ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul ((hR.Mcont ω).sub continuous_const)))
    have := (hcont.tendsto s).comp hlim
    refine le_of_tendsto' this fun j => ?_
    refine le_trans ?_ (le_iSup (fun j => G j ω) j)
    rw [hG]
    exact le_iSup (fun k' : Fin (2 ^ j + 1) => f (tau u u' j k') ω)
      ⟨k j, Nat.lt_succ_of_le (hk j)⟩
  -- the layer-cake bound for each grid
  have hY : ∀ j, ∫⁻ ω, ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal (y j k ω) ∂P ≤ 5 := by
    intro j
    refine lc_enn _ (Measurable.iSup fun k => (hym j k).ennreal_ofReal)
      (fun ω => ?_) (fun i => ?_)
    · exact ne_of_lt (iSup_lt_iff.2 ⟨(Finset.univ.sup fun k : Fin (2 ^ j + 1) =>
        ENNReal.ofReal (y j k ω)) + 1, by
          refine lt_of_le_of_lt (le_refl _) (ENNReal.add_lt_top.2 ⟨?_, ENNReal.one_lt_top⟩)
          exact (Finset.sup_lt_iff (ENNReal.zero_lt_top)).2 fun k _ => ENNReal.ofReal_lt_top,
        fun k => le_trans (Finset.le_sup (f := fun k : Fin (2 ^ j + 1) =>
          ENNReal.ofReal (y j k ω)) (Finset.mem_univ k)) le_self_add⟩)
    · have hsub : {ω | (2:ℝ≥0∞) ^ i < ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal (y j k ω)} ⊆
          {ω | ∃ k ≤ 2 ^ j, (4:ℝ) ^ i <
            Real.exp ((2 * c) * S.M (tau u u' j k) ω - (2 * c) ^ 2 / 2 *
              sigSqInt m S (tau u u' j k) ω) /
            Real.exp ((2 * c) * S.M u ω - (2 * c) ^ 2 / 2 * sigSqInt m S u ω)} := by
        intro ω hω
        have hω' : (2:ℝ≥0∞) ^ i < ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal (y j k ω) := hω
        obtain ⟨k, hk⟩ := lt_iSup_iff.1 hω'
        refine ⟨k, Nat.lt_succ_iff.1 k.2, ?_⟩
        have h1 : (2:ℝ) ^ i < y j k ω := by
          rw [show (2:ℝ≥0∞) ^ i = ENNReal.ofReal (2 ^ i) by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]] at hk
          exact (ENNReal.ofReal_lt_ofReal_iff (by rw [hy]; exact Real.exp_pos _)).1 hk
        have h2 : (4:ℝ) ^ i < y j k ω ^ 2 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
          exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        convert h2 using 1
        rw [hy, ← Real.exp_sub]
        dsimp only
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hwt := weak_type m hS (2 * c) (tau u u' j) (tau_mono u u' j)
        (le_of_eq (tau_zero u u' j).symm) (2 ^ j) (l := 4 ^ i) (by positivity)
      have h3 : P {ω | ∃ k ≤ 2 ^ j, (4:ℝ) ^ i <
            Real.exp ((2 * c) * S.M (tau u u' j k) ω - (2 * c) ^ 2 / 2 *
              sigSqInt m S (tau u u' j k) ω) /
            Real.exp ((2 * c) * S.M u ω - (2 * c) ^ 2 / 2 * sigSqInt m S u ω)} ≤
          (ENNReal.ofReal (4 ^ i))⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hwt
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow] at h3
      exact (measure_mono hsub).trans h3
  have hGj : ∀ j, ∫⁻ ω, G j ω ∂P ≤ ENNReal.ofReal (Real.exp (c ^ 2 * smax m * L)) * 5 := by
    intro j
    have hfy : ∀ ω, G j ω ≤ ENNReal.ofReal (Real.exp (c ^ 2 * smax m * L)) *
        ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal (y j k ω) := by
      intro ω
      rw [hG, ENNReal.mul_iSup]
      refine iSup_mono fun k => ?_
      rw [hf, hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (pw_bound m hR c ω ?_ ?_)
      · exact (tau_zero u u' j).symm.le.trans (tau_mono u u' j (Nat.zero_le _))
      · exact le_trans (by exact_mod_cast tau_le hu (Nat.lt_succ_iff.1 k.2)) hu1
    calc ∫⁻ ω, G j ω ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c ^ 2 * smax m * L)) *
          ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal (y j k ω) ∂P := lintegral_mono hfy
      _ = ENNReal.ofReal (Real.exp (c ^ 2 * smax m * L)) *
          ∫⁻ ω, ⨆ k : Fin (2 ^ j + 1), ENNReal.ofReal (y j k ω) ∂P :=
          lintegral_const_mul _ (Measurable.iSup fun k => (hym j k).ennreal_ofReal)
      _ ≤ _ := by gcongr; exact hY j
  calc ∫⁻ ω, ⨆ s : Icc u u', f s ω ∂P ≤ ∫⁻ ω, ⨆ j, G j ω ∂P := lintegral_mono hpt
    _ = ⨆ j, ∫⁻ ω, G j ω ∂P := lintegral_iSup hGm hGmono
    _ ≤ ENNReal.ofReal (Real.exp (c ^ 2 * smax m * L)) * 5 := iSup_le hGj
    _ = ENNReal.ofReal (5 * Real.exp (c ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * L)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm]; rfl

end WIN
end MFIrrevWIN

open MFIrrev.Equilibrium in
theorem solution (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (c : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω)) ∂P ≤
      ENNReal.ofReal (5 * Real.exp (c ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * T)) := by
  have h := MFIrrevWIN.win_main m P S hS c (zero_le (a := T)) (L := T) (by simp)
  have hz : ∀ s ω, S.M s ω - S.M 0 ω = S.M s ω := fun s ω => by
    rw [hS.2.2.2.2.2.2.2.2.2 ω, sub_zero]
  simp only [hz] at h
  exact h
