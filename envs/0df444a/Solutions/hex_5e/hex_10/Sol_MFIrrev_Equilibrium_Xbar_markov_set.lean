-- Prove2me | solution 1 for MFIrrev.Equilibrium.Xbar_markov_set
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:16:07.156476+00:00
-- url     : https://prove2.me/submissions/aa9ab1dc-50e0-4dd4-a679-0a45be33489b

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
import Theorems.hex_2d.hex_40.Thm_MFIrrev_Equilibrium_Xbar_markov

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MFIrrevMSET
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

end Growth

section MSet
variable (m : Params) {P : Measure Ω} {S : Setting Ω}

lemma Xbar_scale' (y : ℝ) (t : ℝ≥0) (ω : Ω) : Xbar m S y t ω = y * Xbar m S 1 t ω := by
  simp [Xbar]

/-- Markov property at a dyadic time, restricted to an `𝓕_s`-event, `ℝ≥0∞`-valued. -/
lemma markov_set_lin (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A)
    (Ψ : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΨ : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => Ψ q.1 q.2) :
    ∫⁻ ω in A, Ψ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫⁻ ω', Ψ (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by
  classical
  set s : ℝ≥0 := (a : ℝ≥0) / 2 ^ p with hs
  have hAm : MeasurableSet A := S.ℱ.le s A hA
  set Z : Ω → Bool := fun ω => decide (ω ∈ A) with hZ
  have hZm : Measurable[S.ℱ s] Z := by
    refine @measurable_to_countable' _ _ _ _ (S.ℱ s) _ fun b => ?_
    cases b
    · have : Z ⁻¹' {false} = Aᶜ := by ext ω; simp [hZ]
      rw [this]; exact hA.compl
    · have : Z ⁻¹' {true} = A := by ext ω; simp [hZ]
      rw [this]; exact hA
  set Φ' : Bool → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞ :=
    fun b w e => if b then Ψ w e else 0 with hΦ'
  have hΦ'm : Measurable fun q : Bool × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ' q.1 q.2.1 q.2.2 := by
    refine Measurable.ite ?_ (hΨ.comp measurable_snd) measurable_const
    exact measurable_fst (measurableSet_singleton true)
  have hmk := Xbar_markov m P S hS a p x Z hZm Φ' hΦ'm
  have hL : ∫⁻ ω, Φ' (Z ω) (fun r => Xbar m S x (s + r) ω) (fun r => S.ε (s + r) ω) ∂P =
      ∫⁻ ω in A, Ψ (fun r => Xbar m S x (s + r) ω) (fun r => S.ε (s + r) ω) ∂P := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]; simp [hΦ', hZ, h]
    · rw [indicator_of_notMem h]; simp [hΦ', hZ, h]
  refine hL.symm.trans (hmk.trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Measure.restrict_restrict hAm, ← lintegral_indicator hAm]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h]; simp [hΦ', hZ, h]; rfl
  · rw [indicator_of_notMem h]; simp [hΦ', hZ, h]

/-- Markov property at a dyadic time, restricted to an `𝓕_s`-event, real-valued. -/
theorem markov_set_main (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A)
    (Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ)
    (hΦ : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => Φ q.1 q.2)
    (hint : Integrable (fun ω => Φ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω)) (P.restrict A)) :
    (∀ j : Fin 2, Integrable (fun ω => ∫ ω', Φ (fun r => Xbar m S
        (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω') (fun r => S.ε r ω') ∂(Pcond P S j))
        (P.restrict (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}))) ∧
    ∫ ω in A, Φ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫ ω in A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫ ω', Φ (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by
  haveI := hS.1
  have hR := reg_of m P S hS
  set s : ℝ≥0 := (a : ℝ≥0) / 2 ^ p with hs
  have hAm : MeasurableSet A := S.ℱ.le s A hA
  have hEm : ∀ j : Fin 2, MeasurableSet (S.ε s ⁻¹' {j}) := fun j =>
    S.ℱ.le s _ (hR.adapt s (measurableSet_singleton j))
  have hXs : Measurable fun ω => Xbar m S x s ω :=
    (Xbar_meas m hR x).comp (measurable_const.prodMk measurable_id)
  set G : ℝ → Ω → ℝ := fun y ω' => Φ (fun r => Xbar m S y r ω') (fun r => S.ε r ω') with hG
  have hGm : Measurable (Function.uncurry G) := by
    refine hΦ.comp (Measurable.prodMk ?_ ?_)
    · refine measurable_pi_lambda _ fun r => ?_
      show Measurable fun q : ℝ × Ω => Xbar m S q.1 r q.2
      unfold Xbar
      exact measurable_fst.mul (Real.measurable_exp.comp ((measurable_const.add
        (((sigSqInt_meas m hR r).comp measurable_snd).div_const 2)).add
        ((hR.Mmeas r).comp measurable_snd)))
    · exact measurable_pi_lambda _ fun r =>
        ((hR.adapt r).mono (S.ℱ.le r) le_rfl).comp measurable_snd
  -- the three lintegral identities
  have hΨm : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => f (Φ q.1 q.2) := fun f hf => hf.comp hΦ
  have hP := markov_set_lin m hS a p x A hA (fun w e => ENNReal.ofReal (Φ w e))
    (hΨm _ ENNReal.measurable_ofReal)
  have hN := markov_set_lin m hS a p x A hA (fun w e => ENNReal.ofReal (-Φ w e))
    (hΨm _ (ENNReal.measurable_ofReal.comp measurable_neg))
  have hA' := markov_set_lin m hS a p x A hA (fun w e => ENNReal.ofReal ‖Φ w e‖)
    (hΨm _ (ENNReal.measurable_ofReal.comp measurable_norm))
  set Ip : Fin 2 → ℝ → ℝ≥0∞ := fun j y => ∫⁻ ω', ENNReal.ofReal (G y ω') ∂(Pcond P S j) with hIp
  set In : Fin 2 → ℝ → ℝ≥0∞ := fun j y => ∫⁻ ω', ENNReal.ofReal (-G y ω') ∂(Pcond P S j) with hIn
  set Ia : Fin 2 → ℝ → ℝ≥0∞ := fun j y => ∫⁻ ω', ENNReal.ofReal ‖G y ω'‖ ∂(Pcond P S j) with hIa
  have hIpm : ∀ j, Measurable (Ip j) := fun j => by
    haveI := pcond_prob m hS j
    exact (ENNReal.measurable_ofReal.comp hGm).lintegral_prod_right'
  have hInm : ∀ j, Measurable (In j) := fun j => by
    haveI := pcond_prob m hS j
    exact (ENNReal.measurable_ofReal.comp (measurable_neg.comp hGm)).lintegral_prod_right'
  have hIam : ∀ j, Measurable (Ia j) := fun j => by
    haveI := pcond_prob m hS j
    exact (ENNReal.measurable_ofReal.comp (measurable_norm.comp hGm)).lintegral_prod_right'
  -- finiteness
  have hfinA : ∫⁻ ω in A, ENNReal.ofReal ‖Φ (fun r => Xbar m S x (s + r) ω)
      (fun r => S.ε (s + r) ω)‖ ∂P < ∞ := (hasFiniteIntegral_iff_norm _).1 hint.2
  have hfinP := hint.lintegral_lt_top
  have hfinN := hint.neg.lintegral_lt_top
  have hj : ∀ (I : Fin 2 → ℝ → ℝ≥0∞) (j : Fin 2) (T : ℝ≥0∞), T < ∞ →
      T = ∑ k : Fin 2, ∫⁻ ω in A ∩ S.ε s ⁻¹' {k}, I k (Xbar m S x s ω) ∂P →
      ∫⁻ ω in A ∩ S.ε s ⁻¹' {j}, I j (Xbar m S x s ω) ∂P < ∞ := by
    intro I j T hT hTe
    rw [hTe] at hT
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun k => ∫⁻ ω in A ∩ S.ε s ⁻¹' {k},
      I k (Xbar m S x s ω) ∂P) (fun _ _ => bot_le) (Finset.mem_univ j)) hT
  have hfa : ∀ j, ∫⁻ ω in A ∩ S.ε s ⁻¹' {j}, Ia j (Xbar m S x s ω) ∂P < ∞ :=
    fun j => hj Ia j _ hfinA hA'
  have hfp : ∀ j, ∫⁻ ω in A ∩ S.ε s ⁻¹' {j}, Ip j (Xbar m S x s ω) ∂P < ∞ :=
    fun j => hj Ip j _ hfinP hP
  have hfn : ∀ j, ∫⁻ ω in A ∩ S.ε s ⁻¹' {j}, In j (Xbar m S x s ω) ∂P < ∞ :=
    fun j => hj In j _ hfinN hN
  -- a.e. inner integrability and the inner splitting
  have hinner : ∀ j, ∀ᵐ ω ∂(P.restrict (A ∩ S.ε s ⁻¹' {j})),
      Ia j (Xbar m S x s ω) < ∞ ∧ Ip j (Xbar m S x s ω) < ∞ ∧ In j (Xbar m S x s ω) < ∞ := by
    intro j
    filter_upwards [ae_lt_top ((hIam j).comp hXs) (hfa j).ne,
      ae_lt_top ((hIpm j).comp hXs) (hfp j).ne, ae_lt_top ((hInm j).comp hXs) (hfn j).ne]
      with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hsplit : ∀ j, ∀ᵐ ω ∂(P.restrict (A ∩ S.ε s ⁻¹' {j})),
      ∫ ω', G (Xbar m S x s ω) ω' ∂(Pcond P S j) =
        (Ip j (Xbar m S x s ω)).toReal - (In j (Xbar m S x s ω)).toReal := by
    intro j
    haveI := pcond_prob m hS j
    filter_upwards [hinner j] with ω hω
    have hGi : Integrable (G (Xbar m S x s ω)) (Pcond P S j) := by
      refine ⟨(hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_norm _).2 hω.1
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGi
  have hJm : ∀ j, StronglyMeasurable fun y => ∫ ω', G y ω' ∂(Pcond P S j) := fun j => by
    haveI := pcond_prob m hS j
    exact hGm.stronglyMeasurable.integral_prod_right
  refine ⟨fun j => ?_, ?_⟩
  · -- integrability of the outer function
    refine Integrable.mono' (integrable_toReal_of_lintegral_ne_top
      ((hIam j).comp hXs).aemeasurable (hfa j).ne)
      ((hJm j).measurable.comp hXs).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact norm_integral_le_lintegral_norm _
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hP, hN,
      ENNReal.toReal_sum (fun j _ => (hfp j).ne), ENNReal.toReal_sum (fun j _ => (hfn j).ne),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_congr_ae (hsplit j)]
    rw [integral_sub (integrable_toReal_of_lintegral_ne_top (f := fun ω => Ip j (Xbar m S x s ω))
        ((hIpm j).comp hXs).aemeasurable (hfp j).ne)
        (integrable_toReal_of_lintegral_ne_top (f := fun ω => In j (Xbar m S x s ω))
        ((hInm j).comp hXs).aemeasurable (hfn j).ne),
      integral_toReal (f := fun ω => Ip j (Xbar m S x s ω)) ((hIpm j).comp hXs).aemeasurable
        ((hinner j).mono fun ω h => h.2.1),
      integral_toReal (f := fun ω => In j (Xbar m S x s ω)) ((hInm j).comp hXs).aemeasurable
        ((hinner j).mono fun ω h => h.2.2)]

end MSet
end MFIrrevMSET

open MeasureTheory ProbabilityTheory Filter Set MFIrrev.Equilibrium in
theorem solution (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A)
    (Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ)
    (hΦ : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => Φ q.1 q.2)
    (hint : Integrable (fun ω => Φ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω)) (P.restrict A)) :
    (∀ j : Fin 2, Integrable (fun ω => ∫ ω', Φ (fun r => Xbar m S
        (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω') (fun r => S.ε r ω') ∂(Pcond P S j))
        (P.restrict (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}))) ∧
    ∫ ω in A, Φ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫ ω in A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫ ω', Φ (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P :=
  MFIrrevMSET.markov_set_main m hS a p x A hA Φ hΦ hint
