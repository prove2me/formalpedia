-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_positive_laplace_all_times
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T19:17:23.303693+00:00
-- url     : https://prove2.me/submissions/d653f925-e13e-4e41-8f7b-84ab0bc57ac3

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Theorems.hex_18.hex_bb.Thm_Kyprianou_Ch10_Grey_branching_laplace_multiplicative
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

private theorem laplace_nonzero_iff_finite_population {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Mass) (hZ : Measurable Z) (θ : Time) :
    (0 < ∫⁻ w, expNegMass θ (Z w) ∂P) ↔ 0 < P {w | Z w ≠ ⊤} := by
  have h : Measurable (expNegMass θ) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  change (0 < ∫⁻ w, (expNegMass θ ∘ Z) w ∂P) ↔ _
  rw [lintegral_pos_iff_support (h.comp hZ)]
  have he : Function.support (expNegMass θ ∘ Z) = {w | Z w ≠ ⊤} := by
    ext w
    simp only [Function.mem_support, Set.mem_ofPred_eq, Function.comp_apply]
    by_cases hw : Z w = ⊤
    · simp [expNegMass, hw]
    · simp [expNegMass, hw, Real.exp_pos]
  rw [he]

private theorem finite_population_probability_is_zero_laplace {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (t x : Time) :
    laplace Y x t 0 = Y.law x {w | Y.process t w ≠ ⊤} := by
  unfold laplace
  have hF : (fun w => expNegMass 0 (Y.process t w)) =
      {w | Y.process t w ≠ ⊤}.indicator (1 : Ω → Mass) := by
    funext w
    by_cases hw : Y.process t w = ⊤ <;> simp [expNegMass,hw]
  have hSet : MeasurableSet {w | Y.process t w ≠ ⊤} :=
    (Y.measurable_coordinate t (measurableSet_singleton ⊤)).compl
  rw [hF, lintegral_indicator_one hSet]

private theorem multiplicative_laplace_positive_initial_mass (f : Time → Mass) (hmul : ∀ x y, f (x+y) = f x * f y)
    (h₁ : f 1 ≠ 0) (x : Time) : f x ≠ 0 := by
  have hnz : ∀ n : ℕ, f ((n+1 : ℕ) : Time) ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using h₁
    | succ n ih =>
      rw [Nat.cast_succ, hmul]
      exact mul_ne_zero ih h₁
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hx : x ≤ ((n+1 : ℕ) : Time) :=
    hn.le.trans (by exact_mod_cast Nat.le_succ n)
  intro hz
  apply hnz n
  rw [← add_tsub_cancel_of_le hx, hmul, hz, zero_mul]

private theorem population_laplace_at_zero_time {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x θ : Time) :
    laplace Y x 0 θ = expNegMass θ (x : Mass) := by
  letI := Y.probability x
  have hS : MeasurableSet {w | Y.process 0 w = (x : Mass)} :=
    measurableSet_eq_fun (Y.measurable_coordinate 0) measurable_const
  have hx := (mem_ae_iff_prob_eq_one hS).mpr (Y.starts_at x)
  unfold laplace
  calc
    _ = ∫⁻ _, expNegMass θ (x : Mass) ∂Y.law x := by
      apply lintegral_congr_ae
      filter_upwards [hx] with w hw
      change Y.process 0 w = (x : Mass) at hw
      rw [hw]
    _ = _ := by simp

private theorem population_laplace_right_continuous {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hC : HasCadlagPaths Y) (x t θ : Time) (hθ : 0 < θ) :
    Tendsto (fun s : Time => laplace Y x s θ) (nhdsWithin t (Ici t))
      (nhds (laplace Y x t θ)) := by
  letI := Y.probability x
  have hK := (positive_laplace_kernel_continuous θ hθ).1
  have hb (z : Mass) : expNegMass θ z ≤ 1 := by
    unfold expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
  unfold laplace
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
    (Eventually.of_forall fun s => hK.measurable.comp (Y.measurable_coordinate s))
    (Eventually.of_forall fun s => Eventually.of_forall fun w => hb (Y.process s w))
    (by simp) ?_
  filter_upwards [hC x] with w hw
  exact hK.continuousAt.tendsto.comp (hw.1 t)

private theorem finite_population_survival_composition {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hM : HasPathMarkov Y) (s t x : Time)
    (hker : Measurable (fun y : Time => Y.law y {w | Y.process t w ≠ ⊤}))
    (hs : 0 < Y.law x {w | Y.process s w ≠ ⊤})
    (ht : ∀ y : Time, 0 < Y.law y {w | Y.process t w ≠ ⊤}) :
    0 < Y.law x {w | Y.process (s+t) w ≠ ⊤} := by
  let B : Set Mass := {⊤}ᶜ
  have hB : MeasurableSet B := (measurableSet_singleton ⊤).compl
  have H := hM s t x Set.univ B MeasurableSet.univ hB
  simp only [Set.univ_inter, Measure.restrict_univ] at H
  change 0 < Y.law x {w | Y.process (s+t) w ∈ B}
  rw [H]
  let E : Set Ω := {w | Y.process s w ≠ ⊤}
  have hE : MeasurableSet E := (Y.measurable_coordinate s) hB
  by_contra! hn
  have hzero := le_antisymm hn (bot_le (α := Mass))
  let K (z : Mass) := if z = ⊤ then 0 else Y.law z.toNNReal {w | Y.process t w ≠ ⊤}
  have hK : Measurable K := Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (hker.comp ENNReal.measurable_toNNReal)
  have hEq (z : Mass) : extendedTransition Y t z B = K z := by
    by_cases hz : z = ⊤
    · simp [B, hz, K, extendedTransition, Measure.dirac_apply' _ hB]
    · simp only [extendedTransition, hz, K, if_false, transition,
        Measure.map_apply (Y.measurable_coordinate t) hB]
      rfl
  simp only [hEq] at hzero
  have hz := (lintegral_eq_zero_iff (hK.comp (Y.measurable_coordinate s))).mp hzero
  have hn' : ∀ᵐ w ∂Y.law x, w ∉ E := by
    filter_upwards [hz] with w hw
    intro he
    change Y.process s w ≠ ⊤ at he
    simp [K, he, (ht (Y.process s w).toNNReal).ne'] at hw
  have HZ := (ae_iff (p := fun w => w ∉ E)).mp hn'
  exact hs.ne' (by simpa only [not_not, Set.ofPred_mem_eq, E] using HZ)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hC : HasCadlagPaths Y)
    (t x θ : Time) : 0 < laplace Y x t θ := by
  let F (r y : Time) := Y.law y {w | Y.process r w ≠ ⊤}
  have hF (r : Time) : Antitone (F r) := by
    intro a b hab
    have hmul := branching_laplace_multiplicative Y hB r 0 a (b-a)
    simp only [add_tsub_cancel_of_le hab, finite_population_probability_is_zero_laplace] at hmul
    letI := Y.probability (b-a)
    have hle : F r (b-a) ≤ 1 := prob_le_one
    change F r b ≤ F r a
    change F r b = F r a * F r (b-a) at hmul
    rw [hmul]
    simpa only [mul_one] using mul_le_mul_right hle (F r a)
  have h := population_laplace_right_continuous Y hC 1 0 1 one_pos
  rw [show Ici (0 : Time) = univ by ext; simp, nhdsWithin_univ, population_laplace_at_zero_time] at h
  have h0 : 0 < expNegMass 1 ((1 : Time) : Mass) := by
    simp [expNegMass, Real.exp_pos]
  obtain ⟨δ,hδ,hnear⟩ := NNReal.nhds_zero_basis.mem_iff.mp (h.eventually (Ioi_mem_nhds h0))
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  have hn0 : (n : Time) ≠ 0 := ne_of_gt ((zero_le : (0 : Time) ≤ t/δ).trans_lt hn)
  let d := t / (n : Time)
  have hd : d < δ := by
    refine (div_lt_iff₀ (pos_iff_ne_zero.mpr hn0)).mpr ?_
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn
  have hF_one : 0 < F d 1 :=
    (laplace_nonzero_iff_finite_population _ _ (Y.measurable_coordinate d) 1).mp (hnear hd)
  have hstep (y : Time) : 0 < F d y := by
    have H := multiplicative_laplace_positive_initial_mass (fun y => laplace Y y d 0)
      (branching_laplace_multiplicative Y hB d 0) (by
        rw [finite_population_probability_is_zero_laplace]; exact hF_one.ne') y
    rw [finite_population_probability_is_zero_laplace] at H
    exact pos_iff_ne_zero.mpr H
  have hN (k : ℕ) : 0 < F ((k : Time)*d) x := by
    induction k with
    | zero =>
      have H := (laplace_nonzero_iff_finite_population (Y.law x) _ (Y.measurable_coordinate 0) 1)
      simp only [Nat.cast_zero, zero_mul]
      apply H.mp
      change 0 < laplace Y x 0 1
      rw [population_laplace_at_zero_time]
      simp [expNegMass, Real.exp_pos]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact finite_population_survival_composition Y hM ((k : Time)*d) d x
        (hF d).measurable ih hstep
  have hEq : (n : Time)*d = t := by
    dsimp [d]
    rw [mul_comm, div_mul_cancel₀ _ hn0]
  have ht := hN n
  rw [hEq] at ht
  exact (laplace_nonzero_iff_finite_population _ _ (Y.measurable_coordinate t) θ).mpr ht
