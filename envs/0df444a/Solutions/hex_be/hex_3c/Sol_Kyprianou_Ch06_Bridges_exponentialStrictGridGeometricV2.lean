-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialStrictGridGeometricV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:52:40.885307+00:00
-- url     : https://prove2.me/submissions/e0c8ddd7-050f-48de-8529-79f35e38cecf

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The grid immediately preceding an independent exponential time has the
geometric distribution, using right-closed intervals to avoid boundary atoms. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p) (d : NNReal) (hd : 0 < d)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real)))) :
    let G := fun w => Nat.ceil ((e w : Real) / (d : Real)) - 1
    Measurable G ∧ ∀ n : Nat, P {w | G w = n} =
      ENNReal.ofReal ((1 - Real.exp (-p * (d : Real))) *
        (Real.exp (-p * (d : Real))) ^ n) := by
  dsimp only
  let G := fun w => Nat.ceil ((e w : Real) / (d : Real)) - 1
  have hc : Measurable (fun w => Nat.ceil ((e w : Real) / (d : Real))) :=
    Nat.measurable_ceil.comp (he.coe_nnreal_real.div_const (d : Real))
  have hG : Measurable G := (measurable_of_countable (fun n : Nat => n - 1)).comp hc
  refine ⟨hG,?_⟩
  intro n
  have hdR : 0 < (d : Real) := by exact_mod_cast hd
  have hpos : ∀ᵐ w ∂P, 0 < e w := by
    apply ae_iff.mpr
    have h0 := hExp 0
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one] at h0
    have hm : MeasurableSet {w | 0 < e w} :=
      measurableSet_lt (α := NNReal) measurable_const he
    have h := measure_compl hm (measure_ne_top P _)
    rw [h0,measure_univ,tsub_self] at h
    exact h
  let A := {w | (n : NNReal) * d < e w}
  let B := {w | ((n+1 : Nat) : NNReal) * d < e w}
  have hB : MeasurableSet B := measurableSet_lt (α := NNReal) measurable_const he
  have hBA : B ⊆ A := by
    intro w hw
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (show 0 ≤ d from zero_le)) hw
  have hsets : {w | G w = n} =ᵐ[P] A \ B := by
    filter_upwards [hpos] with w hw
    have hdiv : 0 < (e w : Real) / (d : Real) :=
      div_pos (by exact_mod_cast hw) hdR
    have hceil : 0 < Nat.ceil ((e w : Real) / (d : Real)) :=
      Nat.lt_ceil.mpr (by simpa using hdiv)
    have heq : G w = n ↔ Nat.ceil ((e w : Real) / (d : Real)) = n+1 := by
      dsimp [G]
      omega
    have hfloor : Nat.ceil ((e w : Real) / (d : Real)) = n+1 ↔
        (n : Real) < (e w : Real) / (d : Real) ∧
        (e w : Real) / (d : Real) ≤ ((n+1 : Nat) : Real) := by
      constructor
      · intro h
        exact ⟨Nat.lt_ceil.mp (by omega),Nat.ceil_le.mp (by omega)⟩
      · rintro ⟨h1,h2⟩
        have a := Nat.lt_ceil.mpr h1
        have b := Nat.ceil_le.mpr h2
        omega
    change (G w = n) = (w ∈ A \ B)
    apply propext
    rw [heq,hfloor]
    change _ ↔ (n : NNReal)*d < e w ∧ ¬ ((n+1 : Nat) : NNReal)*d < e w
    rw [lt_div_iff₀ hdR,div_le_iff₀ hdR,not_lt]
    norm_cast
  rw [measure_congr hsets]
  calc
    P (A \ B) = P A - P B := measure_sdiff hBA hB.nullMeasurableSet (measure_ne_top P B)
    _ = _ := ?_
  change P {w | (n : NNReal)*d < e w} -
    P {w | ((n+1 : Nat) : NNReal)*d < e w} = _
  rw [hExp,hExp,← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  have hexp (k : Nat) :
      Real.exp (-p * (((k : NNReal)*d : NNReal) : Real)) =
      Real.exp (-p * (d : Real)) ^ k := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [hexp n,hexp (n+1),pow_succ]
  congr 1
  ring
