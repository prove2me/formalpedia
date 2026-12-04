-- Prove2me | solution 1 for abstractPoissonFiniteDisjointCountsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:15.265332+00:00
-- url     : https://prove2.me/submissions/de160fd8-e827-4c74-bc89-93b98ad507cf

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E) (N : Ω → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (k : Nat) (A : Fin k → Set E) (c : Fin k → Nat)
    (hA : ∀ i, MeasurableSet (A i)) (hF : ∀ i, m (A i) < ⊤)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    P {w | ∀ i, N w (A i) = (c i : ENNReal)} =
      ∏ i, poissonMeasure (m (A i)).toNNReal {c i} := by
  classical
  rcases hN with ⟨⟨hm,_,hlaw,_,hind⟩,_⟩
  have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hind A hA hd)
  let C (i : Fin k) : Set ENNReal := {(c i : ENNReal)}
  have hC (i : Fin k) : MeasurableSet (C i) := measurableSet_singleton _
  have he := hi Finset.univ (sets := C) (fun i _ => hC i)
  have hset : (⋂ i ∈ (Finset.univ : Finset (Fin k)), (fun w => N w (A i)) ⁻¹' C i) =
      {w | ∀ i, N w (A i) = (c i : ENNReal)} := by ext w; simp [C]
  rw [hset] at he
  rw [he]
  apply Finset.prod_congr rfl
  intro i _
  have H := congrArg (fun L : Measure ENNReal => L (C i)) (hlaw (A i) (hA i) (hF i))
  change (Measure.map (fun w => N w (A i)) P) (C i) =
    (Measure.map (Nat.cast : Nat → ENNReal) (poissonMeasure (m (A i)).toNNReal)) (C i) at H
  rw [Measure.map_apply (hm _ (hA i)) (hC i),
    Measure.map_apply (measurable_of_countable _) (hC i)] at H
  have hc : (Nat.cast : Nat → ENNReal) ⁻¹' C i = {c i} := by
    ext n
    simp [C]
  rwa [hc] at H
