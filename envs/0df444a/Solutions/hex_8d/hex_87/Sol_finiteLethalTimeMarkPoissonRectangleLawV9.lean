-- Prove2me | solution 1 for finiteLethalTimeMarkPoissonRectangleLawV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:41.9261+00:00
-- url     : https://prove2.me/submissions/57469b5d-f0ec-409f-8270-89d667225d48

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem abstractPoissonFiniteDisjointCountsV9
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


theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (T : Measure NNReal) [SFinite T] (hT : ∀ s t : NNReal, s ≤ t → T (Ioc s t) = (↑(t-s) : ENNReal))
    (N : Ω → Measure (NNReal × E))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P (T.prod ν) N)
    (k : Nat) (a b : Fin k → NNReal) (B : Fin k → Set E) (c : Fin k → Nat)
    (hB : ∀ i, a i ≤ b i ∧ MeasurableSet (B i))
    (hd : ∀ i j : Fin k, i ≠ j → b i ≤ a j ∨ b j ≤ a i ∨ Disjoint (B i) (B j)) :
    P {w | ∀ i, N w (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)} =
      ∏ i, poissonMeasure ((b i - a i) * (ν (B i)).toNNReal) {c i} := by
  let R (i : Fin k) := Ioc (a i) (b i) ×ˢ B i
  have hR (i : Fin k) : MeasurableSet (R i) := measurableSet_Ioc.prod (hB i).2
  have hm (i : Fin k) : T.prod ν (R i) = ((b i - a i : NNReal): ENNReal) * ν (B i) := by
    rw [show R i = _ from rfl, Measure.prod_prod,hT _ _ (hB i).1]
  have hF (i : Fin k) : T.prod ν (R i) < ⊤ := by
    rw [hm]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hd' : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro ⟨t,z⟩ hi hj
    rcases hd i j hij with h|h|h
    · exact (not_lt_of_ge (hi.1.2.trans h)) hj.1.1
    · exact (not_lt_of_ge (hj.1.2.trans h)) hi.1.1
    · exact disjoint_left.mp h hi.2 hj.2
  have h := abstractPoissonFiniteDisjointCountsV9 P (T.prod ν) N hN k R c hR hF hd'
  apply h.trans
  apply Finset.prod_congr rfl
  intro i _
  rw [hm,ENNReal.toNNReal_mul,ENNReal.toNNReal_coe]
