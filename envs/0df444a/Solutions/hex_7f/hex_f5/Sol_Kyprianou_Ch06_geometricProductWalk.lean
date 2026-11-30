-- Prove2me | solution 1 for Kyprianou.Ch06.geometricProductWalk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:33:12.334097+00:00
-- url     : https://prove2.me/submissions/9f041b1c-6a24-4785-8a83-cf794f12cfe4

import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Adjoin a fresh independent geometric clock without changing the walk law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (p : Real) (hp : 0<p ∧ p<1) :
    let Q := P.prod (geometricMeasure (⟨p,hp.1.le,hp.2.le⟩ : unitInterval))
    IsProbabilityMeasure Q ∧
      Q.map Prod.fst=P ∧
      (∀ n : Nat, Measurable (fun z : Omega × Nat => S n z.1)) ∧
      (∀ᵐ z ∂Q, S 0 z.1=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1 ∈ A i} =
          ∏ i : Fin k, Q {z | S 1 z.1 ∈ A i}) ∧
      (∀ n : Nat, Q {z | z.2=n}=ENNReal.ofReal (p*(1-p)^n)) ∧
      (∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | z.2=n ∧ ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} =
          Q {z | z.2=n} * Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i}) := by
  let u : unitInterval := ⟨p,hp.1.le,hp.2.le⟩
  have hu : u≠0 := fun h => (ne_of_gt hp.1) (congrArg Subtype.val h)
  let g := geometricMeasure u
  let Q := P.prod g
  have hmap : Q.map Prod.fst=P := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply measurable_fst hA]
    have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Nat) := by ext z; simp
    rw [he,Measure.prod_prod,measure_univ,mul_one]
  have hl (A : Set Omega) (hA : MeasurableSet A) :
      Q (Prod.fst ⁻¹' A)=P A := by rw [← Measure.map_apply measurable_fst hA,hmap]
  refine ⟨inferInstance,hmap,fun n => (hS n).comp measurable_fst,?_,?_,?_,?_⟩
  · exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hS 0) measurable_const)).mp (by rwa [hmap])
  · intro k A hA
    let C : Set Omega := {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i}
    have hC : MeasurableSet C := by
      rw [show C=⋂ i : Fin k, (fun w => S (i.val+1) w-S i.val w) ⁻¹' A i by ext w; simp [C]]
      exact MeasurableSet.iInter fun i => ((hS _).sub (hS _)) (hA i)
    change Q (Prod.fst ⁻¹' C)=_
    rw [hl C hC]
    rw [show P C=∏ i : Fin k, P {w | S 1 w∈A i} from hRect k A hA]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hl _ (hS 1 (hA i))).symm
  · intro n
    rw [show {z : Omega × Nat | z.2=n} = univ ×ˢ {n} by ext z; simp,
      Measure.prod_prod,measure_univ,one_mul,geometricMeasure_singleton hu]
    congr 1
    exact mul_comm _ _
  · intro n k A hA
    let C : Set Omega := {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i}
    have hC : MeasurableSet C := by
      rw [show C=⋂ i : Fin k, (fun w => S (i.val+1) w-S i.val w) ⁻¹' A i by ext w; simp [C]]
      exact MeasurableSet.iInter fun i => ((hS _).sub (hS _)) (hA i)
    rw [show {z : Omega × Nat | z.2=n ∧ ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} = C ×ˢ {n} by ext z; simp [C,and_comm],
      show {z : Omega × Nat | z.2=n} = univ ×ˢ {n} by ext z; simp,
      show {z : Omega × Nat | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} = C ×ˢ univ by ext z; simp [C],
      Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,one_mul,mul_one,mul_comm]
