-- Prove2me | solution 1 for Kyprianou.Ch06.weightedCountableSelectorIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:56:04.66613+00:00
-- url     : https://prove2.me/submissions/ccec9e65-7247-4b95-944f-8ba5635deb73

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

/-- Integrate a bounded test of a countable selector by its weighted
conditional laws. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (Y : Omega → E) (hY : Measurable Y)
    (X : Nat → Omega → E) (hX : ∀ n, Measurable (X n))
    (R : Nat → Set Omega) (hR : ∀ n, MeasurableSet (R n))
    (c : Nat → ENNReal)
    (h : ∀ n A, MeasurableSet A →
      P {w | K w=n ∧ Y w∈A} = c n * P {w | X n w∈A ∧ w∈R n})
    (f : E → Complex) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ w, f (Y w) ∂P) =
      ∑' n, (↑(c n).toReal : Complex) * (∫ w in R n, f (X n w) ∂P) := by
  let A (n : Nat) : Set Omega := {w | K w=n}
  have hA (n : Nat) : MeasurableSet (A n) := hK (measurableSet_singleton n)
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj => hij ((show K w=i from hi).symm.trans (show K w=j from hj))
  have hu : (⋃ n, A n) = univ := by
    ext w
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨K w,rfl⟩
  have hi : Integrable (fun w => f (Y w)) P := (integrable_const (1:Real)).mono'
    (hf.comp hY).aestronglyMeasurable (Eventually.of_forall fun w => hb _)
  have he := integral_iUnion hA hd (hi.integrableOn (s := ⋃ n, A n))
  rw [hu,Measure.restrict_univ] at he
  rw [he]
  apply tsum_congr
  intro n
  have hmap : (P.restrict (A n)).map Y = c n • (P.restrict (R n)).map (X n) := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hY hB,Measure.restrict_apply (hY hB),Measure.smul_apply,
      Measure.map_apply (hX n) hB,Measure.restrict_apply (hX n hB),smul_eq_mul]
    rw [Set.inter_comm (Y ⁻¹' B) (A n)]
    exact h n B hB
  rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable,hmap,integral_smul_measure,
    integral_map (hX n).aemeasurable hf.aestronglyMeasurable,Complex.real_smul]
