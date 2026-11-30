-- Prove2me | solution 1 for Kyprianou.Ch06.signedLogarithmicCharacterRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:34:49.209713+00:00
-- url     : https://prove2.me/submissions/c6534cbc-a2d3-4c43-b116-2d5e5a0f9d6f

import Theorems.hex_7a.hex_2c.Thm_Kyprianou_Ch06_logarithmicWeightedCharacterRoots
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Signed logarithmic transforms have probability-law convolution roots.
Clipping the excluded jumps to the additive identity gives the desired
restricted integrand while preserving probability mass. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (X : Nat → Omega → E) (hX : ∀ n, Measurable (X n))
    (A : Nat → Set Omega) (hA : ∀ n, MeasurableSet (A n))
    (m : Nat) (hm : 0 < m) :
    ∃ nu : Measure E, IsProbabilityMeasure nu ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂nu)^m = Complex.exp (-(∑' n : Nat,
          ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
            ∫ w, (A n).indicator (fun w => 1-f (X n w)) w ∂P)) := by
  classical
  let Y (n : Nat) : Omega → E := fun w => if w ∈ A n then X n w else 0
  have hY (n : Nat) : Measurable (Y n) :=
    Measurable.ite (hA n) (hX n) measurable_const
  let mu (n : Nat) := P.map (Y n)
  obtain ⟨nu,hnu,hroot⟩ := Kyprianou.Ch06.logarithmicWeightedCharacterRoots q hq hq1 mu
    (fun n => Measure.isProbabilityMeasure_map (hY n).aemeasurable) m hm
  refine ⟨nu,hnu,?_⟩
  intro f hf hb h0 hadd
  rw [hroot f hf hb h0 hadd]
  congr 2
  apply tsum_congr
  intro n
  congr 1
  rw [show (∫ x, f x ∂mu n) = ∫ w, f (Y n w) ∂P from
    integral_map (hY n).aemeasurable hf.aestronglyMeasurable]
  have hi : Integrable (fun w => f (Y n w)) P := (integrable_const (1 : Real)).mono'
    (hf.comp (hY n)).aestronglyMeasurable (Eventually.of_forall fun w => hb _)
  have hOne : (∫ _w : Omega, (1 : Complex) ∂P) = 1 := by simp
  rw [← hOne, ← integral_sub (integrable_const _) hi]
  apply integral_congr_ae
  filter_upwards [] with w
  by_cases hw : w ∈ A n <;> simp [Y,hw,h0]
