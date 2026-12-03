-- Prove2me | solution 1 for CosDensity.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:27:59.426153+00:00
-- url     : https://prove2.me/submissions/17bae862-17f6-4310-b496-a222a0c3309f

import Mathlib.MeasureTheory.Measure.DiracProba
import Definitions.hex_28.hex_dd.Def_CosDensity_Stream
import Definitions.hex_d3.hex_35.Def_CosDensity_Supplement_WordStreamAlg

open scoped BigOperators RealInnerProductSpace
open CosDensity CosDensity.Supplement

noncomputable section

private theorem moment_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : List E) :
    CosDensity.moment 1 P = ‖∑ i : Fin P.length, CosDensity.unitize (P.get i)‖ ^ 2 := by
  simp only [CosDensity.moment, CosDensity.density, CosDensity.densityF, pow_one]
  simp_rw [← inner_sum]
  rw [← sum_inner, real_inner_self_eq_norm_sq]

private abbrev exactFirstMoment (d : ℕ) : WordStreamAlg (EuclideanSpace ℝ (Fin d)) where
  Seed := Unit
  seedMeasurable := inferInstance
  measure := MeasureTheory.Measure.dirac ()
  isProbability := inferInstance
  State := EuclideanSpace ℝ (Fin d)
  words := d
  encode := fun s i => s i
  encode_injective := by
    intro s t h
    ext i
    exact congrFun h i
  init := fun _ _ => 0
  step := fun _ _ _ x s => s + CosDensity.unitize x
  out := fun _ _ s => some (‖s‖ ^ 2)

private theorem exactFirstMoment_runFrom (d : ℕ) (omega : (exactFirstMoment d).Seed)
    (n t : ℕ) (P : List (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) :
    (exactFirstMoment d).runFrom omega n t P s =
      s + (P.map CosDensity.unitize).sum := by
  induction P generalizing t s with
  | nil =>
      simp [WordStreamAlg.runFrom]
  | cons x xs ih =>
      change (exactFirstMoment d).runFrom omega n (t + 1) xs
        (s + CosDensity.unitize x) = s + ((x :: xs).map CosDensity.unitize).sum
      rw [ih]
      simp [add_assoc]

theorem solution :
    (∀ (d : ℕ) (P : List (EuclideanSpace ℝ (Fin d))),
      CosDensity.moment 1 P =
        ‖∑ i : Fin P.length, CosDensity.unitize (P.get i)‖ ^ 2) ∧
    (∀ d : ℕ, ∃ A : WordStreamAlg (EuclideanSpace ℝ (Fin d)),
      A.words ≤ d ∧ ∀ (P : List (EuclideanSpace ℝ (Fin d))) (omega : A.Seed),
        A.estimate omega P = some (CosDensity.moment 1 P)) := by
  constructor
  · intro d P
    exact moment_one P
  · intro d
    refine ⟨exactFirstMoment d, le_rfl, ?_⟩
    intro P omega
    change some (‖((exactFirstMoment d).runFrom omega P.length 0 P
      (0 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      some (CosDensity.moment 1 P)
    rw [exactFirstMoment_runFrom]
    simp only [zero_add]
    congr 1
    rw [moment_one]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ 2)
      (Fin.sum_univ_fun_getElem P CosDensity.unitize).symm
