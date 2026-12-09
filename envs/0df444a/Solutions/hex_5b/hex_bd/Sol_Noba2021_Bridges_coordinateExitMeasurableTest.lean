-- Prove2me | solution 1 for Noba2021.Bridges.coordinateExitMeasurableTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:39:55.377284+00:00
-- url     : https://prove2.me/submissions/4c00b693-1a2d-4d16-9c24-d56e0ff85d03

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (q a : ℝ) (hq : 0<q) :
    ∃ U D : (ℝ≥0 → ℝ) → ℝ, Measurable U ∧ Measurable D ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        let u := firstAbove (fun t (_ : Unit) => p t) a ()
        let d := firstBelow (fun t (_ : Unit) => p t) 0 ()
        U p=(if u<d then disc q u else 0) ∧ D p=(if d<u then disc q d else 0) := by
  let G (a : ℝ) (p : ℝ≥0 → ℝ) : ℝ≥0∞ :=
    ⨅ r : ℚ, if 0 < Real.toNNReal (r:ℝ) ∧ a<p (Real.toNNReal (r:ℝ))
      then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤
  have hG (b : ℝ) : Measurable (G b) := Measurable.iInf (fun r => Measurable.ite
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_pi_apply _)))
      measurable_const measurable_const)
  have he (p : ℝ≥0 → ℝ) (b : ℝ) (hP : ∀ t, ContinuousWithinAt p (Ici t) t) :
      G b p=firstAbove (fun t (_ : Unit) => p t) b () := by
    apply eq_of_forall_gt_iff
    intro w
    unfold G
    rw [iInf_lt_iff]
    refine Iff.trans ?_ (Noba2021.Bridges.rationalStrictCrossing p b (w:WithTop ℝ≥0) hP).symm
    constructor
    · rintro ⟨r,hr⟩
      split_ifs at hr with h
      · exact ⟨r,h.1,hr,h.2⟩
      · exact (not_lt_of_ge le_top hr).elim
    · rintro ⟨r,hr,hrw,hb⟩
      exact ⟨r,by rwa [if_pos (show 0<Real.toNNReal (r:ℝ) ∧ b<p (Real.toNNReal (r:ℝ)) from ⟨hr,hb⟩)]⟩
  let u := G a
  let d (p : ℝ≥0 → ℝ) := G 0 (fun t => -p t)
  have hd : Measurable d := (hG 0).comp (measurable_pi_lambda _ (fun t => (measurable_pi_apply t).neg))
  have hdisc : Measurable (disc q) := (Noba2021.Bridges.discountContinuous q hq).measurable
  refine ⟨fun p => if u p<d p then disc q (u p) else 0,fun p => if d p<u p then disc q (d p) else 0,
    Measurable.ite (measurableSet_lt (hG a) hd) (hdisc.comp (hG a)) measurable_const,
    Measurable.ite (measurableSet_lt hd (hG a)) (hdisc.comp hd) measurable_const,?_⟩
  intro p hP
  have hLow : d p=firstBelow (fun t (_ : Unit) => p t) 0 () := by
    unfold d
    rw [he (fun t : ℝ≥0 => -p t) 0 (fun t => (hP t).neg)]
    unfold firstBelow firstAbove
    simp only [neg_pos]
    rfl
  have hu : u p=firstAbove (fun t (_ : Unit) => p t) a () := he p a hP
  dsimp only
  rw [hu,hLow]
  constructor
  · by_cases h : firstAbove (fun t (_ : Unit) => p t) a () < firstBelow (fun t (_ : Unit) => p t) 0 () <;> simp [h] <;> (intro h'; exact False.elim (by contradiction))
  · by_cases h : firstBelow (fun t (_ : Unit) => p t) 0 () < firstAbove (fun t (_ : Unit) => p t) a () <;> simp [h] <;> (intro h'; exact False.elim (by contradiction))
