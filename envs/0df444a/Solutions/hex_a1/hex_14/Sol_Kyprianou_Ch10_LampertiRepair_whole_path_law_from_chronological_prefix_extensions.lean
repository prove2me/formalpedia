-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.whole_path_law_from_chronological_prefix_extensions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:49:44.344232+00:00
-- url     : https://prove2.me/submissions/21043852-0512-4eb1-aa71-504ad68d7b97

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max

open MeasureTheory ProbabilityTheory Set Function
set_option autoImplicit false

theorem solution {Ω ξ I E : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [LinearOrder I] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : I → Ω → E) (Z : I → ξ → E)
    (hYm : ∀ t, Measurable (Y t)) (hZm : ∀ t, Measurable (Z t))
    (hOne : ∀ a : I, P.map (Y a) = Q.map (Z a))
    (hStep : ∀ (a : I) (S : Finset I), S.Nonempty → (∀ b ∈ S, b < a) →
      P.map (fun w (i : S) => Y i.1 w) = Q.map (fun w (i : S) => Z i.1 w) →
      P.map (fun w => ((fun i : S => Y i.1 w),Y a w)) =
        Q.map (fun w => ((fun i : S => Z i.1 w),Z a w))) :
    P.map (fun w t => Y t w) = Q.map (fun w t => Z t w) := by
  classical
  have hY : Measurable (fun (w : Ω) (t : I) => Y t w) :=
    measurable_pi_lambda _ hYm
  have hZ : Measurable (fun (w : ξ) (t : I) => Z t w) :=
    measurable_pi_lambda _ hZm
  let fY (S : Finset I) (w : Ω) (a : S) := Y a.1 w
  let fZ (S : Finset I) (w : ξ) (a : S) := Z a.1 w
  have hfY (S : Finset I) : Measurable (fY S) :=
    measurable_pi_lambda _ (fun a => hYm a.1)
  have hfZ (S : Finset I) : Measurable (fZ S) :=
    measurable_pi_lambda _ (fun a => hZm a.1)
  have hFin (S : Finset I) : P.map (fY S) = Q.map (fZ S) := by
    refine Finset.induction_on_max S ?_ ?_
    · apply Measure.ext
      intro A hA
      rw [Measure.map_apply (hfY _) hA, Measure.map_apply (hfZ _) hA]
      let p : (∅ : Finset I) → E := fun a => False.elim (Finset.notMem_empty a.1 a.2)
      have ey (w : Ω) : fY ∅ w = p := by
        funext a
        exact False.elim (Finset.notMem_empty a.1 a.2)
      have ez (w : ξ) : fZ ∅ w = p := by
        funext a
        exact False.elim (Finset.notMem_empty a.1 a.2)
      change P {w | fY ∅ w ∈ A} = Q {w | fZ ∅ w ∈ A}
      simp only [ey,ez]
      by_cases hp : p ∈ A <;> simp [hp]
    · intro a S htop hrec
      have haS : a ∉ S := fun ha => (lt_irrefl a) (htop a ha)
      by_cases hne : S.Nonempty
      · have hPair : P.map (fun w => (fY S w,Y a w)) =
            Q.map (fun w => (fZ S w,Z a w)) := hStep a S hne htop hrec
        let put (q : (S → E) × E) (i : (insert a S : Finset I)) : E :=
          if hi : i.1 ∈ S then q.1 ⟨i.1,hi⟩ else q.2
        have hput : Measurable put := by
          apply measurable_pi_lambda
          intro i
          by_cases hi : i.1 ∈ S
          · simp only [put,dif_pos hi]
            exact (measurable_pi_apply _).comp measurable_fst
          · simp only [put,dif_neg hi]
            exact measurable_snd
        have py : put ∘ (fun w => (fY S w,Y a w)) = fY (insert a S) := by
          funext w i
          by_cases hi : i.1 ∈ S
          · simp [put,hi,fY]
          · have ei : i.1 = a := (Finset.mem_insert.1 i.2).resolve_right hi
            simp [put,hi,fY,ei]
        have pz : put ∘ (fun w => (fZ S w,Z a w)) = fZ (insert a S) := by
          funext w i
          by_cases hi : i.1 ∈ S
          · simp [put,hi,fZ]
          · have ei : i.1 = a := (Finset.mem_insert.1 i.2).resolve_right hi
            simp [put,hi,fZ,ei]
        rw [← py,← pz,← Measure.map_map hput ((hfY S).prodMk (hYm a)),
          ← Measure.map_map hput ((hfZ S).prodMk (hZm a)), hPair]
      · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst S
        let put (z : E) (_ : (insert a ∅ : Finset I)) := z
        have hput : Measurable put := measurable_pi_lambda _ (fun _ => measurable_id)
        have py : put ∘ Y a = fY (insert a ∅) := by
          funext w i
          have ei : i.1 = a := by simpa using i.2
          simp [put,fY,ei]
        have pz : put ∘ Z a = fZ (insert a ∅) := by
          funext w i
          have ei : i.1 = a := by simpa using i.2
          simp [put,fZ,ei]
        have hSingle := hOne a
        rw [← py,← pz,← Measure.map_map hput (hYm a),
          ← Measure.map_map hput (hZm a), hSingle]
  have L := ProbabilityTheory.isProjectiveLimit_map (X := Y) (P := P) hY.aemeasurable
  have M := ProbabilityTheory.isProjectiveLimit_map (X := Z) (P := Q) hZ.aemeasurable
  change @MeasureTheory.IsProjectiveLimit I (fun _ => E) _ _ (fun S => P.map (fY S)) at L
  change @MeasureTheory.IsProjectiveLimit I (fun _ => E) _ _ (fun S => Q.map (fZ S)) at M
  simp_rw [hFin] at L
  letI (S : Finset I) : IsProbabilityMeasure (Q.map (fZ S)) :=
    Measure.isProbabilityMeasure_map (hfZ S).aemeasurable
  exact L.unique M
