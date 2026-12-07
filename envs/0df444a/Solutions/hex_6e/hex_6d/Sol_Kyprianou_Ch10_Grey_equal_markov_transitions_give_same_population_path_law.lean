-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.equal_markov_transitions_give_same_population_path_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:21:50.249527+00:00
-- url     : https://prove2.me/submissions/c508e8cc-8338-4ad6-8a87-bdf26cedab1f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_76.hex_0c.Thm_Kyprianou_Ch10_Grey_population_markov_extend_observed_prefix
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : CSBPRaw Ω₁) (Z : CSBPRaw Ω₂)
    (hBY : HasBranching Y) (hBZ : HasBranching Z)
    (hMY : HasPathMarkov Y) (hMZ : HasPathMarkov Z)
    (hK : ∀ t : Time, extendedTransition Y t = extendedTransition Z t)
    (x : Time) :
    (Y.law x).map (fun w t => Y.process t w) = (Z.law x).map (fun w t => Z.process t w) := by
  classical
  letI := Y.probability x
  letI := Z.probability x
  have hY : Measurable (fun (w : Ω₁) (t : Time) => Y.process t w) :=
    measurable_pi_lambda _ Y.measurable_coordinate
  have hZ : Measurable (fun (w : Ω₂) (t : Time) => Z.process t w) :=
    measurable_pi_lambda _ Z.measurable_coordinate
  let fY (S : Finset Time) (w : Ω₁) (a : S) := Y.process a.1 w
  let fZ (S : Finset Time) (w : Ω₂) (a : S) := Z.process a.1 w
  have hfY (S : Finset Time) : Measurable (fY S) :=
    measurable_pi_lambda _ (fun a => Y.measurable_coordinate a.1)
  have hfZ (S : Finset Time) : Measurable (fZ S) :=
    measurable_pi_lambda _ (fun a => Z.measurable_coordinate a.1)
  have hFin (S : Finset Time) : (Y.law x).map (fY S) = (Z.law x).map (fZ S) := by
    refine Finset.induction_on_max S ?_ ?_
    · apply Measure.ext
      intro A hA
      rw [Measure.map_apply (hfY _) hA, Measure.map_apply (hfZ _) hA]
      let p : (∅ : Finset Time) → Mass := fun a => False.elim (Finset.notMem_empty a.1 a.2)
      have ey (w : Ω₁) : fY ∅ w = p := by
        funext a
        exact False.elim (Finset.notMem_empty a.1 a.2)
      have ez (w : Ω₂) : fZ ∅ w = p := by
        funext a
        exact False.elim (Finset.notMem_empty a.1 a.2)
      change (Y.law x) {w | fY ∅ w ∈ A} = (Z.law x) {w | fZ ∅ w ∈ A}
      simp only [ey,ez]
      by_cases hp : p ∈ A <;> simp [hp]
    · intro a S htop hrec
      have haS : a ∉ S := fun ha => (lt_irrefl a) (htop a ha)
      by_cases hne : S.Nonempty
      · let s := S.max' hne
        have hs : s ∈ S := Finset.max'_mem S hne
        have hsa : s ≤ a := (htop s hs).le
        let t := a-s
        have hat : s+t = a := by
          dsimp [t]
          exact add_tsub_cancel_of_le hsa
        let get : (S → Mass) → Mass := fun p => p ⟨s,hs⟩
        have hget : Measurable get := measurable_pi_apply _
        have hyPast : @Measurable Ω₁ _ (naturalPast Y s) inferInstance (fY S) := by
          refine @measurable_pi_lambda _ _ (fun _ => Mass) (naturalPast Y s) _ _ ?_
          intro i
          exact (Kyprianou.Ch10.Grey.population_natural_past Y).2.2 i.1 s
            (Finset.le_max' S i.1 i.2)
        have hzPast : @Measurable Ω₂ _ (naturalPast Z s) inferInstance (fZ S) := by
          refine @measurable_pi_lambda _ _ (fun _ => Mass) (naturalPast Z s) _ _ ?_
          intro i
          exact (Kyprianou.Ch10.Grey.population_natural_past Z).2.2 i.1 s
            (Finset.le_max' S i.1 i.2)
        obtain ⟨K₁,hK₁,H₁⟩ := Kyprianou.Ch10.Grey.population_markov_extend_observed_prefix
          Y hBY hMY x s t (fY S) get hyPast hget (fun _ => rfl)
        obtain ⟨K₂,hK₂,H₂⟩ := Kyprianou.Ch10.Grey.population_markov_extend_observed_prefix
          Z hBZ hMZ x s t (fZ S) get hzPast hget (fun _ => rfl)
        have hPair : (Y.law x).map (fun w => (fY S w,Y.process a w)) =
            (Z.law x).map (fun w => (fZ S w,Z.process a w)) := by
          rw [hat] at H₁ H₂
          rw [H₁,H₂,hrec]
          congr 1
          ext b C hC
          rw [hK₁ b,hK₂ b,hK t]
        let put (q : (S → Mass) × Mass) (i : (insert a S : Finset Time)) : Mass :=
          if hi : i.1 ∈ S then q.1 ⟨i.1,hi⟩ else q.2
        have hput : Measurable put := by
          apply measurable_pi_lambda
          intro i
          by_cases hi : i.1 ∈ S
          · simp only [put,dif_pos hi]
            exact (measurable_pi_apply _).comp measurable_fst
          · simp only [put,dif_neg hi]
            exact measurable_snd
        have py : put ∘ (fun w => (fY S w,Y.process a w)) = fY (insert a S) := by
          funext w i
          by_cases hi : i.1 ∈ S
          · simp [put,hi,fY]
          · have ei : i.1 = a := (Finset.mem_insert.1 i.2).resolve_right hi
            simp [put,hi,fY,ei]
        have pz : put ∘ (fun w => (fZ S w,Z.process a w)) = fZ (insert a S) := by
          funext w i
          by_cases hi : i.1 ∈ S
          · simp [put,hi,fZ]
          · have ei : i.1 = a := (Finset.mem_insert.1 i.2).resolve_right hi
            simp [put,hi,fZ,ei]
        rw [← py,← pz,← Measure.map_map hput ((hfY S).prodMk (Y.measurable_coordinate a)),
          ← Measure.map_map hput ((hfZ S).prodMk (Z.measurable_coordinate a)), hPair]
      · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst S
        let put (z : Mass) (_ : (insert a ∅ : Finset Time)) := z
        have hput : Measurable put := measurable_pi_lambda _ (fun _ => measurable_id)
        have py : put ∘ Y.process a = fY (insert a ∅) := by
          funext w i
          have ei : i.1 = a := by simpa using i.2
          simp [put,fY,ei]
        have pz : put ∘ Z.process a = fZ (insert a ∅) := by
          funext w i
          have ei : i.1 = a := by simpa using i.2
          simp [put,fZ,ei]
        have hSingle : (Y.law x).map (Y.process a) = (Z.law x).map (Z.process a) := by
          change transition Y a x = transition Z a x
          rw [← show extendedTransition Y a (x : Mass) = _ from extendedTransition_finite Y a x,
              ← show extendedTransition Z a (x : Mass) = _ from extendedTransition_finite Z a x, hK a]
        rw [← py,← pz,← Measure.map_map hput (Y.measurable_coordinate a),
          ← Measure.map_map hput (Z.measurable_coordinate a), hSingle]
  have L := ProbabilityTheory.isProjectiveLimit_map (X := Y.process) (P := Y.law x) hY.aemeasurable
  have M := ProbabilityTheory.isProjectiveLimit_map (X := Z.process) (P := Z.law x) hZ.aemeasurable
  change @MeasureTheory.IsProjectiveLimit Time (fun _ => Mass) _ _ (fun S => (Y.law x).map (fY S)) at L
  change @MeasureTheory.IsProjectiveLimit Time (fun _ => Mass) _ _ (fun S => (Z.law x).map (fZ S)) at M
  simp_rw [hFin] at L
  letI (S : Finset Time) : IsProbabilityMeasure ((Z.law x).map (fZ S)) :=
    Measure.isProbabilityMeasure_map (hfZ S).aemeasurable
  exact L.unique M
