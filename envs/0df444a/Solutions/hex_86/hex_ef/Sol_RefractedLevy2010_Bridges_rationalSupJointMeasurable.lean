-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rationalSupJointMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:44:36.893892+00:00
-- url     : https://prove2.me/submissions/08e99d43-88bc-4b2a-b4af-93e3b06bc474

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (V : ℚ → Ω → ℝ) (hV : ∀ q, Measurable (V q))
    (F : Ω → ℝ) (hF : Measurable F)
    (c : Ω → ℝ) (hc : Measurable c) (hBounds : ∀ ω q, q + F ω-c ω ≤ V q ω ∧ V q ω ≤ q+F ω) :
    Measurable (fun p : ℝ × Ω => sSup {z : ℝ | ∃ q : ℚ, (q : ℝ) < p.1 ∧ V q p.2 = z}) := by
  classical
  let A (q : ℚ) (p : ℝ × Ω) := if (q : ℝ) < p.1 then V q p.2 else p.1+F p.2-c p.2
  have hAm (q : ℚ) : Measurable (A q) :=
    ((hV q).comp measurable_snd).ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_fst.add (hF.comp measurable_snd)).sub (hc.comp measurable_snd))
  have hEq (p : ℝ × Ω) : (⨆ q, A q p) =
      sSup {z : ℝ | ∃ q : ℚ, (q : ℝ) < p.1 ∧ V q p.2 = z} := by
    let B : Set ℝ := {z : ℝ | ∃ q : ℚ, (q : ℝ) < p.1 ∧ V q p.2 = z}
    obtain ⟨r,_,hr,hrLim⟩ := Real.exists_seq_rat_strictMono_tendsto p.1
    have hB : BddAbove B := by
      refine ⟨p.1+F p.2,?_⟩
      rintro _ ⟨q,hq,rfl⟩
      exact (hBounds p.2 q).2.trans (add_le_add_left hq.le _)
    have hLow : p.1+F p.2-c p.2 ≤ sSup B := by
      refine le_of_tendsto ((hrLim.add_const (F p.2)).sub_const (c p.2)) (Eventually.of_forall fun n => ?_)
      exact (hBounds p.2 (r n)).1.trans (le_csSup hB ⟨r n,hr n,rfl⟩)
    have hUp (q : ℚ) : A q p ≤ sSup B := by
      by_cases hq : (q : ℝ) < p.1
      · simpa only [A,if_pos hq] using le_csSup hB (show V q p.2 ∈ B from ⟨q,hq,rfl⟩)
      · simpa only [A,if_neg hq] using hLow
    have hA : BddAbove (range fun q => A q p) := ⟨sSup B,by rintro _ ⟨q,rfl⟩; exact hUp q⟩
    apply le_antisymm
    · exact ciSup_le hUp
    · have hne : B.Nonempty := ⟨V (r 0) p.2,⟨r 0,hr 0,rfl⟩⟩
      apply csSup_le hne
      rintro _ ⟨q,hq,rfl⟩
      simpa only [A,if_pos hq] using le_ciSup hA q
  rw [← funext hEq]
  exact Measurable.iSup hAm
