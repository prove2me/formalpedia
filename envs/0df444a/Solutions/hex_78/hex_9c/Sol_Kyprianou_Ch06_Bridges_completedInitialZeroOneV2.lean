-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.completedInitialZeroOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:02:44.398193+00:00
-- url     : https://prove2.me/submissions/68d55f1f-e8bf-4884-902e-1090b32ba8f8

import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Mathlib.MeasureTheory.Measure.NullMeasurable
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- All events in the completed initial natural sigma algebra of a process
starting deterministically at zero have probability zero or one. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (Y : NNReal → Omega → Real) (h0 : ∀ w, Y 0 w = 0)
    (F : Filtration NNReal m) (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F)
    (A : Set Omega) (hA : MeasurableSet[F 0] A) :
    P A = 0 ∨ P A = 1 := by
  let N : MeasurableSpace Omega := MeasurableSpace.generateFrom
    {A : Set Omega | ∃ B : Set Omega, MeasurableSet B ∧ P B = 0 ∧ A ⊆ B}
  have hn : PerfCorrMSQ.natFiltr Y 0 = ⊥ := by
    apply le_antisymm _ bot_le
    unfold PerfCorrMSQ.natFiltr
    apply iSup_le
    intro u
    apply iSup_le
    intro hu
    have he : u = 0 := le_antisymm hu zero_le
    subst u
    have hY : Measurable[⊥] (Y 0) := by
      have he : Y 0 = fun _ => (0 : Real) := funext h0
      rw [he]
      exact measurable_const
    exact hY.comap_le
  have hf : F 0 = N := by
    rw [hF 0, hn, bot_sup_eq]
  rw [hf] at hA
  have hzero : P A = 0 ∨ P Aᶜ = 0 := by
    change MeasurableSpace.GenerateMeasurable _ A at hA
    induction hA with
    | basic s hs =>
      obtain ⟨B, _, hB, hsub⟩ := hs
      exact Or.inl (measure_mono_null hsub hB)
    | empty => simp
    | compl s _ ih =>
      rcases ih with hs | hs
      · exact Or.inr (by simpa using hs)
      · exact Or.inl hs
    | iUnion f _ ih =>
      by_cases hz : ∀ n, P (f n) = 0
      · exact Or.inl (measure_iUnion_null hz)
      · push_neg at hz
        obtain ⟨n, hn⟩ := hz
        rcases ih n with hn' | hn'
        · exact False.elim (hn hn')
        · exact Or.inr (measure_mono_null (compl_subset_compl.mpr (subset_iUnion f n)) hn')
  rcases hzero with h | h
  · exact Or.inl h
  · have hm : @MeasurableSet Omega m Aᶜ := Measure.isComplete_iff.mp (inferInstance : P.IsComplete) _ h
    have he := measure_compl (μ := P) hm (measure_ne_top P Aᶜ)
    rw [h, measure_univ, tsub_zero, compl_compl] at he
    exact Or.inr he
