-- Prove2me | solution 1 for Mata2024.Bridges.deterministicShiftWholeLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:33:16.541369+00:00
-- url     : https://prove2.me/submissions/0bce36ba-e1b4-4a4a-9fd2-bde89a13e716

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (s : ℝ≥0) :
    P.map (fun ω u => M.X (s+u) ω-M.X s ω) = P.map (fun ω u => M.X u ω) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ => s
  have hτ : IsStoppingTime F τ := by
    intro t
    by_cases h : s ≤ t
    · have he : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = univ :=
        eq_univ_of_forall (fun _ => WithTop.coe_le_coe.mpr h)
      rw [he]
      exact @MeasurableSet.univ _ (F t)
    · have he : {ω : Ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ hh => h (WithTop.coe_le_coe.mp hh))
      rw [he]
      exact @MeasurableSet.empty _ (F t)
  have H := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ (fun _ => s) (fun _ _ => rfl) ∅ (by
      intro t
      change MeasurableSet[F t] ((∅ : Set Ω) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)})
      rw [empty_inter]
      exact @MeasurableSet.empty _ (F t))
  have he : {ω : Ω | (τ ω != ⊤) = true} = univ :=
    eq_univ_of_forall (fun _ => by exact bne_iff_ne.mpr WithTop.coe_ne_top)
  rw [he,Measure.restrict_univ] at H
  simp only [Set.indicator_empty] at H
  have hm : Measurable (fun ω u => M.X (s+u) ω-M.X s ω) :=
    measurable_pi_lambda _ (fun u => ((M.adapted (s+u)).mono (F.le _) le_rfl).sub
      ((M.adapted s).mono (F.le _) le_rfl))
  letI : IsProbabilityMeasure (P.map (fun _ : Ω => (0 : ℝ))) :=
    Measure.isProbabilityMeasure_map (measurable_const.aemeasurable)
  have H' := congrArg (Measure.map (Prod.snd : ℝ × (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ))) H
  rw [Measure.map_map measurable_snd (measurable_const.prodMk hm),Measure.map_snd_prod] at H'
  rw [measure_univ,one_smul] at H'
  exact H'
