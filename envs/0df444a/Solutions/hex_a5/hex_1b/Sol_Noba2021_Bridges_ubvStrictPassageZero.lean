-- Prove2me | solution 1 for Noba2021.Bridges.ubvStrictPassageZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:15:31.752208+00:00
-- url     : https://prove2.me/submissions/fd77beea-4454-4a7d-a4b8-745b4b978151

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_c7.hex_58.Thm_Noba2021_Bridges_ubvRegularAtBothSides
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) : ∀ᵐ ω ∂P, firstAbove M.X 0 ω = 0 ∧ firstBelow M.X 0 ω = 0 := by
  obtain ⟨Z,hZa,_,hZc,hZX⟩ := Noba2021.Bridges.adaptedCadlagModification M
  obtain ⟨hpos,hneg⟩ := Noba2021.Bridges.ubvRegularAtBothSides M hB
  have H (X₁ X₂ : ℝ≥0 → Ω → ℝ)
      (hm : ∀ t, Measurable (X₂ t))
      (hc : ∀ ω t, ContinuousWithinAt (fun s => X₂ s ω) (Ici t) t)
      (he : ∀ᵐ ω ∂P, ∀ t, X₂ t ω = X₁ t ω)
      (hR : IsRegularFor P X₁ 0 (Ioi 0)) : ∀ᵐ ω ∂P, firstAbove X₁ 0 ω = 0 := by
    have hfirst (ω : Ω) : firstEntranceTime X₁ 0 (Ioi 0) ω = firstAbove X₁ 0 ω := by
      unfold firstEntranceTime firstAbove
      congr 1
      ext t
      simp only [mem_image,mem_setOf_eq,zero_add,mem_Ioi,eq_comm,and_assoc]
    have hEq : firstAbove X₂ 0 =ᵐ[P] firstAbove X₁ 0 := by
      filter_upwards [he] with ω ho
      unfold firstAbove
      congr 1
      ext u
      simp only [mem_setOf_eq,ho]
    have hMeas := Noba2021.Bridges.strictPositivePassageMeasurable X₂ 0 hm hc
    have hEvent := hMeas (measurableSet_singleton (0:WithTop ℝ≥0))
    have hμ : P {ω | firstAbove X₂ 0 ω = 0} = 1 := by
      unfold IsRegularFor at hR
      simp only [hfirst] at hR
      have hh : P {ω | firstAbove X₂ 0 ω = 0} = P {ω | firstAbove X₁ 0 ω = 0} :=
        measure_congr (hEq.mono fun w hw => by
          change (firstAbove X₂ 0 w = 0) = (firstAbove X₁ 0 w = 0)
          rw [hw])
      exact hh.trans hR
    have hAE : ∀ᵐ ω ∂P, firstAbove X₂ 0 ω = 0 := (mem_ae_iff_prob_eq_one hEvent).mpr hμ
    filter_upwards [hAE,hEq] with ω hω ho
    exact ho.symm.trans hω
  have hZm (t : ℝ≥0) : Measurable (Z t) := (hZa t).mono (F.le t) le_rfl
  have hA := H M.X Z hZm (fun ω t => (hZc ω t).1) hZX hpos
  have hN := H (fun t ω => -M.X t ω) (fun t ω => -Z t ω) (fun t => (hZm t).neg)
    (fun ω t => (hZc ω t).1.neg) (hZX.mono (fun _ hw t => congrArg Neg.neg (hw t))) hneg
  have hsign (ω : Ω) : firstAbove (fun t w => -M.X t w) 0 ω = firstBelow M.X 0 ω := by
    unfold firstAbove firstBelow
    congr 1
    ext t
    simp only [mem_setOf_eq,neg_pos]
  simpa only [hsign] using hA.and hN
