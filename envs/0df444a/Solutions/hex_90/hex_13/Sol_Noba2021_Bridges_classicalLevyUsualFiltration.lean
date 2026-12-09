-- Prove2me | solution 1 for Noba2021.Bridges.classicalLevyUsualFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:39:43.795484+00:00
-- url     : https://prove2.me/submissions/dfe4792c-5eca-4ee0-8e48-6ebd99008a7f

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
import Theorems.hex_00.hex_cd.Thm_Noba2021_Bridges_indepAfterAddingNullSets
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [P.IsComplete] [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : SpectrallyNegativeLevy P F) :
    ∃ (G : Filtration ℝ≥0 mΩ) (Y : SpectrallyNegativeLevy P G),
      Y.X=X.X ∧ Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν ∧ G.IsRightContinuous ∧
        ∀ A : Set Ω, P A=0 → MeasurableSet[G 0] A := by
  let N : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.generateFrom {s : Set Ω | P s=0}
  have hN : N () ≤ mΩ := MeasurableSpace.generateFrom_le (fun s hs => measurableSet_of_null hs)
  let W : Filtration ℝ≥0 mΩ :=
    { seq := fun t => F t ⊔ N ()
      mono' := fun s t hst => sup_le_sup_right (F.mono hst) (N ())
      le' := fun t => sup_le (F.le t) hN }
  let Y₀ : SpectrallyNegativeLevy P W :=
    { X with
      adapted := fun t => (X.adapted t).mono (le_sup_left : F t ≤ F t ⊔ N ()) le_rfl
      indepIncrements := by
        intro s t hst
        have hI := X.indepIncrements s t hst
        have hA : MeasurableSpace.comap (fun ω => X.X t ω-X.X s ω) inferInstance ≤ mΩ :=
          ((X.adapted t).mono (F.le t) le_rfl |>.sub
            ((X.adapted s).mono (F.le s) le_rfl)).comap_le
        exact Noba2021.Bridges.indepAfterAddingNullSets P _ _ hA (F.le s) hI }
  let G := W.rightCont
  let Y : SpectrallyNegativeLevy P G :=
    { Y₀ with
      adapted := fun t => (Y₀.adapted t).mono (W.le_rightCont t) le_rfl
      indepIncrements := fun s t hst =>
        AvramDividend.Classical.levy_indepIncrements_rightCont Y₀ s t hst }
  refine ⟨G,Y,rfl,rfl,rfl,rfl,inferInstance,?_⟩
  intro A hA
  apply W.le_rightCont 0
  exact (le_sup_right : N () ≤ F 0 ⊔ N ()) A (MeasurableSpace.measurableSet_generateFrom hA)
