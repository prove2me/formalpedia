-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.closedPositiveEntranceRegularOrIrregularV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:10:01.39631+00:00
-- url     : https://prove2.me/submissions/b00becc0-783a-4950-b6be-1a8e680e9a78

import Theorems.hex_78.hex_9c.Thm_Kyprianou_Ch06_Bridges_completedInitialZeroOneV2
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_88.hex_c0.Thm_Kyprianou_Ch06_Bridges_entranceEqualsShiftedHitting
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- The closed positive entrance germ obeys the regular-or-irregular
dichotomy, using the completed natural filtration at time zero. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY : ProbabilityTheory.IsLevyProcess Y P := Bridges.realLevySourceToPublished P X hX
  obtain ⟨F,hF,hR,_⟩ := Bridges.completedNaturalFiltrationForNormalisation P X hX
  let B : Set Real := Ici 0
  let U := Kyprianou.Ch03.firstEntranceTime Y B
  let V := Kyprianou.Ch03.firstHittingTime Y B
  have hU (w : Omega) (hw : U w ≠ ⊤) : U w = (((U w).untopD 0 : NNReal) : WithTop NNReal) := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [← hr, WithTop.untopD_coe]
  have hV (w : Omega) (hw : V w ≠ ⊤) : V w = (((V w).untopD 0 : NNReal) : WithTop NNReal) := by
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [← hr, WithTop.untopD_coe]
  have hstop := Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isClosed
    P F Y hY hF B isClosed_Ici
    (fun w => (U w).untopD 0) (fun w => (V w).untopD 0)
    (fun w hw => hU w (by simpa using hw))
    (fun w hw => hV w (by simpa using hw))
  have hEq (w : Omega) : firstEntranceTime X 0 B w = V w := by
    have h := Bridges.entranceEqualsShiftedHitting Y 0 B w
    simp only [zero_add] at h
    change firstEntranceTime Y 0 B w = V w at h
    rw [← h]
    unfold firstEntranceTime
    congr 1
    ext z
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,⟨ht.1,by simpa [Y,ne_of_gt ht.1] using ht.2⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,⟨ht.1,by simpa [Y,ne_of_gt ht.1] using ht.2⟩,rfl⟩
  have hA : MeasurableSet[F 0] {w | firstEntranceTime X 0 B w = 0} := by
    have he : {w | firstEntranceTime X 0 B w = 0} = {w | V w ≤ (0 : WithTop NNReal)} := by
      ext w
      simp only [mem_ofPred_eq,hEq]
      exact ⟨fun h => h.le,fun h => le_antisymm h zero_le⟩
    rw [he]
    exact hstop 0
  have h01 := Bridges.completedInitialZeroOneV2 P Y (fun w => by simp [Y]) F hF _ hA
  exact h01.elim Or.inr Or.inl
