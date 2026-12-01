-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockValueContinuousV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:47:12.071197+00:00
-- url     : https://prove2.me/submissions/610422b4-57a7-4683-a8d3-b7cefc01ad82

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_27.hex_fc.Thm_Kyprianou_Ch06_WorkerC3_clampedInverseClockLevel
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem solution
    {Omega : Type}
    (L : NNReal → Omega → NNReal)
    (w : Omega)
    (hm : Monotone (fun t : NNReal => L t w))
    (hc : Continuous (fun t : NNReal => L t w))
    (h0 : L 0 w = 0)
    (s : NNReal) :
    excursionInverseClockV2 L s w ≠ ⊤ → L ((excursionInverseClockV2 L s w).untopD 0) w = s := by
  intro hNe
  have hInv : excursionInverseClockV2 L s w = inverseLocalTime L s w := rfl
  rw [hInv] at hNe ⊢
  have hSetNe : {t : NNReal | s < L t w}.Nonempty := by
    by_contra hCon
    have hEmptySet : {t : NNReal | s < L t w} = ∅ := Set.not_nonempty_iff_eq_empty.mp hCon
    have hImgEmpty : ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t w}) = ∅ := by
      rw [hEmptySet, Set.image_empty]
    have hTop : inverseLocalTime L s w = ⊤ := by
      unfold inverseLocalTime
      rw [hImgEmpty, sInf_empty]
    exact hNe hTop
  obtain ⟨t0, ht0⟩ := hSetNe
  have hTle : inverseLocalTime L s w ≤ (t0 : WithTop NNReal) := by
    unfold inverseLocalTime
    apply sInf_le
    exact Set.mem_image_of_mem _ ht0
  have hMin : min (t0 : WithTop NNReal) (inverseLocalTime L s w) = inverseLocalTime L s w :=
    min_eq_right hTle
  have hClamped := Kyprianou.Ch06.WorkerC3.clampedInverseClockLevel L w hm hc h0 s t0
  rw [hMin] at hClamped
  have hMinL : min (L t0 w) s = s := min_eq_right (le_of_lt ht0)
  rw [hMinL] at hClamped
  exact hClamped
