-- Prove2me | solution 1 for shiftedTailSurvivalContactV5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:06:03.940456+00:00
-- url     : https://prove2.me/submissions/ccd7ec78-7f23-4a1f-9090-f4a5bc6dbad1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
open Kyprianou.Ch06 Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s : NNReal) (w : Omega)
    (hContinuous : Continuous (fun t : NNReal => L t w))
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hZero : L 0 w = 0)
    (hFinite : excursionInverseClockV2 L s w ≠ ⊤) :
    (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
      L ((excursionInverseClockV2 L s w).untopD 0) w = s := by
  let T := (excursionInverseClockV2 L s w).untopD 0
  have hT : excursionInverseClockV2 L s w = (T : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hFinite
    dsimp only [T]
    rw [← hu, WithTop.untopD_coe]
  have hNonempty : {t : NNReal | s < L t w}.Nonempty := by
    by_contra hn
    apply hFinite
    unfold excursionInverseClockV2
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, sInf_empty]
  obtain ⟨u,hu⟩ := hNonempty
  refine ⟨lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hu)
    (le_iSup (fun t => (L t w : WithTop NNReal)) u), ?_⟩
  have hi : inverseLocalTime L s w = (T : WithTop NNReal) := hT
  exact (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hMonotone hContinuous hZero s T hi).1
