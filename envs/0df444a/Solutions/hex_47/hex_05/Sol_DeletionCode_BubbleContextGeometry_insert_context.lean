-- Prove2me | solution 1 for DeletionCode.BubbleContextGeometry.insert_context
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:18:37.767223+00:00
-- url     : https://prove2.me/submissions/ceaf5c1f-2967-4347-b251-30d326c0f752

import Definitions.hex_b3.hex_2d.Def_DeletionCode_BubbleEndpoints
import Definitions.hex_eb.hex_4a.Def_DeletionCode_BubblePathSimplicity
import Definitions.hex_62.hex_9e.Def_DeletionCode_BubbleLocalSpectrum
import Definitions.hex_b6.hex_31.Def_DeletionCode_BubbleContextGeometry
import Theorems.hex_9f.hex_be.Thm_DeletionCode_BubbleContextGeometry_cut_bounds
import Theorems.hex_1a.hex_f9.Thm_DeletionCode_BubbleContextGeometry_delete_context
import Theorems.hex_09.hex_f2.Thm_DeletionCode_SpectrumLocalization_listLetters_middle
import Theorems.hex_b3.hex_5b.Thm_DeletionCode_Windows_insert_delete


set_option autoImplicit true
open DeletionCode DeletionCode.BubbleContextGeometry
open Windows HeaderRecovery CatalogueWords SpectrumLocalization
namespace DeletionCode.BubbleContextGeometry
theorem _root_.solution {k : ℕ} (bubble : BubbleWord k) (x y : List Bool) :
    insertAt (listLetters (x ++ (bubble.shortWord ++ y)))
        (x.length + editOffset k) bubble.bit =
      listLetters (x ++ (bubble.longWord ++ y)) := by
  have hbit : listLetters (x ++ (bubble.longWord ++ y)) (x.length + editOffset k) =
      bubble.bit := by
    rw [listLetters_middle x bubble.longWord y _ (cut_bounds bubble).1]
    exact bubble.header_bit
  calc
    insertAt (listLetters (x ++ (bubble.shortWord ++ y)))
        (x.length + editOffset k) bubble.bit =
      insertAt (deleteAt (listLetters (x ++ (bubble.longWord ++ y)))
        (x.length + editOffset k)) (x.length + editOffset k)
        (listLetters (x ++ (bubble.longWord ++ y)) (x.length + editOffset k)) := by
          rw [delete_context, hbit]
    _ = _ := insert_delete _ _
end DeletionCode.BubbleContextGeometry
