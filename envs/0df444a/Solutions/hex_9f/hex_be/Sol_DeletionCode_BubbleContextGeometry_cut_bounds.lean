-- Prove2me | solution 1 for DeletionCode.BubbleContextGeometry.cut_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T05:27:00.528796+00:00
-- url     : https://prove2.me/submissions/08f6bccd-a17d-4f97-95e0-d08ba18e2443

import Definitions.hex_b3.hex_2d.Def_DeletionCode_BubbleEndpoints
import Definitions.hex_eb.hex_4a.Def_DeletionCode_BubblePathSimplicity
import Definitions.hex_62.hex_9e.Def_DeletionCode_BubbleLocalSpectrum
import Definitions.hex_b6.hex_31.Def_DeletionCode_BubbleContextGeometry
import Theorems.hex_16.hex_73.Thm_DeletionCode_CatalogueWords_BubbleWord_longWord_length
import Theorems.hex_5e.hex_db.Thm_DeletionCode_CatalogueWords_BubbleWord_shortWord_length


set_option autoImplicit true
open DeletionCode DeletionCode.BubbleContextGeometry
open Windows HeaderRecovery CatalogueWords SpectrumLocalization
namespace DeletionCode.BubbleContextGeometry
theorem _root_.solution {k : ℕ} (bubble : BubbleWord k) :
    editOffset k < bubble.longWord.length ∧ editOffset k ≤ bubble.shortWord.length := by
  have hlo := bubble.rho_lower
  have hhi := bubble.rho_upper
  simp only [bubble.longWord_length, bubble.shortWord_length, longLength, shortLength,
    BubbleWord.header, editOffset, windowLength]
  omega
end DeletionCode.BubbleContextGeometry
