-- Prove2me | solution 1 for Formalism.HC.WinAll.windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:43:41.193896+00:00
-- url     : https://prove2.me/submissions/be3f44db-be3c-4933-a9c6-68137172fe25

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Theorems.hex_65.hex_6f.Thm_Formalism_HC_hasWindows_of_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC
namespace Formalism.HC
namespace WinAll
theorem _root_.solution {eps : ℝ} {Fm : FamCore eps} (h : WinAll Fm) (la : ℝ) : Fm.Windows la := by
  obtain ⟨x0, h⟩ := h
  exact hasWindows_of_large h la
end WinAll
end Formalism.HC
