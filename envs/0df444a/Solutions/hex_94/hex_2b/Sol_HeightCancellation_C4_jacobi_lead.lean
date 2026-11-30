-- Prove2me | solution 1 for HeightCancellation.C4.jacobi_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:40.482234+00:00
-- url     : https://prove2.me/submissions/076bc875-af4d-4c71-8d07-f98179de7ffb

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Theorems.hex_0a.hex_3e.Thm_HeightCancellation_C4_jacobi
import Theorems.hex_be.hex_f5.Thm_HeightCancellation_C4_re_mul_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
namespace HeightCancellation.C4
theorem _root_.solution {q : ℕ} (O : Matrix (Fin q) (Fin q) ℂ) (hO : O.PosDef) {k l : ℕ} (e : k + l = q) :
    O.det.re * leadMinor (revDual O) l = leadMinor O k := by
  subst e
  unfold leadMinor
  rw [dif_pos (Nat.le_add_left l k), dif_pos (Nat.le_add_right k l), ← jacobi O hO.det_pos.ne',
    re_mul_pos hO.det_pos]
end HeightCancellation.C4
