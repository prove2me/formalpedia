-- Prove2me | solution 1 for Gabric2026.join_figure_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:07:58.825374+00:00
-- url     : https://prove2.me/submissions/46bca886-6ca3-437e-b877-609510dfcbf4

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem join_figure_admissible_arch : Admissible [0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  refine ⟨by decide, ⟨3, [0, 1, 0, 1, 1, 0, 1, 1], by norm_num, by decide, by decide⟩,
    ⟨2, [0, 0, 0, 1, 0, 1, 0, 1, 1], by norm_num, by decide, by decide⟩⟩

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution : Admissible [0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  apply Gabric2026.join_figure_admissible_arch <;> assumption
