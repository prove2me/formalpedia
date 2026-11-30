-- Prove2me | solution 2 for OAI.Laughlin.Certificate.yRow_5_1_5_5
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-28T21:07:10.256342+00:00
-- url     : https://prove2.me/submissions/6f1de5cc-f6d1-4b1c-a16e-26ae6ed12518

import Mathlib
import Definitions.hex_fc.hex_4f.Def_OAIQ047L000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem _root_.solution : yRow 5 1 5 (rows[5]!) = (209580109115659324643705 / 3758096384 : ℚ) := by
  decide +kernel

end Laughlin.Certificate

end OAI
end
