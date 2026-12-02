-- Prove2me | solution 1 for DetDLP.scalar_contraction_probe_def_import2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T13:53:54.851432+00:00
-- url     : https://prove2.me/submissions/2818b831-5048-4afa-a4cd-bd86e7edca11

import Definitions.hex_26.hex_f7.Def_OAIQ081S000
import Theorems.hex_67.hex_15.Thm_HodgeComputer_CycleQ2_probe_dry_run

set_option autoImplicit false

namespace DetDLP
theorem _root_.solution : True := by
  first
  | exact HodgeComputer.CycleQ2.probe_dry_run
  | (intros; exact HodgeComputer.CycleQ2.probe_dry_run)
  | (apply HodgeComputer.CycleQ2.probe_dry_run <;> first | assumption | infer_instance)
end DetDLP
