-- Prove2me | solution 1 for D1Bound5.pellFieldCoverageBlock22_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:05:51.726605+00:00
-- url     : https://prove2.me/submissions/a0bea865-8793-4474-9191-7f22dbadb7f4

import Init
import Definitions.hex_d8.hex_b1.Def_D1Bound5_PellFiniteFieldCoverageLight_Definitions

section
namespace D1Bound5
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/-- Exact coverage of original indices 1100 through 1149. -/
theorem _root_.solution :
    ∀ k : Fin 50, PellFieldCoverageLightAt (1100+k.val) := by
  decide +kernel

end D1Bound5
end
