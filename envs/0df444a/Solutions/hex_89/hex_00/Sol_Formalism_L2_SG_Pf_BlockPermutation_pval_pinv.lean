-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BlockPermutation.pval_pinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:56.691159+00:00
-- url     : https://prove2.me/submissions/502ae8cb-c19a-4f36-8b9b-6ef148960adc

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
import Theorems.hex_b7.hex_1c.Thm_Formalism_L2_SG_Pf_BlockPermutation_pval_pperm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
variable {K : Type*} [Field K]
variable {N : ℕ} (p : Point K N)
namespace Formalism.L2.SG.Pf.BlockPermutation
theorem _root_.solution (a : Fin N) : pval p.1 (pinv p a).val = pval p.1 a.val :=
  pval_pperm p.1 a.val (by rw [p.2.2]; exact a.isLt)
end Formalism.L2.SG.Pf.BlockPermutation
