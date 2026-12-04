-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntLat.sgm_pinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:09:17.214366+00:00
-- url     : https://prove2.me/submissions/594cbc32-d553-4e09-809c-996ecfcea5d3

import Mathlib
import Definitions.hex_37.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemDdPowMulQd
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLocGlob
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_55.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NegOnePowMulSelf
import Theorems.hex_dc.hex_d2.Thm_Formalism_L2_SG_Pf_BlockPermutation_pinv_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (w : Point D.host.E (D.R.rS + 1))
namespace Formalism.L2.SG.Pf.StabIntLat
theorem _root_.solution (a c : Fin (D.R.rS + 1)) (hs : blkOf w.1 a.val = blkOf w.1 c.val) :
    sgm a c * sgm (pinv w c) (pinv w a) = (1 : D.host.E) := by
  unfold sgm
  have h1 := pinv_add w a c hs
  have ha := a.isLt; have hc := c.isLt; have ha' := (pinv w a).isLt; have hc' := (pinv w c).isLt
  rw [show ((-1 : D.host.E)) ^ (D.R.rS - a.val) * (-1) ^ (D.R.rS - c.val) *
      ((-1) ^ (D.R.rS - (pinv w c).val) * (-1) ^ (D.R.rS - (pinv w a).val)) =
      (-1) ^ ((D.R.rS - a.val) + (D.R.rS - c.val) + (D.R.rS - (pinv w c).val) + (D.R.rS - (pinv w a).val)) by ring]
  exact Even.neg_one_pow ⟨2 * D.R.rS - (pinv w a).val - a.val, by omega⟩
end Formalism.L2.SG.Pf.StabIntLat
