-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans.finrank_Wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:38:20.109482+00:00
-- url     : https://prove2.me/submissions/28add7d7-5542-496a-8ab5-f6353b238c5e

import Mathlib
import Definitions.hex_4a.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowParseval
import Definitions.hex_6e.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_InWLeft
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Theorems.hex_de.hex_d0.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_ker_phi
import Theorems.hex_53.hex_3b.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_range_phi
import Theorems.hex_78.hex_9a.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_finrank_V

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
theorem _root_.solution : Module.finrank D.host.E (Wb X) = D.R.k + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (phi X)
  rw [range_phi, ker_phi, finrank_top, Module.finrank_prod, Module.finrank_fin_fun, finrank_V X] at h
  omega
end Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
