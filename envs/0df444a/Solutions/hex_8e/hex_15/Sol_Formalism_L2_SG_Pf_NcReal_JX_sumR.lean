-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.sumR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:20:09.578455+00:00
-- url     : https://prove2.me/submissions/7d85176b-b585-4344-95cf-4e0da963c571

import Mathlib
import Definitions.hex_8e.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCC
import Definitions.hex_d2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCV
import Theorems.hex_45.hex_8c.Thm_Formalism_L2_SG_Pf_NcReal_JX_sum_id_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (R K : ℝ) (n : ℕ) : ∑ b ∈ range n, ((K + 1) * (1 - 2 * (R - b))) = (K + 1) * (n - 2 * R * n + n * (n - 1)) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, sum_id_real]
  push_cast; ring
end Formalism.L2.SG.Pf.NcReal.JX
