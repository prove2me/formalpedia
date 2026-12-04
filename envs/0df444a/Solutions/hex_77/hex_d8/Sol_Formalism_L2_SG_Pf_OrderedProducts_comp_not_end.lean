-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.comp_not_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:41:07.886299+00:00
-- url     : https://prove2.me/submissions/db3e2683-1322-4afb-b1b3-a8aff775e5ff

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_38.hex_30.Thm_Formalism_L2_SG_Pf_OrderedProducts_comp_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution {n : ℕ} (c : Composition (n + 1)) (h : 0 < c.length)
    (hb : c.blocksFun ⟨c.length - 1, by omega⟩ ≠ 1) (q : ℕ) : n ≠ c.sizeUpTo q := by
  intro heq
  have hlast := comp_last c h
  have hpos := c.one_le_blocksFun ⟨c.length - 1, by omega⟩
  rcases Nat.lt_or_ge q c.length with hq | hq
  · have hmono : c.sizeUpTo q ≤ c.sizeUpTo (c.length - 1) := c.monotone_sizeUpTo (by omega)
    omega
  · have := c.sizeUpTo_ofLength_le q hq
    omega
end Formalism.L2.SG.Pf.OrderedProducts
