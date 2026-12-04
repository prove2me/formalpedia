-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.nPt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:41:12.053345+00:00
-- url     : https://prove2.me/submissions/1241b867-6de5-462f-a10a-a19f9f4770ee

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_9f.hex_4b.Thm_Formalism_L2_SG_Pf_OrderedProducts_one_le_rd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
variable (D : D7)
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution (k TT : ℕ) (γ : PN.Pts D.host.E D.R.rS) : 0 ≤ nPt D.host.rdE k TT γ := by
  have hrd0 : 0 ≤ D.host.rdE := zero_le_one.trans (one_le_rd D)
  unfold nPt
  exact Finset.prod_nonneg fun p _ => mul_nonneg
    (pow_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hrd0 _)) (apply_nonneg p _)) _)
    (Finset.prod_nonneg fun a _ => pow_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hrd0 _)) (apply_nonneg p _)) _)
end Formalism.L2.SG.Pf.OrderedProducts
