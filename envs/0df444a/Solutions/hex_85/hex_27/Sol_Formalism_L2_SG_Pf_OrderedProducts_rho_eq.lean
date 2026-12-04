-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.rho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:55:29.628384+00:00
-- url     : https://prove2.me/submissions/eec20165-7523-4bbb-a8f1-298cbf899648

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
theorem _root_.solution (a s : ℕ) (hs : 1 ≤ s) (h : a + s ≤ D.R.rS + 1) :
    rhoReal D (a + 1) s = (D.host.rdE ^ (2 * D.R.rS + 1 + s - 2 * (a + s)))⁻¹ := by
  unfold rhoReal
  rw [← zpow_natCast, ← zpow_neg]
  congr 1
  have h2 : 2 * (a + s) ≤ 2 * D.R.rS + 1 + s := by omega
  push_cast [Nat.cast_sub h2]
  ring
end Formalism.L2.SG.Pf.OrderedProducts
