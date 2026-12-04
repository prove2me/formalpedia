-- Prove2me | solution 1 for Formalism.L2.Geo.junkLocalData_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:43.016394+00:00
-- url     : https://prove2.me/submissions/ed872b6c-768e-4ec3-8873-6b66290e24c4

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Theorems.hex_3b.hex_9e.Thm_Formalism_L2_Geo_locT_not_good
import Theorems.hex_c8.hex_db.Thm_Formalism_L2_Geo_rhoJ_pos
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts NumberField Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7) (r j p : ℕ) (c : CF p) (ρ : ℕ)
namespace Formalism.L2.Geo
theorem _root_.solution {r p : ℕ} (hr : 2 ≤ r) (hp : 2 ≤ p) :
    ∃ y : (junkLocalData D r j p).Pt (junkLocalData D r j p).Xm, ¬ (junkLocalData D r j p).good y :=
  ⟨true, locT_not_good D r j p (cfJunk p) (rhoJ r p) (rhoJ_pos hr hp)⟩
end Formalism.L2.Geo
