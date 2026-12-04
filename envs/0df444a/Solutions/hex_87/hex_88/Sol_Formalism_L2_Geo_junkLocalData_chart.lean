-- Prove2me | solution 1 for Formalism.L2.Geo.junkLocalData_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:03:11.131664+00:00
-- url     : https://prove2.me/submissions/ab68fa4f-2b5c-43d8-bafc-b6c846671c7e

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Theorems.hex_c4.hex_ba.Thm_Formalism_L2_Geo_rkB_true_pos
import Theorems.hex_b2.hex_6b.Thm_Formalism_L2_Geo_locT_isChart
import Theorems.hex_c8.hex_db.Thm_Formalism_L2_Geo_rhoJ_pos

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
    ∃ (y : (junkLocalData D r j p).DVP) (e : (junkLocalData D r j p).Ext y)
      (χ : (junkLocalData D r j p).Chart (junkLocalData D r j p).Xm y e),
      0 < (junkLocalData D r j p).dvRho y ∧ IsChart (junkLocalData D r j p) χ :=
  ⟨true, (), (), rkB_true_pos (rhoJ_pos hr hp), locT_isChart D r j p (cfJunk p) (rhoJ r p) (rhoJ_pos hr hp)⟩
end Formalism.L2.Geo
