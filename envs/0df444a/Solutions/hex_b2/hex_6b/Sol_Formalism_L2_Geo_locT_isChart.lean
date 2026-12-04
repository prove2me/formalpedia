-- Prove2me | solution 1 for Formalism.L2.Geo.locT_isChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:47:21.572154+00:00
-- url     : https://prove2.me/submissions/16cb0fa2-17b5-40f9-a441-e4fd79cf9a92

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Theorems.hex_c4.hex_ba.Thm_Formalism_L2_Geo_rkB_true_pos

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
theorem _root_.solution (h : 0 < ρ) : IsChart (locT D r j p c ρ) (Z := ()) (y := true) (e := ()) () :=
  ⟨trivial, trivial, rkB_true_pos h, trivial, trivial⟩
end Formalism.L2.Geo
