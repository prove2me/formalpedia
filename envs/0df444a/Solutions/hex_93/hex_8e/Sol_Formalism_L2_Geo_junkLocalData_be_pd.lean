-- Prove2me | solution 1 for Formalism.L2.Geo.junkLocalData_be_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:31:25.704407+00:00
-- url     : https://prove2.me/submissions/b20b0e08-ec84-40e5-9ef6-2cb773d7efd0

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Theorems.hex_9e.hex_d9.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beK_int
import Theorems.hex_c0.hex_7a.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_be_pos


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
theorem _root_.solution {Z : (junkLocalData D r j p).Mdl} (y : (junkLocalData D r j p).Pt Z) (n : ℕ)
    (b : Module.Basis (Fin n) ℤ ((junkLocalData D r j p).Ylat y)) (x : Fin n → ℝ) :
    x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * (junkLocalData D r j p).be y (b i) (b k) :=
  fun hx => pd_of_int ((junkLocalData D r j p).be y) ((junkLocalData D r j p).be_symm y)
    (fun a a' => beK_int D (rkB (rhoJ r p) y) a a') ((junkLocalData D r j p).be_pos y) b x hx
end Formalism.L2.Geo
