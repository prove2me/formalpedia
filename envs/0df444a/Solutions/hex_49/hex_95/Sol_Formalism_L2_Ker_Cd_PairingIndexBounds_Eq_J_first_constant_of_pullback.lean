-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.first_constant_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:23:15.583399+00:00
-- url     : https://prove2.me/submissions/18ec57d1-dd65-437a-9238-da4765d8f0ab

import Definitions.hex_3a.hex_40.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JArith
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_OneEntryMem
import Definitions.hex_a2.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantOfTrianglesData
import Definitions.hex_b2.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_EqPOf
import Definitions.hex_8e.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JFinal
import Theorems.hex_22.hex_d5.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_first_constant_of_gauss_sum
import Theorems.hex_bd.hex_40.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_gaussRow_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Cd.Base D cc δ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (hL : B.LatAll) (hTL : Tr0L D B.tor) (hNeg : NegOneNorm D) : J1 B :=
  first_constant_of_gauss_sum hS hL hTL (gaussRow_of B hS hL hNeg)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
