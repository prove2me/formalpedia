-- Prove2me | solution 1 for Formalism.L2.DIV.linkDIVt_of_rowsT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:41:35.926204+00:00
-- url     : https://prove2.me/submissions/7fa341c7-88e9-4c96-bd03-f530aa184f24

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_18.hex_73.Thm_Formalism_L2_DIV_linkDIVt_of_rowsF
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
attribute [instance] DivisionRowsColumns.grp DivisionRowsColumns.fin
namespace Formalism.L2.DIV
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (Rt : Σ' x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsColumns (Fm.L x i)) (Cabs CH : ℝ)
    (B : BridgeRowsT Fm Rt Cabs CH) : LinkDIVt Fm Cabs CH :=
  linkDIVt_of_rowsF Fm (rowsTtoF Rt) Cabs CH B.toF
end Formalism.L2.DIV
