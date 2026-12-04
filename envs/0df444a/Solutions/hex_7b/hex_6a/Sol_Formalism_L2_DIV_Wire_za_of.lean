-- Prove2me | solution 1 for Formalism.L2.DIV.Wire.za_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:39:07.046059+00:00
-- url     : https://prove2.me/submissions/1d60c08e-3b9d-4803-96d6-04743017e254

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_aa.hex_97.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_PerTuple
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Definitions.hex_c6.hex_50.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeWire
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_ee.hex_1a.Thm_Formalism_MainNotions_WeightDegreeSizes_zero_gain_above_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Wire
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.DIV
variable {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps}
namespace Formalism.L2.DIV.Wire
theorem _root_.solution (Fm : Formalism.MainNotions.FamP eps) : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.L x i).ZeroAbove :=
  ⟨Fm.x1 + 1, fun x hx i => Formalism.MainNotions.WeightDegreeSizes.zero_gain_above_family Fm x (by linarith) i⟩
end Formalism.L2.DIV.Wire
