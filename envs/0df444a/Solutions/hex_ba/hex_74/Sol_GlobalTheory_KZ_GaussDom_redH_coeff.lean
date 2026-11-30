-- Prove2me | solution 1 for GlobalTheory.KZ.GaussDom.redH_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:22.592837+00:00
-- url     : https://prove2.me/submissions/bf9dbf5e-b938-4935-9aae-03fc38c02f04

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
namespace GlobalTheory.KZ.GaussDom
theorem _root_.solution (x : HahnSeries ℚ V) (r : ℚ) :
    (redH V x).coeff r = IsLocalRing.residue V (x.coeff r) := rfl
end GlobalTheory.KZ.GaussDom
