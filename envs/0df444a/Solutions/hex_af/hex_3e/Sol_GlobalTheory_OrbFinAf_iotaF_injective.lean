-- Prove2me | solution 1 for GlobalTheory.OrbFinAf.iotaF_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:54.581206+00:00
-- url     : https://prove2.me/submissions/bfbf5f2e-36e2-4ecd-a78e-8a3f9fbbed00

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_6b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLocalCenterFiniteMaximalIdeals
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.OrbFinAf
theorem _root_.solution (G : HTGroup p) (v : AwayP p) : Function.Injective (iotaF G v) := by
  have hf : Function.Injective (IsScalarTower.toAlgHom ℚ G.F G.C).toLinearMap :=
    (algebraMap G.F G.C).injective
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := Qv v) _ hf
end GlobalTheory.OrbFinAf
