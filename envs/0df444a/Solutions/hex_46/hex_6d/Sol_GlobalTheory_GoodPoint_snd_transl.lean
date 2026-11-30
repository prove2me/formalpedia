-- Prove2me | solution 1 for GlobalTheory.GoodPoint.snd_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:31.081837+00:00
-- url     : https://prove2.me/submissions/80d5b9b1-d44b-4940-9617-4abd86ddaeee

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_17.hex_a2.Thm_GlobalTheory_GoodPoint_comp_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
namespace GlobalTheory.GoodPoint
theorem _root_.solution (x : baseOver S ⟶ A) : snd (baseOver S) A ≫ transl A x = translPt A x := by
  rw [comp_transl, toBaseOver_unique (toBaseOver _) (fst (baseOver S) A)]; rfl
end GlobalTheory.GoodPoint
