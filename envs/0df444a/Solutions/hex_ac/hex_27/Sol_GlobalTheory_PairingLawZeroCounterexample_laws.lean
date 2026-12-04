-- Prove2me | solution 1 for GlobalTheory.PairingLawZeroCounterexample.laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:37:18.939322+00:00
-- url     : https://prove2.me/submissions/123d9539-a4a5-427c-9135-07a334fb7a1f

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Theorems.hex_3d.hex_46.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_and_sections
import Theorems.hex_2c.hex_5a.Thm_GlobalTheory_AbLaw_FromCube_all_of_cubeGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLawZeroCounterexample
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
namespace GlobalTheory.PairingLawZeroCounterexample
theorem _root_.solution : WeilSt ∧ WeilNondegSt ∧ CharPairSt :=
  have h := GlobalTheory.AbLaw.FromCube.all_of_cubeGen GlobalTheory.AbLaw.CubeAssembly.cube_and_sections.1
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
end GlobalTheory.PairingLawZeroCounterexample
