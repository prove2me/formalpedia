-- Prove2me | solution 1 for UpperTheory.V.Fb.coe_cptEq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:26:33.822368+00:00
-- url     : https://prove2.me/submissions/eddd11ab-f0cb-48d4-b3bb-9742a44d938a

import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_6c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_MemArchMaxCompactIffOrthogonalAtInfinitePlaces
import Definitions.hex_76.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightInfGLLeOpNorm
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
theorem solution (k : TR.Kinf E a) : (cptEq E a k : archGroup E a) = grpEq E a (Unitary.toUnits k) := by
  exact rfl
