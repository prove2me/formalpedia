-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.yy_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:31.323128+00:00
-- url     : https://prove2.me/submissions/05c81470-e878-4cef-8494-c41883df4240

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
import Theorems.hex_01.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_algebraMap_etau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
theorem _root_.solution {π : O} {m : ℕ} {x : Etau K τ} (hx : IsIntegral O x) : IsIntegral O (yy π m x) := by
  show IsIntegral O (algebraMap O K (π ^ m) • x)
  rw [Algebra.smul_def, ← algebraMap_etau]
  exact isIntegral_algebraMap.mul hx
end UpperTheory.V.Z.Sym.Loc.PK
