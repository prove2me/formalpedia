-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.fix_ml_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:23.262733+00:00
-- url     : https://prove2.me/submissions/042aa2f4-3fce-42a2-ad6f-efb3a24e97b8

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
import Theorems.hex_7c.hex_63.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_ml
import Theorems.hex_f9.hex_de.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_mul
import Theorems.hex_85.hex_0b.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_one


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
theorem _root_.solution {S : Set (Etau K τ)} {t : K} (a : (Etau K τ)ˣ) :
    IsFixP O τ t (PS.ml a S) ↔ IsFixP O τ (t * PS.nU a) S := by
  refine ⟨fun h => ?_, PS.fix_ml a⟩
  have h1 : IsFixP O τ (t * PS.nU a) (PS.ml a⁻¹ (PS.ml a S)) := by
    refine PS.fix_ml _ ?_
    rwa [mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
  rwa [← PS.ml_mul, inv_mul_cancel, PS.ml_one] at h1
end UpperTheory.V.Z.Sym.Loc.PK
