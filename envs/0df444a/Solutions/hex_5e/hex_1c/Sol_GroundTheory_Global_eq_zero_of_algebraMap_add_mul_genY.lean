-- Prove2me | solution 1 for GroundTheory.Global.eq_zero_of_algebraMap_add_mul_genY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:13:03.983492+00:00
-- url     : https://prove2.me/submissions/17086706-033e-405a-b15c-48997ac0ea8c

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
import Theorems.hex_b8.hex_cd.Thm_GroundTheory_Arith_Abelian_algebraMap_smul_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] (W : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution {P Q : F[X]}
    (h : algebraMap F[X] W.toAffine.FunctionField P +
      algebraMap F[X] W.toAffine.FunctionField Q * genY W = 0) : P = 0 ∧ Q = 0 := by
  rw [← algebraMap_smul_basis] at h
  have h' := (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)
    (h.trans (map_zero _).symm)
  exact smul_basis_eq_zero h'
end GroundTheory.Global
