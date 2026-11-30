-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.algebraMap_poly_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:07:15.693806+00:00
-- url     : https://prove2.me/submissions/db0618e3-9a64-4e3f-8d97-7a5f36c2c85c

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_0b.hex_16.Thm_GroundTheory_Arith_Abelian_aeval_genX
import Theorems.hex_f8.hex_f3.Thm_GroundTheory_Arith_Abelian_aeval_genX_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)
omit [IsAlgClosed F] [DecidableEq F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {p : F[X]} (hp : p ≠ 0) :
    algebraMap F[X] E.toAffine.FunctionField p ≠ 0 := by
  rw [← aeval_genX]; exact (aeval_genX_eq_zero_iff E p).not.mpr hp
end GroundTheory.Arith.Abelian
