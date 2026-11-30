-- Prove2me | solution 1 for GroundTheory.Global.degree_frobeniusIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:37:19.967276+00:00
-- url     : https://prove2.me/submissions/64271273-1c35-421c-900d-9596f07ae735

import Mathlib
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
import Theorems.hex_e7.hex_d5.Thm_GroundTheory_Global_fieldRange_comap_frobeniusIsogeny
import Theorems.hex_59.hex_7e.Thm_GroundTheory_Arith_Abelian_finrank_powField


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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
  [CharP F p]
namespace GroundTheory.Global
theorem _root_.solution [PerfectRing F p] : (frobeniusIsogeny E p).degree = p := by
  have h := congrArg (fun M : IntermediateField F E.toAffine.FunctionField =>
    Module.finrank M E.toAffine.FunctionField) (fieldRange_comap_frobeniusIsogeny E p)
  rw [Isogeny.degree]
  exact h.trans (finrank_powField E p)
end GroundTheory.Global
