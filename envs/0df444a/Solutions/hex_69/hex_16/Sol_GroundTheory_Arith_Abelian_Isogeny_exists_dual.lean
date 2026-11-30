-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:01.500151+00:00
-- url     : https://prove2.me/submissions/121003b2-42f7-4e05-9d95-4fe811c26e24

import Mathlib
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Theorems.hex_57.hex_f1.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_dual
import Theorems.hex_1e.hex_16.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_dual
import Theorems.hex_b6.hex_64.Thm_GroundTheory_Arith_Abelian_Isogeny_dual_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') :
    ∃ ψ : Isogeny E' E,
      ψ.comp φ = mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne') ∧
      φ.comp ψ = mulIsogeny E' φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne') ∧
      ψ.degree = φ.degree :=
  ⟨φ.dual, φ.dual_comp, φ.comp_dual, φ.degree_dual⟩
end GroundTheory.Arith.Abelian.Isogeny
