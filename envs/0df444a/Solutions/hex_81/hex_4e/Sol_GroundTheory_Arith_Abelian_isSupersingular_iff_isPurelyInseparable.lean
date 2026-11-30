-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isSupersingular_iff_isPurelyInseparable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:22.141136+00:00
-- url     : https://prove2.me/submissions/5fd23bb4-cf9b-4628-9294-7fda42e6734f

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_92.hex_87.Thm_GroundTheory_Arith_Abelian_isSupersingular_iff_card_ker_mulIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
section Defs
variable {F : Type u} [Field F] [DecidableEq F] (E : WeierstrassCurve F) (p : ℕ)
end Defs
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p] in

private theorem finSepDegree_eq_card_ker' {E' : WeierstrassCurve F} [E'.IsElliptic]
    (φ : Isogeny E E') :
    Field.finSepDegree φ.comap.fieldRange E.toAffine.FunctionField = Nat.card φ.pointHom.ker := by
  have := φ.finiteDimensional
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic φ.comap.fieldRange φ.fixedKer
    E.toAffine.FunctionField
  rw [φ.finSepDegree_fixedKer, one_mul] at hmul
  exact le_antisymm φ.finSepDegree_le_card_ker (hmul ▸ φ.card_ker_le_finSepDegree_fixedKer)
end GroundTheory.Arith.Abelian
end

set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hn : (p : ℤ) ≠ 0) :
    IsSupersingular E p ↔
      IsPurelyInseparable (mulIsogeny E p hn).comap.fieldRange E.toAffine.FunctionField := by
  rw [isPurelyInseparable_iff_finSepDegree_eq_one, finSepDegree_eq_card_ker',
    isSupersingular_iff_card_ker_mulIsogeny]
end GroundTheory.Arith.Abelian
