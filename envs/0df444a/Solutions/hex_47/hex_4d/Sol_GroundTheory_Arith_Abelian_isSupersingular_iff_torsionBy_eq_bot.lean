-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.isSupersingular_iff_torsionBy_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:13.994132+00:00
-- url     : https://prove2.me/submissions/88eb1402-0729-4881-917e-86cd8dd98692

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [IsAlgClosed F] [E.IsElliptic] hp [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    IsSupersingular E p ↔ AddSubgroup.torsionBy E.toAffine.Point (p : ℤ) = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro P hP
    exact (AddSubgroup.mem_bot).mpr (h P ((mem_torsionBy_natCast_iff E p P).mp hP))
  · intro h P hP
    have : P ∈ AddSubgroup.torsionBy E.toAffine.Point (p : ℤ) := (mem_torsionBy_natCast_iff E p P).mpr hP
    rw [h] at this
    exact (AddSubgroup.mem_bot).mp this
end GroundTheory.Arith.Abelian
