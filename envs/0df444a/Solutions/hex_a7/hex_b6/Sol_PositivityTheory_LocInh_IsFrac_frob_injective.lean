-- Prove2me | solution 1 for PositivityTheory.LocInh.IsFrac.frob_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:11.989516+00:00
-- url     : https://prove2.me/submissions/f2adf20a-7b81-4a6a-94db-0206dfaad0a7

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace PositivityTheory.LocInh
namespace IsFrac
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {a t : A}
    (hf : IsFrac f a t) (hi : Function.Injective f) {F : B →+* B} {g : A →+* A}
    (hF : ∀ x, F (f x) = f (g x)) (hg : Function.Injective g) : Function.Injective F := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, n, y, h⟩ := hf.2.2 x
  have h1 := congrArg F h
  rw [map_mul, hx, mul_zero, hF] at h1
  have hy : y = 0 := hg (hi (by rw [← h1, map_zero, map_zero]))
  rw [hy, map_zero] at h
  exact ((hf.1.pow m).mul (hf.2.1.pow n)).mul_right_eq_zero.1 h
end IsFrac
end PositivityTheory.LocInh
