-- Prove2me | solution 1 for GlobalTheory.EquivHomIrr.intertwining_eq_zero_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:41.798158+00:00
-- url     : https://prove2.me/submissions/9ba72ab3-1d1b-4064-9da5-cd0b96ecfdec

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EquivariantHomMultiplicityFreeIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.EquivHomIrr
namespace GlobalTheory.EquivHomIrr
theorem _root_.solution {G V A : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ G V) (α : Representation ℂ G A)
    (hρ : ρ.IsIrreducible) (hα : α.IsIrreducible) (hne : IsEmpty (ρ.Equiv α))
    (f : ρ.IntertwiningMap α) : f = 0 := by
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with h | h
  · exact (hne.false (f.ofBijective h)).elim
  · exact h
end GlobalTheory.EquivHomIrr
