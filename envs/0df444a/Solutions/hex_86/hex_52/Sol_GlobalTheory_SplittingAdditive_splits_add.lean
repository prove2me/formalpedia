-- Prove2me | solution 1 for GlobalTheory.SplittingAdditive.splits_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:21.087751+00:00
-- url     : https://prove2.me/submissions/815536ed-522c-4f53-8fd1-c6453182eac3

import Mathlib
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplittingAdditive
open BigOperators
namespace GlobalTheory.SplittingAdditive
theorem _root_.solution {G : Type} [Mul G] (A : Subalgebra ℂ (G → ℂ)) {p q : G → ℂ}
    (hp : Splits A p) (hq : Splits A q) : Splits A (p + q) := by
  obtain ⟨m, a, b, hab, h⟩ := hp
  obtain ⟨n, c, d, hcd, h'⟩ := hq
  refine ⟨m + n, Fin.append a c, Fin.append b d, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hab j
    · simpa using hcd j
  · intro x k
    rw [Fin.sum_univ_add]
    simp [h, h']
end GlobalTheory.SplittingAdditive
