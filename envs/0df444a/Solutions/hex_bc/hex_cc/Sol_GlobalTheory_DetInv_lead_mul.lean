-- Prove2me | solution 1 for GlobalTheory.DetInv.lead_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:25.86956+00:00
-- url     : https://prove2.me/submissions/24782cf8-e669-4f95-9d6c-db1acf070f31

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_13.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantElementProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution {R C : Type} [CommRing R] [Field C] (f : R →+* C) (ξ r r' : R) (n n' : ℕ)
    (c c' : C) (h : Lead f ξ r n c) (h' : Lead f ξ r' n' c') :
    Lead f ξ (r * r') (n + n') (c * c') := by
  obtain ⟨s, t, hs, hr, ht⟩ := h
  obtain ⟨s', t', hs', hr', ht'⟩ := h'
  refine ⟨s * s', t * t', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hs hs'
  · calc s * s' * (r * r') = (s * r) * (s' * r') := by ring
      _ = ξ ^ (n + n') * (t * t') := by rw [hr, hr', pow_add]; ring
  · rw [map_mul, map_mul, ht, ht']; ring
end GlobalTheory.DetInv
