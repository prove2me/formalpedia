-- Prove2me | solution 1 for GlobalTheory.IntegralNormBound.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:49.336199+00:00
-- url     : https://prove2.me/submissions/180a63f7-a5cd-45bb-b2a0-c5ce29bad9f2

import Mathlib
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Theorems.hex_70.hex_d7.Thm_GlobalTheory_IntegralNormBound_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormBound
namespace GlobalTheory.IntegralNormBound
theorem _root_.solution : ∀ {k A : Type} [inst : Field k] [inst_1 : CommRing A] [inst_2 : Algebra k A] {Q : Ideal A} {π : A}, π ∈ Q → (∀ (c : A), ∃ (a : k), c - (Algebra.algebraMap k A : k → A) a ∈ Q) → (∀ (m : ℕ), Q ^ m ≤ Ideal.span {π ^ m} ⊔ Q ^ (m + (1 : ℕ))) → ∀ (m : ℕ) (u : A), ∃ (p : Polynomial k), u - (Polynomial.aeval π : Polynomial k → A) p ∈ Q ^ m :=
  fun hπ hres hfil => main hπ hres hfil
end GlobalTheory.IntegralNormBound
