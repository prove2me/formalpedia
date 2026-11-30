-- Prove2me | solution 1 for GlobalTheory.DedekindCodim.rank_quot_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:20.004248+00:00
-- url     : https://prove2.me/submissions/4c709681-5992-4106-b463-057e2719ad64

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
import Theorems.hex_6c.hex_8a.Thm_GlobalTheory_DedekindCodim_rank_quot_mul_maximal
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_DedekindCodim_rank_quot_top
import Theorems.hex_32.hex_63.Thm_GlobalTheory_DedekindCodim_maximal_of_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodim
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
namespace GlobalTheory.DedekindCodim
theorem _root_.solution (J : Ideal A) (hJ : J ≠ ⊥) : ∀ I : Ideal A, I ≠ ⊥ →
    Module.rank k (A ⧸ (I * J)) = Module.rank k (A ⧸ I) + Module.rank k (A ⧸ J) := by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hJ
  | h₂ x hx =>
    intro I _
    rw [Ideal.isUnit_iff.1 hx, rank_quot_top, Ideal.mul_top, add_zero]
  | h₃ a p ha hp ih =>
    intro I hI
    obtain ⟨_, hpm⟩ := maximal_of_prime hp
    have hIa : I * a ≠ ⊥ := mul_ne_zero (show I ≠ 0 from hI) ha
    rw [show I * (p * a) = (I * a) * p by ring, rank_quot_mul_maximal _ p hIa hpm, ih ha I hI,
      mul_comm p a, rank_quot_mul_maximal a p ha hpm, add_assoc]
end GlobalTheory.DedekindCodim
