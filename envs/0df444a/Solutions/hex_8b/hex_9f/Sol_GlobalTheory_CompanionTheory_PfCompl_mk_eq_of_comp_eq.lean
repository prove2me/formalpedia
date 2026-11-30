-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PfCompl.mk_eq_of_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:39.336826+00:00
-- url     : https://prove2.me/submissions/4798502b-aebb-4079-a202-2e6e8f38a6a5

import Mathlib
import Definitions.hex_e9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueCompEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PfCompl
open Ideal
variable {B T T₁ : Type*} [CommRing B] [CommRing T] [CommRing T₁]
namespace GlobalTheory.CompanionTheory.PfCompl
theorem _root_.solution (π : B) (g : B →+* T) (x : B →+* T₁) (ψ : T →+* T₁)
    (hψ : ψ.comp g = x) (M : ℕ) (y : T) (b : B) (hy : y - g b ∈ span {g π ^ M}) :
    Ideal.Quotient.mk ((span {x π}) ^ M) (ψ y) = Ideal.Quotient.mk _ (x b) := by
  have hb : x b = ψ (g b) := (DFunLike.congr_fun hψ b).symm
  have hπ : ψ (g π) = x π := DFunLike.congr_fun hψ π
  rw [Ideal.Quotient.eq, hb, ← map_sub]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hy
  rw [← ht, map_mul, map_pow, hπ]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) M)
end GlobalTheory.CompanionTheory.PfCompl
