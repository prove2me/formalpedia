-- Prove2me | solution 1 for GlobalTheory.one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:00.951826+00:00
-- url     : https://prove2.me/submissions/78b84917-2b76-4711-9df5-b9106ddc8c23

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdeal
import Theorems.hex_aa.hex_a4.Thm_GlobalTheory_mul_pow_le_one_of_forall_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Pointwise
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (I J : Submodule (𝓞 K) K) (hI : I.FG) (hJ : J.FG)
      (i : ℕ), I ≠ ⊥ → J ≠ ⊥ → (∀ y ∈ I, ∀ b ∈ J, IsIntegral ℤ (b ^ i * y)) →
      1 ≤ FractionalIdeal.absNorm
          (⟨I, FractionalIdeal.isFractional_of_fg hI⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
        FractionalIdeal.absNorm
          (⟨J, FractionalIdeal.isFractional_of_fg hJ⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ i := by
  intro K _ _ I J hI hJ i hI0 hJ0 h
  set A : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := ⟨I, FractionalIdeal.isFractional_of_fg hI⟩ with hAdef
  set B : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := ⟨J, FractionalIdeal.isFractional_of_fg hJ⟩ with hBdef
  have hA : A ≠ 0 := by
    intro h0
    apply hI0
    have := congrArg (fun F : FractionalIdeal (nonZeroDivisors (𝓞 K)) K => (F : Submodule (𝓞 K) K)) h0
    simpa [hAdef] using this
  have hB : B ≠ 0 := by
    intro h0
    apply hJ0
    have := congrArg (fun F : FractionalIdeal (nonZeroDivisors (𝓞 K)) K => (F : Submodule (𝓞 K) K)) h0
    simpa [hBdef] using this
  have hle : A * B ^ i ≤ 1 := by
    rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, FractionalIdeal.coe_pow,
      FractionalIdeal.coe_one]
    exact mul_pow_le_one_of_forall_isIntegral I J i h
  obtain ⟨Q, hQ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hne : A * B ^ i ≠ 0 := mul_ne_zero hA (pow_ne_zero _ hB)
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    apply hne
    rw [← hQ, FractionalIdeal.coeIdeal_bot]
  rw [← map_pow, ← map_mul, ← hQ, FractionalIdeal.coeIdeal_absNorm]
  have : Ideal.absNorm Q ≠ 0 := fun h0 => hQ0 (Ideal.absNorm_eq_zero_iff.mp h0)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
end GlobalTheory
