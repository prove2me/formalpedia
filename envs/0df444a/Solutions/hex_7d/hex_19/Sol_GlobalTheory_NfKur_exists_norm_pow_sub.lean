-- Prove2me | solution 1 for GlobalTheory.NfKur.exists_norm_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:31.023577+00:00
-- url     : https://prove2.me/submissions/70ca1fff-8502-43b7-92e6-8929d12ac64c

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
import Theorems.hex_66.hex_63.Thm_GlobalTheory_NfKur_mem_primeAt
import Theorems.hex_97.hex_31.Thm_GlobalTheory_NfKur_l_mem_primeAt
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_NfKur_primeAt_ne_bot
import Theorems.hex_c4.hex_ca.Thm_GlobalTheory_NfKur_exists_denom
import Theorems.hex_9f.hex_9e.Thm_GlobalTheory_NfKur_exists_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM NumberField
noncomputable section
open GlobalTheory GlobalTheory.NfKur
variable {M : Type} [Field M] [NumberField M] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.NfKur
theorem _root_.solution (φ : M →+* ℂ_[l]) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : M, ‖φ x‖ ≤ 1 → ‖φ x ^ (l ^ N) - φ x‖ < 1 := by
  obtain ⟨N, hN, h⟩ := exists_pow_mem (primeAt φ) (primeAt_ne_bot φ) (l_mem_primeAt φ)
  refine ⟨N, hN, fun x hx => ?_⟩
  obtain ⟨s, n, hs, hn⟩ := exists_denom φ x hx
  have h1 := (mem_primeAt φ _).1 (h s n ((notMem_primeAt φ s).2 hs))
  have hq : l ^ N ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hn' : φ (n : M) = φ (s : M) * φ x := by rw [← hn, map_mul]
  have h2 : φ ((n ^ (l ^ N) - s ^ (l ^ N - 1) * n : 𝓞 M) : M)
      = φ (s : M) ^ (l ^ N) * (φ x ^ (l ^ N) - φ x) := by
    have h3 : φ ((n ^ (l ^ N) - s ^ (l ^ N - 1) * n : 𝓞 M) : M)
        = φ (n : M) ^ (l ^ N) - φ (s : M) ^ (l ^ N - 1) * φ (n : M) := by simp
    rw [h3, hn', ← mul_assoc, pow_sub_one_mul hq, mul_pow, mul_sub]
  rwa [h2, norm_mul, norm_pow, hs, one_pow, one_mul] at h1
end GlobalTheory.NfKur
