-- Prove2me | solution 1 for GlobalTheory.NfKur.norm_le_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:38.730118+00:00
-- url     : https://prove2.me/submissions/d6f0a717-028c-4d9a-a2d1-513644cb88c9

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
import Theorems.hex_66.hex_63.Thm_GlobalTheory_NfKur_mem_primeAt
import Theorems.hex_97.hex_31.Thm_GlobalTheory_NfKur_l_mem_primeAt
import Theorems.hex_c4.hex_ca.Thm_GlobalTheory_NfKur_exists_denom
import Theorems.hex_1f.hex_60.Thm_GlobalTheory_NfKur_exists_mul_dvd_of_notMem_sq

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
theorem _root_.solution (φ : M →+* ℂ_[l]) (hP : (l : 𝓞 M) ∉ primeAt φ ^ 2) (x : M) (hx : ‖φ x‖ < 1) :
    ‖φ x‖ ≤ ‖(l : ℂ_[l])‖ := by
  obtain ⟨t, n, ht, hn⟩ := exists_denom φ x hx.le
  have hnx : ‖φ (n : M)‖ = ‖φ x‖ := by rw [← hn, map_mul, norm_mul, ht, one_mul]
  obtain ⟨s, hs, hdvd⟩ := exists_mul_dvd_of_notMem_sq _ _ (l_mem_primeAt φ) hP
  obtain ⟨c, hc⟩ := hdvd n ((mem_primeAt φ n).2 (hnx ▸ hx))
  have hs1 := (notMem_primeAt φ s).1 hs
  have h1 : ‖φ (n : M)‖ = ‖(l : ℂ_[l])‖ * ‖φ (c : M)‖ := by
    have := congrArg (fun y : 𝓞 M => ‖φ (y : M)‖) hc
    simp only [map_mul, norm_mul, hs1, one_mul] at this
    rw [this]; simp
  rw [← hnx, h1]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le φ c)
end GlobalTheory.NfKur
