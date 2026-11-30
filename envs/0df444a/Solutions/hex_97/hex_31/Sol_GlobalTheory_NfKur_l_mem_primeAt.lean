-- Prove2me | solution 1 for GlobalTheory.NfKur.l_mem_primeAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:39:11.423639+00:00
-- url     : https://prove2.me/submissions/4421282b-a9d3-4e88-95d4-9bdab546d700

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
import Theorems.hex_66.hex_63.Thm_GlobalTheory_NfKur_mem_primeAt
import Theorems.hex_f6.hex_3c.Thm_GlobalTheory_NfKur_norm_l
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_NfKur_norm_l_lt_one
import Theorems.hex_b4.hex_5f.Thm_GlobalTheory_SubKur_norm_l_lt_one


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
theorem _root_.solution (φ : M →+* ℂ_[l]) : (l : 𝓞 M) ∈ primeAt φ := by
  rw [mem_primeAt, norm_l]; exact norm_l_lt_one
end GlobalTheory.NfKur
