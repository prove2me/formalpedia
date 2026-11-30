-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.conj_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:45.458365+00:00
-- url     : https://prove2.me/submissions/6bff7e57-6857-4b05-8aeb-e9fd7d25856e

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_36.hex_28.Thm_GlobalTheory_NormLevelCompare_sq_cases
import Theorems.hex_15.hex_cd.Thm_GlobalTheory_NormLevelCompare_ringHom_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {c : K ≃ₐ[ℚ] K} (hc : c δ = -δ)
    (x : K) : IsCMField.complexConj E (algebraMap K E x) = algebraMap K E (c x) := by
  have h1 : IsCMField.complexConj E (algebraMap K E δ) = algebraMap K E (c δ) := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    rw [IsCMField.complexEmbedding_complexConj, hc, map_neg, map_neg]
    have h : τ (algebraMap K E δ) ^ 2 = -(d : ℂ) := by
      rw [← map_pow, ← map_pow, hK.2.2.2.2]; simp
    rcases sq_cases h with h | h <;> rw [h] <;> simp
  exact RingHom.congr_fun (ringHom_ext hK
    (f := (IsCMField.complexConj E : E →+* E).comp (algebraMap K E))
    (g := (algebraMap K E).comp (c : K →+* K)) h1) x
end GlobalTheory.NormLevelCompare
