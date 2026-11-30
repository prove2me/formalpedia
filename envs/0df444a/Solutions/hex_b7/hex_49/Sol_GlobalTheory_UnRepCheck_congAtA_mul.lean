-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.congAtA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:26.857195+00:00
-- url     : https://prove2.me/submissions/9c1f538c-f35d-4481-ba8e-17773b7540bc

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution {n N D : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} {k k' : Matrix (Fin n) (Fin n) (RA F E)}
    (h : CongAtA F L N D k) (h' : CongAtA F L N D k') : CongAtA F L N D (k * k') := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  refine ⟨t * t', Nat.Coprime.mul_left ht ht', fun z hz => ?_⟩
  obtain ⟨w', hw', e'⟩ := h' z hz
  obtain ⟨w, hw, e⟩ := h z hz
  obtain ⟨u, hu, eu⟩ := h w' hw'
  refine ⟨D • u + t • w' + t' • w, add_mem (add_mem (nsmul_mem hu _) (nsmul_mem hw' _)) (nsmul_mem hw _), ?_⟩
  have e2 : t' • (k *ᵥ (k' *ᵥ z) - k *ᵥ z) = D • (k *ᵥ w') := by
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul, e', Matrix.mulVec_smul]
  rw [← Matrix.mulVec_mulVec]
  linear_combination (exp := 1) t • e2 + t' • e + D • eu
end GlobalTheory.UnRepCheck
