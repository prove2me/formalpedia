-- Prove2me | solution 2 for GlobalTheory.IntFormsRank.exists_den_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:31:24.484259+00:00
-- url     : https://prove2.me/submissions/fecf63d1-6936-4b58-98d0-a6f8f38086df

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_be.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroSmulMemSpan
import Definitions.hex_77.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormsSpanInvariant
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IntFormsRank
variable {LL : Type} [Field LL] [NumberField LL] {n : ℕ}
theorem _root_.solution (T : Set (Fin n → LL)) (x : Fin n → LL) (hx : x ∈ Submodule.span LL T) :
    ∃ d : 𝓞 LL, d ≠ 0 ∧ d • x ∈ Submodule.span (𝓞 LL) T := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨d1, hd1, h1⟩ := hy
    obtain ⟨d2, hd2, h2⟩ := hz
    refine ⟨d1 * d2, mul_ne_zero hd1 hd2, ?_⟩
    rw [smul_add]
    apply Submodule.add_mem
    · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ h1
    · rw [mul_smul]; exact Submodule.smul_mem _ _ h2
  | smul a y _ hy =>
    obtain ⟨d, hd, h⟩ := hy
    obtain ⟨⟨u, w⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 LL)) a
    refine ⟨(w : 𝓞 LL) * d, mul_ne_zero (nonZeroDivisors.coe_ne_zero w) hd, ?_⟩
    have : ((w : 𝓞 LL) * d) • (a • y) = u • (d • y) := by
      rw [← algebraMap_smul LL ((w : 𝓞 LL) * d), ← algebraMap_smul LL u, ← algebraMap_smul LL d,
        smul_smul, smul_smul, map_mul]
      congr 1
      simp only at hz
      rw [← hz]; ring
    rw [this]; exact Submodule.smul_mem _ _ h
