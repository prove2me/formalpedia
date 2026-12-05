-- Prove2me | solution 1 for GlobalTheory.UAut.dop_sum_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:41:47.542972+00:00
-- url     : https://prove2.me/submissions/040048c6-26ae-4a1f-828d-925c24c7aeae

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Theorems.hex_07.hex_e6.Thm_GlobalTheory_UAut_dop_add_comb
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_UAut_dop_zero_comb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution {ι : Type} (s : Finset ι) (z : ι → List (ℝ → GAd σ J) →₀ ℂ) (f : GAd σ J → ℂ) :
    dop (∑ i ∈ s, z i) f = ∑ i ∈ s, dop (z i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dop_zero_comb]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dop_add_comb, ih]
