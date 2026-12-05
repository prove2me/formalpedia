-- Prove2me | solution 1 for GlobalTheory.WeakHolFamily.bdd_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:14:07.585923+00:00
-- url     : https://prove2.me/submissions/465028cd-51e6-474c-8d29-15013a590279

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Theorems.hex_8e.hex_d6.Thm_GlobalTheory_WeakHolFamily_pairCLM_apply
import Theorems.hex_cb.hex_73.Thm_GlobalTheory_WeakHolFamily_pairCLM_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution {ι : Type} (x : ι → ℕ → ℂ) (hx : ∀ i, ∃ M, ∀ n, ‖x i n‖ ≤ M)
    (h : ∀ a : lp (fun _ : ℕ => ℂ) 1, ∃ K, ∀ i, ‖∑' n, a n * x i n‖ ≤ K) : ∃ M, ∀ i n, ‖x i n‖ ≤ M := by
  choose M hM using hx
  have hT : ∀ a, ∃ K, ∀ i, ‖pairCLM (hM i) a‖ ≤ K := fun a => by
    obtain ⟨K, hK⟩ := h a
    exact ⟨K, fun i => by rw [pairCLM_apply]; exact hK i⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hT
  refine ⟨C, fun i n => ?_⟩
  have h1 : ‖lp.single (E := fun _ : ℕ => ℂ) 1 n 1‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ => ℂ) (p := 1) (by norm_num) n (1 : ℂ), norm_one]
  have h2 := (pairCLM (hM i)).le_opNorm (lp.single (E := fun _ : ℕ => ℂ) 1 n 1)
  rw [pairCLM_single, h1, mul_one] at h2
  exact h2.trans (hC i)
