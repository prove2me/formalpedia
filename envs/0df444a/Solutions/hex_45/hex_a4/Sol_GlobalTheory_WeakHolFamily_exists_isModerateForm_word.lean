-- Prove2me | solution 1 for GlobalTheory.WeakHolFamily.exists_isModerateForm_word
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:37:01.890671+00:00
-- url     : https://prove2.me/submissions/2ff2b9a1-273f-4f68-b2e6-b7cc72770c6c

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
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
theorem solution (l : List (ℝ → GAd σ J)) (hl : ∀ γ ∈ l, IsRealLine σ J γ) (g : GAd σ J) :
    ∃ μ, IsModerateForm σ J μ ∧ ∀ f, SmoothLines σ J f → μ f = l.foldr lineDer f g := by
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend (wordEval l hl g)
  have hv : ∀ f, SmoothLines σ J f → μ f = l.foldr lineDer f g := fun f hf =>
    LinearMap.congr_fun hμ ⟨f, hf⟩
  refine ⟨μ, fun N => ⟨[l], (height σ J g : ℝ) ^ N, by simpa using hl, fun f hf _ hS => ?_⟩, hv⟩
  rw [hv f hf.smooth]
  exact hS l (List.mem_singleton_self _) g
