-- Prove2me | solution 2 for GlobalTheory.T.separate_points_smooth_finite_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:07:41.631793+00:00
-- url     : https://prove2.me/submissions/0eda00dd-af06-470d-8d61-738f0461c5b2

import Mathlib
import Definitions.hex_68.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatePointsSmoothFiniteSpan
import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_f2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatePointsSmoothFiniteSpanStatement
import Theorems.hex_6b.hex_16.Thm_GlobalTheory_FinSep_exists_finDim_separating


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ Kc : Subgroup (GAd σ J), IsCompact (Kc : Set (GAd σ J)) → ∀ x ∈ Kc, ∀ y ∈ Kc, projFin σ J x ≠ projFin σ J y →
      ∃ V : Submodule ℂ (GAd σ J → ℂ), FiniteDimensional ℂ V ∧
        (∀ w ∈ V, Continuous w ∧ GlobalTheory.UAut.IsSm σ J w ∧
          (∃ U : Subgroup (GAd σ J), IsOpen (U : Set (GAd σ J)) ∧ ∀ u ∈ U, u ∈ finPts σ J → ∀ g, w (g * u) = w g) ∧
          ∀ k ∈ Kc, (fun g => w (k * g)) ∈ V ∧ (fun g => w (g * k)) ∈ V) ∧ ∃ f ∈ V, f x ≠ f y := by
  first | exact @GlobalTheory.FinSep.exists_finDim_separating | exact GlobalTheory.FinSep.exists_finDim_separating | (intros; apply GlobalTheory.FinSep.exists_finDim_separating <;> assumption)
end _root_.GlobalTheory.T
