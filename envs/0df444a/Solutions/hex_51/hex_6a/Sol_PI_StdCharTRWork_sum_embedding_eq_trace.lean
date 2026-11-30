-- Prove2me | solution 1 for PI.StdCharTRWork.sum_embedding_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:41:06.872144+00:00
-- url     : https://prove2.me/submissions/72f990cd-6b8c-4743-ad22-4783e9ba012f

import Mathlib
import Definitions.hex_cc.hex_58.Def_Formalism_PeriodIntegrals_StdCharTR
import Definitions.hex_e2.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInter
import Definitions.hex_60.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_Imports
import Definitions.hex_a5.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInterAlt
import Definitions.hex_f9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IsOpenIntSub
import Definitions.hex_9b.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardCharacterTrace_SumEmbeddingEqTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes InfinitePlace.Completion
open PI PI.StdCharTRWork
variable (F : Type) [Field F] [NumberField F]
namespace PI.StdCharTRWork
theorem _root_.solution [IsTotallyReal F] (y : F) :
    ∑ v : InfinitePlace F, v.embedding y = algebraMap ℚ ℂ (Algebra.trace ℚ F y) := by
  have hreal : ∀ φ : F →+* ℂ, NumberField.ComplexEmbedding.IsReal φ := fun φ =>
    InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal _)
  have e1 : ∀ φ : F →+* ℂ, (InfinitePlace.mk φ).embedding = φ := fun φ =>
    InfinitePlace.embedding_mk_eq_of_isReal (hreal φ)
  let eqv : (F →ₐ[ℚ] ℂ) ≃ InfinitePlace F :=
    { toFun := fun σ => InfinitePlace.mk σ.toRingHom
      invFun := fun w => w.embedding.toRatAlgHom
      left_inv := fun σ => by
        apply AlgHom.ext
        intro x
        simp [e1]
      right_inv := fun w => by simp [InfinitePlace.mk_embedding] }
  rw [trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv eqv _ _ fun σ => by simp [eqv, e1]).symm
end PI.StdCharTRWork
