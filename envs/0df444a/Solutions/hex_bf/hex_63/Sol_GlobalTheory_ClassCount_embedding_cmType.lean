-- Prove2me | solution 1 for GlobalTheory.ClassCount.embedding_cmType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:49.181397+00:00
-- url     : https://prove2.me/submissions/4b131d7d-c778-45a1-8b23-d443c306a2e6

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
namespace GlobalTheory.ClassCount
theorem _root_.solution (τ : K →+* ℂ) : (∃ w : InfinitePlace K, w.embedding = τ) ↔
    ¬ ∃ w : InfinitePlace K, w.embedding = ComplexEmbedding.conjugate τ := by
  constructor
  · rintro ⟨w, rfl⟩ ⟨w', hw'⟩
    have h1 : w' = w := by
      rw [← w'.mk_embedding, hw', InfinitePlace.mk_conjugate_eq, w.mk_embedding]
    subst h1
    exact IsTotallyComplex.complexEmbedding_not_isReal w'.embedding
      (ComplexEmbedding.isReal_iff.2 hw'.symm)
  · intro h
    rcases InfinitePlace.embedding_mk_eq τ with h1 | h1
    · exact ⟨_, h1⟩
    · exact absurd ⟨_, h1⟩ h
end GlobalTheory.ClassCount
