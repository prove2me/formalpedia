-- Prove2me | solution 1 for GlobalTheory.ClassCount.finrank_le_sum_hq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:59.841672+00:00
-- url     : https://prove2.me/submissions/b3de33af-78f8-4945-bf48-d806a9edfa94

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_ed.hex_dd.Thm_GlobalTheory_ClassCount_hq_embVec_pos
import Theorems.hex_3c.hex_1a.Thm_GlobalTheory_ClassCount_sum_log_hq_nonneg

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
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
namespace GlobalTheory.ClassCount
theorem _root_.solution {H : (K →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} (hH : ∀ σ, (H σ).PosDef)
    {L : Submodule (𝓞 K) (Fin r → K)} (hss : IsSemistableZero H L) {v : Fin r → K} (hv : v ∈ L)
    (hv0 : v ≠ 0) : (finrank ℚ K : ℝ) ≤ ∑ σ : K →+* ℂ, hq (H σ) (embVec σ v) := by
  have h1 := sum_log_hq_nonneg hss hv hv0
  have h2 : ∑ σ : K →+* ℂ, Real.log (hq (H σ) (embVec σ v)) ≤
      ∑ σ : K →+* ℂ, (hq (H σ) (embVec σ v) - 1) :=
    Finset.sum_le_sum fun σ _ => Real.log_le_sub_one_of_pos (hq_embVec_pos (hH σ) σ hv0)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card K ℂ,
    nsmul_eq_mul] at h2
  linarith
end GlobalTheory.ClassCount
