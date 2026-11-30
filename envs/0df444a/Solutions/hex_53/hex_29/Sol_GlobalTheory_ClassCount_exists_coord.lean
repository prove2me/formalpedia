-- Prove2me | solution 1 for GlobalTheory.ClassCount.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:27:12.84114+00:00
-- url     : https://prove2.me/submissions/96d4987b-7d9c-412e-862c-6bf692357289

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_ClassCount_normSq_mulVec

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
theorem _root_.solution {H G : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef) (hG : G.IsHermitian)
    (hdet : G.det ≠ 0) (hmaj : H * G⁻¹ * H = G) :
    ∃ C D : Matrix (Fin r) (Fin r) ℂ, (∀ u, normSq (C *ᵥ u) = hq H u) ∧
      (∀ u, normSq (D *ᵥ u) = hq H u) ∧
      ∀ u w, star (C *ᵥ u) ⬝ᵥ (D *ᵥ w) = star u ⬝ᵥ (G *ᵥ w) := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hH.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hC
  have h1 : Cᴴ * (C * (G⁻¹ * H)) = G := by
    rw [← Matrix.mul_assoc, ← hC, ← Matrix.mul_assoc, hmaj]
  refine ⟨C, C * (G⁻¹ * H), fun u => by rw [normSq_mulVec, ← hC], fun u => ?_, fun u w => ?_⟩
  · rw [normSq_mulVec, conjTranspose_mul, Matrix.mul_assoc, h1, conjTranspose_mul, hG.inv.eq,
      hH.isHermitian.eq, Matrix.mul_assoc, nonsing_inv_mul _ hdet.isUnit, Matrix.mul_one]
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h1]
end GlobalTheory.ClassCount
