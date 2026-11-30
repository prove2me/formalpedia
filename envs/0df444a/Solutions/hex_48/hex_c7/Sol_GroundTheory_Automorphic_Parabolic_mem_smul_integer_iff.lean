-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.mem_smul_integer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:32:17.804138+00:00
-- url     : https://prove2.me/submissions/75bdc837-4be5-4dc0-8caa-aef8fcaba813

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (d : ℤ) (x : F) :
    (x ∈ 𝒪[F] ∧ (GLnLocal.uniformizer F : F) ^ (-d) * x ∈ 𝒪[F]) ↔
      x ∈ ((GLnLocal.uniformizer F : F) ^ d.toNat) • (𝒪[F] : Set F) := by
  have hϖ : (GLnLocal.uniformizer F : F) ≠ 0 := Cartan.uniformizer_ne_zero F
  rw [Set.mem_smul_set]
  rcases le_or_gt 0 d with hd | hd
  · have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd
    constructor
    · rintro ⟨-, h⟩
      refine ⟨_, h, ?_⟩
      rw [smul_eq_mul, ← mul_assoc, ← zpow_natCast, hdn, ← zpow_add₀ hϖ, add_neg_cancel,
        zpow_zero, one_mul]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mul_mem (pow_mem (GLnLocal.uniformizer F).2 _) hy, ?_⟩
      rw [smul_eq_mul, ← mul_assoc, ← zpow_natCast, hdn, ← zpow_add₀ hϖ, neg_add_cancel,
        zpow_zero, one_mul]
      exact hy
  · have hdn : d.toNat = 0 := Int.toNat_of_nonpos hd.le
    rw [hdn, pow_zero]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨x, h, one_smul _ _⟩
    · rintro ⟨y, hy, rfl⟩
      rw [one_smul]
      refine ⟨hy, ?_⟩
      have : (GLnLocal.uniformizer F : F) ^ (-d) = (GLnLocal.uniformizer F : F) ^ (-d).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]
      exact mul_mem (pow_mem (GLnLocal.uniformizer F).2 _) hy
end GroundTheory.Automorphic.Parabolic
