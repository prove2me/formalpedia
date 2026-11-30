-- Prove2me | solution 1 for ReciprocityTheory.EigenFramesTheory.eig_norm_det_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:07:49.085818+00:00
-- url     : https://prove2.me/submissions/87d58e0f-2c1c-45c4-88c2-9861ba6e6cbc

import Mathlib
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open ReciprocityTheory ReciprocityTheory.EigenFramesTheory
namespace ReciprocityTheory.EigenFramesTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ_[p]) (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hM _ _)
end ReciprocityTheory.EigenFramesTheory
