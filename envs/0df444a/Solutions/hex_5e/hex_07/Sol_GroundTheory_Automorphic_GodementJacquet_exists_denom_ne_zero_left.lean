-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_denom_ne_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:36:16.507135+00:00
-- url     : https://prove2.me/submissions/7d0e08da-a3d1-4d2b-ac8e-577eb7c1243b

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
import Theorems.hex_d7.hex_fb.Thm_GroundTheory_Automorphic_GodementJacquet_exists_norm_gt_eval_ne_zero
import Theorems.hex_ee.hex_08.Thm_GroundTheory_Automorphic_GodementJacquet_norm_qs
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (R : RatFunc ℂ) :
    ∃ s₁ : ℝ, ∀ s : ℂ, s.re < -s₁ → R.denom.eval (qs F s) ≠ 0 := by
  obtain ⟨B, hB, h⟩ := exists_norm_gt_eval_ne_zero R.denom_ne_zero
  have hq : (1 : ℝ) < LocalField.residueCard F := by exact_mod_cast LocalField.one_lt_residueCard
  refine ⟨Real.logb (LocalField.residueCard F) B, fun s hs => h _ ?_⟩
  rw [norm_qs]
  calc B = (LocalField.residueCard F : ℝ) ^ (Real.logb (LocalField.residueCard F) B) :=
        (Real.rpow_logb (by linarith) hq.ne' hB).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
end GroundTheory.Automorphic.GodementJacquet
