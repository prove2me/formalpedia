-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_algebraicIndependent_ratios_0e038f2a6c3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:30.432354+00:00
-- url     : https://prove2.me/submissions/cdfb6fc3-3a9b-4074-b167-f433d528d24e

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
import Theorems.hex_38.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_aeval_div_eq_zero_of_generic_99848f48e3aa
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
theorem _root_.solution {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) :
    AlgebraicIndependent ℚ (fun k : {k // k ≠ a} => l k.1 / l a) := by
  classical
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro G hG
  have hG' : aeval (fun k => l k / l a) (rename Subtype.val G) = 0 := by
    rw [aeval_rename]; exact hG
  refine MvPolynomial.funext fun z => ?_
  let y : Fin (D + 1) → ℚ := fun k => if h : k = a then 1 else z ⟨k, h⟩
  have hy : y a = 1 := by simp [y]
  have h1 := aeval_div_eq_zero_of_generic hgen a hG' ℚ y (by rw [hy]; exact one_ne_zero)
  rw [aeval_rename] at h1
  have hyz : ((fun k => y k / y a) ∘ Subtype.val) = z := by
    funext k; simp [y, hy, k.2]
  rw [hyz] at h1
  rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval]
  exact h1
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
