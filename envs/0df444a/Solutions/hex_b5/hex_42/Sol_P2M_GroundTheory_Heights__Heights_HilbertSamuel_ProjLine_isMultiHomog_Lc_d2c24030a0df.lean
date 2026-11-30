-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_Lc_d2c24030a0df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:50.881068+00:00
-- url     : https://prove2.me/submissions/45037b7f-5c3f-4c98-bf04-64ad67925e68

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
import Theorems.hex_f3.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_zero_bc4cf8f58431
import Theorems.hex_65.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_one_03621f6d15b5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_a6.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhAdd_fc467322316c
import Theorems.hex_5e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhMul_fa685b51c398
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
theorem _root_.solution (j : Fin 2) : IsMultiHomog (Lc j) (fun _ : Unit => 2) := by
  have h1 : ∀ i : Fin 2, IsMultiHomog (X ⟨(), i⟩ : MRing (GlobalTheory (Fin 2))) (fun _ : Unit => 1) := by
    intro i
    convert isMultiHomog_X (ι := GlobalTheory (Fin 2)) ⟨(), i⟩ using 1
    funext k
    simp
  have h2 : ∀ i i' : Fin 2, IsMultiHomog (X ⟨(), i⟩ * X ⟨(), i'⟩ : MRing (GlobalTheory (Fin 2))) (fun _ : Unit => 2) := by
    intro i i'
    convert mhMul (h1 i) (h1 i') using 1
    funext k
    simp
  match j with
  | 0 => rw [Lc_zero]; exact h2 0 1
  | 1 => rw [Lc_one, pow_two, pow_two]; exact mhAdd (h2 0 0) (h2 1 1)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
