-- Prove2me | solution 1 for GlobalTheory.T.automorphicForm_GL_uniform_moderate_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:49:42.57151+00:00
-- url     : https://prove2.me/submissions/c10b09c5-b201-452d-9d2f-eff94e8c1b20

import Mathlib
import Definitions.hex_8c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLUniformModerateGrowth
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_d2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLUniformModerateGrowthStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_79.hex_f7.Thm_GlobalTheory_AutGrowth_uniform_growth_of_autForm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsAutForm φ → ∃ N : ℕ, ∀ l : List (Lie E a), ∃ C : ℝ, ∀ y, ‖((l.map (lie E a)).prod φ).1 (infGL E a y)‖ ≤ C * height y ^ N := by
  first | exact @GlobalTheory.AutGrowth.uniform_growth_of_autForm | exact GlobalTheory.AutGrowth.uniform_growth_of_autForm | (intros; apply GlobalTheory.AutGrowth.uniform_growth_of_autForm <;> assumption)
end _root_.GlobalTheory.T
