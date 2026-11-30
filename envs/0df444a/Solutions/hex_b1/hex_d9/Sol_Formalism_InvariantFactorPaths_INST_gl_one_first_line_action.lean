-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.gl_one_first_line_action
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T09:09:47.7979+00:00
-- url     : https://prove2.me/submissions/08be29bb-bc0e-43e8-b528-e77c6970170d

import Definitions.hex_05.hex_55.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SpreadSquare
import Definitions.hex_be.hex_ea.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_FischerAdjointnessHolds
import Definitions.hex_67.hex_1a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowdivLemmas
import Definitions.hex_35.hex_56.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_GlFirstLineDividedPowers
import Theorems.hex_2c.hex_59.Thm_Formalism_InvariantFactorPaths_INST_rgl_swp_X
import Theorems.hex_96.hex_44.Thm_Formalism_InvariantFactorPaths_INST_rgl_swp_C
import Theorems.hex_40.hex_d2.Thm_Formalism_InvariantFactorPaths_INST_rgl_rowDiv_mul
import Theorems.hex_5e.hex_0b.Thm_Formalism_InvariantFactorPaths_INST_rgl_rowDiv_C_succ
import Theorems.hex_64.hex_9b.Thm_Formalism_InvariantFactorPaths_INST_rgl_rowDiv_X_zero
import Theorems.hex_73.hex_70.Thm_Formalism_InvariantFactorPaths_INST_rgl_rowDiv_X_one
import Theorems.hex_40.hex_ca.Thm_Formalism_InvariantFactorPaths_INST_rgl_rowDiv_zero
import Theorems.hex_38.hex_e1.Thm_Formalism_InvariantFactorPaths_INST_rgl_E
import Theorems.hex_07.hex_22.Thm_Formalism_InvariantFactorPaths_INST_rgl_glAct_X
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_8d.hex_9c.Thm_Formalism_GM_M_FB_glAct_mul
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_ee.hex_fa.Thm_P2M_Formalism_InvariantFactorPaths_PW_glAct_C__ff1861139e62
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST
open Formalism.GradedWeylDivisibility Formalism.GM.M Formalism.GM.DimensionMonotonicity Formalism.InvariantFactorPaths.PW
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
namespace Formalism.InvariantFactorPaths.INST
theorem _root_.solution : RowGlOne := by
  intro p _ r n ν a b f
  rw [rgl_E]
  induction f using MvPolynomial.induction_on with
  | C c => rw [rgl_rowDiv_C_succ, rgl_swp_C, glAct_C', map_zero]
  | add f g hf hg => rw [rowDiv_add, map_add, map_add, map_add, hf, hg]
  | mul_X f v hf =>
    obtain ⟨c, s⟩ := v
    have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [rgl_rowDiv_mul, h1, Finset.sum_pair (by decide), rgl_rowDiv_zero, rgl_rowDiv_X_zero, rgl_rowDiv_X_one,
      map_add, map_mul, map_mul, map_mul, hf, Formalism.GM.M.FB.glAct_mul, rgl_swp_X, rgl_glAct_X]
    split_ifs <;> simp [rgl_swp_X, mul_comm]
end Formalism.InvariantFactorPaths.INST
