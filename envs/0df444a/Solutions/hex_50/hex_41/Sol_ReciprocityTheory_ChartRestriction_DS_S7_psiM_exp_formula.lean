-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.psiM_exp_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:14:05.517605+00:00
-- url     : https://prove2.me/submissions/7138935b-5af3-4519-aec9-a62124eff245

import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_0c.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMExpFormula
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_S7_inv_conj_exp
import Theorems.hex_57.hex_6c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_op_one__4c551cc26830
import Theorems.hex_11.hex_47.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_toMK_one__42e93fcaad20
import Theorems.hex_b3.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psM_exp_neg
import Theorems.hex_83.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_kexp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution {Λ : Fin n → ℝ} (T : KType ε Λ) (μ : Fin n → ℤ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : inP ε X) :
    PsiM T μ (NormedSpace.exp X) =
      ((Module.finrank ℂ T.V : ℂ) / ((muK ε Set.univ).toReal : ℂ)) •
        ∫ k, PhiM μ (toMK k⁻¹ * NormedSpace.exp X * toMK k)⁻¹ • (T.op k * projW T * T.op k⁻¹) ∂(muK ε) := by
  have h1 := psiM_kexp T μ 1 hX
  rw [toMK_one', op_one', Matrix.one_mul, one_mul] at h1
  rw [h1, ← psM_exp_neg T μ hX]
  simp_rw [inv_conj_exp]
  rfl
end ReciprocityTheory.ChartRestriction.DS.S7
