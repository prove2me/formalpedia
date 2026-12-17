-- Prove2me | solution 1 for GlobalTheory.LineForm.OmReal.sesq_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:43:51.657884+00:00
-- url     : https://prove2.me/submissions/0eada0b8-5fd6-4f3d-ab39-307765698fd3

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Theorems.hex_86.hex_9e.Thm_GlobalTheory_LineForm_OmReal_coordVec_expand
import Theorems.hex_7e.hex_4a.Thm_GlobalTheory_LineForm_OmReal_sesq_sum_left
import Theorems.hex_d9.hex_2b.Thm_GlobalTheory_LineForm_OmReal_sesq_sum_right
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_36.hex_81.Thm_GlobalTheory_ShFam_IsHodgeFrame_conj
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.OmReal
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
variable {n : ℕ}
namespace GlobalTheory.LineForm.OmReal
theorem _root_.solution {α : V n → V n → ℂ} (hα : IsSesq α) (x y : V n) :
    α x y = ∑ a, ∑ b, α (coordVec a) (coordVec b) * (x a * conj (y b)) := by
  calc α x y = α (∑ a, x a • coordVec a) (∑ b, y b • coordVec b) := by
        rw [← coordVec_expand x, ← coordVec_expand y]
    _ = _ := by
        rw [sesq_sum_left hα]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sesq_sum_right hα, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
end GlobalTheory.LineForm.OmReal
