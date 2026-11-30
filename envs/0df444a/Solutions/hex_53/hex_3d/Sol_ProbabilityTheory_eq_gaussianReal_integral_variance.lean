-- Prove2me | solution 1 for ProbabilityTheory.eq_gaussianReal_integral_variance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:33.225632+00:00
-- url     : https://prove2.me/submissions/131a7e2c-d695-456a-81b2-3415556a540b

import Theorems.hex_fb.hex_32.Thm_ENNReal_div_le_one_of_le
import Theorems.hex_a6.hex_aa.Thm_ENNReal_div_pow
import Theorems.hex_3a.hex_70.Thm_ENNReal_le_one_div_iff
import Theorems.hex_8c.hex_cb.Thm_ENNReal_ofReal_one_div
import Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
import Theorems.hex_6e.hex_37.Thm_ENNReal_rpow_iSup
import Theorems.hex_c2.hex_bb.Thm_ENNReal_sum_geometric_two_le
import Theorems.hex_a1.hex_9f.Thm_ENNReal_toReal_pos_of_one_le
import Theorems.hex_e1.hex_bc.Thm_Metric_IsSeparated_pairwiseDisjoint_closedEBall
import Theorems.hex_c2.hex_4d.Thm_Metric_IsSeparated_pairwiseDisjoint_eball
import Theorems.hex_dc.hex_a4.Thm_Metric_nonempty_closedEBall
import Theorems.hex_4c.hex_c9.Thm_Module_finrank_ne_zero
import Theorems.hex_ea.hex_c8.Thm_Monotone_const_smul_of_nonneg
import Theorems.hex_65.hex_d9.Thm_Monotone_finset_sum
import Theorems.hex_52.hex_07.Thm_closedEBall_add_closedEBall
import Theorems.hex_dd.hex_75.Thm_div_left_injective_u2080__p2m_b04a3545c62b
import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

                                     

open ProbabilityTheory

theorem solution {μ : Measure ℝ} {m : ℝ} {v : ℝ≥0}
    (h : μ = gaussianReal m v) : μ = gaussianReal μ[id] Var[id; μ].toNNReal := by
  simp [h]
