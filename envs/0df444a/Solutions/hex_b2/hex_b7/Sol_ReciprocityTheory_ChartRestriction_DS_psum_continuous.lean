-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.psum_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:27:09.963233+00:00
-- url     : https://prove2.me/submissions/7ea325c3-a6c2-46d2-b39b-6249efb8d87f

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_a8.hex_c4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasicA
import Theorems.hex_ea.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_continuous
import Theorems.hex_0e.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_pb_trace_pow_herm
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (j : ℕ) :
    Continuous (fun z : PCoord ε → ℂ => ∑ a, pev z a ^ j) := by
  have h : (fun z : PCoord ε → ℂ => ∑ a, pev z a ^ j) = fun z => ((pmat z) ^ j).trace.re := by
    funext z
    rw [pb_trace_pow_herm (pmat_isHermitian z) j, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      try rfl
  rw [h]
  exact Complex.continuous_re.comp (((pmat_continuous ε).pow j).matrix_trace)
end ReciprocityTheory.ChartRestriction.DS
