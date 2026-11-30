-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.crossOp_position_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:31:53.609205+00:00
-- url     : https://prove2.me/submissions/609907e9-e5ea-42c4-aad2-213822c43a70

import Definitions.hex_16.hex_1e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SltEqZeroOfCompact
import Definitions.hex_2a.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CrossOpSlotBound
import Theorems.hex_1d.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Wp_bound
import Theorems.hex_42.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_slt_big_one_eq_zero
import Theorems.hex_cc.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_slt_crossOp
import Theorems.hex_4a.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_slt_eq_slice
import Theorems.hex_5d.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_slt_inner_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hmono : StrictAnti lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hbig : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h) {k : ℕ} (i : Fin k) {P : Big n k M} (hP : ∀ κ, slice i κ P ∈ Wp ε E V) :
    2 * (h - n + 1) * ‖P‖ ^ 2 ≤ 2 * RCLike.re (inner ℂ (crossOp ε E k i P) P) := by
  have hr : ∀ r, slt i r P ∈ Wp ε E V := by
    intro r
    by_cases hne : IsEmpty (Fin n × Fin n)
    · rw [slt_big_one_eq_zero hne (slt i r P)]
      exact zero_mem _
    · rw [not_isEmpty_iff] at hne
      obtain ⟨p⟩ := hne
      rw [slt_eq_slice i r p]
      exact hP _
  have hn : ‖P‖ ^ 2 = ∑ r, ‖slt i r P‖ ^ 2 := by
    have h1 : (inner ℂ P P : ℂ) = ∑ r, inner ℂ (slt i r P) (slt i r P) := slt_inner_eq_sum i P P
    simp only [inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  have hc : RCLike.re (inner ℂ (crossOp ε E k i P) P) =
      ∑ r, RCLike.re (inner ℂ (crossOp ε E 1 0 (slt i r P)) (slt i r P)) := by
    rw [slt_inner_eq_sum i, map_sum]
    simp only [slt_crossOp]
  rw [hn, hc, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => Wp_bound hE hU hV hmono hh hbig (hr r)
end ReciprocityTheory.ChartRestriction.DS
