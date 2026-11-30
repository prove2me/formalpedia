-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.RB.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:12.525765+00:00
-- url     : https://prove2.me/submissions/fa786566-cdc8-415b-9084-c740bd6f77ef

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_ReducedBases_LatticeReduction
import Definitions.hex_90.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IndepOfFlag
import Theorems.hex_e8.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_mem_V_of_lt
import Theorems.hex_35.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_comb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section phi
variable {d : ℕ} (u : Fin d → E) (k : Fin d)
private lemma exists_coeffs_of_mem_V {d : ℕ} (u : Fin d → E) {n : ℕ} {x : E} (hx : x ∈ V u n) :
    ∃ c : Fin d → ℝ, (∀ l : Fin d, n ≤ l.val → c l = 0) ∧ x = ∑ l, c l • u l := by
  rw [V, Finsupp.mem_span_image_iff_linearCombination] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨c, fun l hl => ?_, ?_⟩
  · by_contra h
    have := (Finsupp.mem_supported ℝ c).1 hc (Finsupp.mem_support_iff.2 h)
    exact absurd this (not_lt.2 hl)
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    intro i
    exact zero_smul _ _
end phi
end ReciprocityTheory.ChartRestriction.G.H1.RB
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} (u : Fin d → E) (k : Fin d)
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
theorem _root_.solution (hu : LinearIndependent ℝ u) {x : E} (hx : x ∈ V u (k.val + 1)) :
    x - phi u k x • u k ∈ V u k.val := by
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_mem_V u hx
  rw [phi_comb u k hu c (fun l hl => hc l (Fin.lt_iff_val_lt_val.1 hl))]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
  refine _root_.sum_mem fun l hl => ?_
  have hlk : l ≠ k := Finset.ne_of_mem_erase hl
  rcases lt_or_gt_of_ne hlk with h1 | h1
  · exact Submodule.smul_mem _ _ (mem_V_of_lt u (Fin.lt_iff_val_lt_val.1 h1))
  · rw [hc l (Fin.lt_iff_val_lt_val.1 h1), zero_smul]
    exact Submodule.zero_mem _
end ReciprocityTheory.ChartRestriction.G.H1.RB
