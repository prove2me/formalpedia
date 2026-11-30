-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.inh_ptDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:39.700061+00:00
-- url     : https://prove2.me/submissions/baca8eda-c245-4660-ad51-6209f57aeaa0

import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Theorems.hex_98.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_X_mem
import Theorems.hex_a3.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_finrank_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] [DecidableEq (Σ k, ι k)]
  {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (S : Finset (Σ k, ι k)) (i : ∀ k, ι k)
    (hcov : ∀ s : Σ k, ι k, s ∉ S → s = ⟨s.1, i s.1⟩) (hdisj : ∀ k, (⟨k, i k⟩ : Σ k, ι k) ∉ S) :
    ptDeg (inhV F S) i = 1 := by
  classical
  unfold ptDeg chartIdeal
  apply inh_finrank_quot _ (fun s => if s ∈ S then 0 else 1)
  · apply sup_le
    · rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      simp [RingHom.mem_ker, Finset.mem_coe.mp hs]
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simp [RingHom.mem_ker, hdisj k]
  · intro s
    by_cases hs : s ∈ S
    · rw [if_pos hs, map_zero, sub_zero]
      exact Ideal.mem_sup_left (inhV_X_mem F S hs)
    · rw [if_neg hs, map_one, hcov s hs]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨s.1, rfl⟩)
end ReciprocityTheory.ChartRestriction.G.AI.I1
