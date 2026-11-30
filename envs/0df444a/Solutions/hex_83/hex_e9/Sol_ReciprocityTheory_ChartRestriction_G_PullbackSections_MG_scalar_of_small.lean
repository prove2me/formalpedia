-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.scalar_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:20.520816+00:00
-- url     : https://prove2.me/submissions/f2ec9bba-8df3-4dd3-98df-a198998e587d

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
import Theorems.hex_3b.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_adj_unip
import Theorems.hex_82.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_conj_entry
import Theorems.hex_8d.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_coeffs_of_small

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
theorem _root_.solution (H : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ i j : Fin r, j < i → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, ‖s‖ < δ →
      ((adjugate (1 + Eij i j s) * H * (1 + Eij i j s) : Matrix (Fin r) (Fin r) ℂ)) i j = 0) :
    ∀ i j : Fin r, (i ≠ j → H i j = 0) ∧ H i i = H j j := by
  have key : ∀ i j : Fin r, j < i → H i j = 0 ∧ H i i - H j j = 0 ∧ H j i = 0 := by
    intro i j hji
    obtain ⟨δ, hδ, hs⟩ := h i j hji
    apply coeffs_of_small (H i j) (H i i - H j j) (H j i) δ hδ
    intro s hs'
    have h1 := hs s hs'
    rwa [adj_unip i j hji, conj_entry H i j (ne_of_gt hji)] at h1
  intro i j
  constructor
  · intro hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (key j i hlt).2.2
    · exact (key i j hgt).1
  · rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (sub_eq_zero.mp (key j i hlt).2.1).symm
    · rw [heq]
    · exact sub_eq_zero.mp (key i j hgt).2.1
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
