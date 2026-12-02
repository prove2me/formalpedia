-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_of_isMultiHomog_7d1f9d54595f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:35:25.209159+00:00
-- url     : https://prove2.me/submissions/9190a841-1d09-4d18-9ad5-3d8ddf954a38

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Theorems.hex_5b.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_killBlocksBelow_monomial_412f60d50f7d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
theorem _root_.solution (j : ℕ) {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    killBlocksBelow j f = f ∨ killBlocksBelow j f = 0 := by
  by_cases h : ∀ k, ((Fintype.equivFin K k : Fin _) : ℕ) < j → a k = 0
  · left
    conv_rhs => rw [f.as_sum]
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [killBlocksBelow_monomial, if_pos]
    intro p hp hlt
    have hsum := hf m hm p.1
    rw [h p.1 hlt, Finset.sum_eq_zero_iff] at hsum
    exact Finsupp.mem_support_iff.mp hp (hsum p.2 (Finset.mem_univ _))
  · right
    push Not at h
    obtain ⟨k, hk, hak⟩ := h
    conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [killBlocksBelow_monomial, if_neg]
    push Not
    have hsum := hf m hm k
    rw [← hsum] at hak
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hak
    exact ⟨⟨k, i⟩, Finsupp.mem_support_iff.mpr hi, hk⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
