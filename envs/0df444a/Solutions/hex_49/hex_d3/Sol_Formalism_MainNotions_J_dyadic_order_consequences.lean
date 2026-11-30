-- Prove2me | solution 1 for Formalism.MainNotions.J.dyadic_order_consequences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:15:05.303335+00:00
-- url     : https://prove2.me/submissions/a342a3b8-43fb-4f42-a2a2-8bab75f71cc6

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_J_ord_hclP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (C : ℝ) (h : UnusedSlot33.Conclusion4 D C) : LocalQuadraticParts.OrderConsequences D C := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have hc : ((2 ^ D.R.e : ℕ) : ℝ) = (2 : ℝ) ^ D.R.e := by norm_num
  refine ⟨fun J l hJ hl hl2 ho => ?_, fun J S hJ hS => ?_, fun J Y S hJ hY hS => ?_⟩
  · have h5 := h2 J (by exact_mod_cast hJ) l hl hl2 (by rw [← ord_hclP _ l hl hl2]; exact_mod_cast ho)
    rw [hc] at h5
    exact h5
  · have h5 := h3 J (by exact_mod_cast hJ) S (fun l hlS => ⟨(hS l hlS).1, (hS l hlS).2.1, by
      rw [← ord_hclP _ l (hS l hlS).1 (hS l hlS).2.1]; exact_mod_cast (hS l hlS).2.2⟩)
    rw [hc] at h5
    exact h5
  · have hsub : S ⊆ (Finset.range (⌊Y⌋₊ + 1)).filter
        (fun l => l.Prime ∧ l ≠ 2 ∧ (ordH (hOf D.R.e l) : ℝ) ≤ J) := by
      intro l hlS
      obtain ⟨hl, hl2, hlY, ho⟩ := hS l hlS
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hlY), hl, hl2, ?_⟩
      rw [← ord_hclP _ l hl hl2]
      exact_mod_cast ho
    have h5 := h4 J (by exact_mod_cast hJ) Y
    rw [hc] at h5
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => ?_) h5
    exact div_nonneg (Real.log_natCast_nonneg l) (Nat.cast_nonneg l)
end Formalism.MainNotions.J
