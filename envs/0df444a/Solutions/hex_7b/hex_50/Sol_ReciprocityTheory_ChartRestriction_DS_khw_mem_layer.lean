-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.khw_mem_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:00.77205+00:00
-- url     : https://prove2.me/submissions/fd1ecd80-0bbf-4445-ad4d-61a9932c27b9

import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Theorems.hex_a2.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_k_highest_weight_layer_decomp
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono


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
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hgap : StdGap ε lam) (μ : Fin n → ℝ) :
    ∃ k : ℕ, ∀ w ∈ genSub E V, IsKHWVec ε E μ w → w ∈ layer ε E V k := by
  obtain ⟨hmono, h, hh, hbig⟩ := hgap
  refine ⟨⌈(casValK ε μ - casValK ε (lowK ε lam)) / (2 * (h - n + 1))⌉₊, fun w hw hμ => ?_⟩
  obtain ⟨w₀, hw₀, -, m, ws, hsum, hws⟩ := k_highest_weight_layer_decomp hE hU hV hc hmono hh hbig hw hμ
  rw [hsum]
  refine Submodule.add_mem _ (layer_mono (Nat.zero_le _) hw₀) (Submodule.sum_mem _ fun j _ => ?_)
  by_cases hj : ws j = 0
  · rw [hj]
    exact Submodule.zero_mem _
  · obtain ⟨-, hpos, hcas⟩ := (hws j).2 hj
    refine layer_mono ?_ (hws j).1
    have hle : ((j : ℕ) : ℝ) + 1 ≤
        (casValK ε μ - casValK ε (lowK ε lam)) / (2 * (h - n + 1)) := by
      rw [le_div_iff₀ (mul_pos two_pos hpos)]
      nlinarith
    have := hle.trans (Nat.le_ceil _)
    exact_mod_cast this
end ReciprocityTheory.ChartRestriction.DS
