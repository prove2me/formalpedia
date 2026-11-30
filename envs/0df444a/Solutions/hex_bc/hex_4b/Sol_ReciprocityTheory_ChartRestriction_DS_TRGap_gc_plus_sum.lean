-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_plus_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:30.516924+00:00
-- url     : https://prove2.me/submissions/46feba29-9150-4f86-b06b-53c743f92401

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_1c.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_lf_mem_phys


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    ∑ a ∈ plusIdx ε, fockWt ε s a = (s.card : ℝ) := by
  unfold fockWt
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hp := hs hk
  obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective k
  have hp' := (lf_mem_phys ε y.1 y.2).1 hp
  simp only [Equiv.symm_apply_apply, modeWt, if_pos hp', root, Pi.sub_apply, Finset.sum_sub_distrib]
  simp [plusIdx, Pi.single_apply, hp'.1, hp'.2]
end ReciprocityTheory.ChartRestriction.DS.TRGap
