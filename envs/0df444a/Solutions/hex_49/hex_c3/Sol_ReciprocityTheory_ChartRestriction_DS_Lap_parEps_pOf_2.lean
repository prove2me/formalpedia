-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.parEps_pOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:53:02.731137+00:00
-- url     : https://prove2.me/submissions/51425ada-af7e-44b8-84ac-24b7efe78f12

import Definitions.hex_52.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_GlueSt
import Definitions.hex_f1.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_Walk
import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_6b.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_ParEpsQOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem solution (k r : ℕ) (hk : 1 ≤ k) : pOf (parEps k r) = k + r := by
  unfold pOf parEps
  set Q : ℕ → Prop := fun n => (if n < k - 1 then true else decide ((n - (k - 1)) % 2 = 0)) = true with hQ
  have hfin : (Finset.univ.filter fun a : Fin (2 * r + k + 1) =>
      (if a.val < k - 1 then true else decide ((a.val - (k - 1)) % 2 = 0)) = true).card =
      ((Finset.range (2 * r + k + 1)).filter Q).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_filter, Finset.mem_range, hQ]; exact ⟨a.isLt, ha⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range, hQ] at hn
      exact ⟨⟨n, hn.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn.2, rfl⟩
  rw [hfin]
  have key : ∀ j, ((Finset.range (k - 1 + j)).filter Q).card = (k - 1) + (j + 1) / 2 := by
    intro j
    induction j with
    | zero =>
      simp only [add_zero]
      rw [Finset.filter_true_of_mem]
      · simp
      · intro n hn; simp only [Finset.mem_range] at hn; simp [hQ, hn]
    | succ j ih =>
      rw [show k - 1 + (j + 1) = (k - 1 + j) + 1 by ring, Finset.range_add_one, Finset.filter_insert]
      have hnot : k - 1 + j ∉ (Finset.range (k - 1 + j)).filter Q := by simp
      by_cases hj : j % 2 = 0
      · have hq : Q (k - 1 + j) := by simp [hQ, hj]
        rw [if_pos hq, Finset.card_insert_of_notMem hnot, ih]; omega
      · have hq : ¬ Q (k - 1 + j) := by simp [hQ, hj]
        rw [if_neg hq, ih]; omega
  rw [show 2 * r + k + 1 = k - 1 + (2 * r + 2) by omega, key]
  omega

