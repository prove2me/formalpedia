-- Prove2me | solution 1 for ChoresWMMS.claim_7_remaining_items
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:02.584982+00:00
-- url     : https://prove2.me/submissions/ab8a04aa-8f68-40eb-b80e-ef06f15d2438

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace C7X

open Finset

variable {n m : ℕ}

theorem gw_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r : ℕ) (h1 : 1 ≤ r)
    (hk : r ≤ numGroups I) : 0 < groupWeight I r := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues I).orderEmbOfFin_mem rfl
    ⟨numGroups I - r, by simp only [numGroups] at *; omega⟩
  have key : ∀ x ∈ weightValues I, 0 < x := by
    intro x hx
    simp only [weightValues, mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact hv.1 a
  exact key _ hm

end C7X
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C7X Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hv : I.Valid)
    (r : ℕ) (hr2 : 2 ≤ r) (hrk : r ≤ numGroups I) (S : Finset (Fin m)) (c : Fin m → ℝ)
    (hc : ∀ e ∈ S, c e ≤ groupWeight I r) (hS : (S.card : ℝ) < threshold I r) (X : ℝ)
    (hX : X ≤ groupTotal I (r - 1)) :
    ∑ e ∈ S, c e < threshold I r * groupWeight I r ∧
    threshold I r * groupWeight I r = ∑ j ∈ Ico 1 r, groupTotal I j ∧
    ∑ j ∈ Ico 1 r, groupTotal I j ≤
      (∑ j ∈ Ico 1 (r - 1), groupTotal I j - X) + 2 * groupTotal I (r - 1) := by
  have hw := gw_pos I hv r (by omega) hrk
  have hL : threshold I r * groupWeight I r = ∑ j ∈ Ico 1 r, groupTotal I j := by
    unfold threshold; field_simp
  refine ⟨?_, hL, ?_⟩
  · calc ∑ e ∈ S, c e ≤ ∑ _e ∈ S, groupWeight I r := sum_le_sum hc
      _ = S.card * groupWeight I r := by rw [sum_const, nsmul_eq_mul]
      _ < threshold I r * groupWeight I r := mul_lt_mul_of_pos_right hS hw
  · have e : ∑ j ∈ Ico 1 r, groupTotal I j =
        ∑ j ∈ Ico 1 (r - 1), groupTotal I j + groupTotal I (r - 1) := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, sum_Ico_succ_top (by omega)]
    rw [e]
    linarith
