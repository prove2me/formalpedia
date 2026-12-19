-- Prove2me | solution 1 for ChoresWMMS.claim_6_first_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:35:47.502193+00:00
-- url     : https://prove2.me/submissions/77de458e-d104-4e08-94f8-ef6ab7c94a19

import Theorems.hex_1c.hex_08.Thm_ChoresWMMS_d_le_L
import Theorems.hex_50.hex_16.Thm_ChoresWMMS_proxy_cost_values

namespace ChoresWMMS
namespace C6S

open Finset

variable {n m : ℕ}

theorem cheap_after (I : Instance (Fin n) (Fin m)) (a : Fin n) (u : ℝ) (e : Fin m)
    (he : lastAbove I a u < e.val + 1) : I.v a e ≤ u := by
  by_contra hc
  push Not at hc
  have : e.val + 1 ≤ lastAbove I a u := by
    unfold lastAbove
    exact Finset.le_sup (f := fun e : Fin m => e.val + 1) (by rw [mem_filter]; exact ⟨mem_univ _, hc⟩)
  omega

end C6S
end ChoresWMMS

open ChoresWMMS ChoresWMMS.C6S Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) (a : Fin n) :
    (∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 → I.v a e ≤ groupWeight I r) ∧
    (∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 →
      proxyCost I r (e.val + 1) < I.v a e →
      threshold I r + (groupSize I r : ℝ) < e.val + 1 ∧
        ((lastAbove I a (groupWeight I r) + groupSize I r : ℕ) : ℝ) < e.val + 1) := by
  have h1 : ∀ e : Fin m, lastAbove I a (groupWeight I r) < e.val + 1 →
      I.v a e ≤ groupWeight I r := fun e he => cheap_after I a _ e he
  refine ⟨h1, fun e he hlt => ?_⟩
  have hv := h1 e he
  have hdL : (lastAbove I a (groupWeight I r) : ℝ) ≤ threshold I r := (d_le_L I hI r hr1 hrk).1 a
  have hsum : ∑ s ∈ Icc r r, (groupSize I s : ℝ) = groupSize I r := by simp
  have hs : threshold I r + (groupSize I r : ℝ) < e.val + 1 := by
    by_contra hc
    push Not at hc
    have hp := (proxy_cost_values I r (e.val + 1)).1 r le_rfl hrk
      (by rw [hsum]; push_cast; linarith) (Or.inl rfl)
    linarith
  refine ⟨hs, ?_⟩
  push_cast
  linarith
