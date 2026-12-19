-- Prove2me | solution 1 for ChoresWMMS.wmms_cost_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:48:20.685598+00:00
-- url     : https://prove2.me/submissions/869b7e28-9a92-4a0f-9cec-dd8560c99349

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

namespace WPS

theorem unf_le {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I J : Instance N M) (hw : ∀ k, I.w k = J.w k) (hpos : ∀ k, 0 < I.w k) (i : N) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ e, I.v i e ≤ c * J.v i e) (B : M → N) :
    unfairness I i B ≤ c * unfairness J i B := by
  unfold unfairness
  apply Finset.sup'_le
  intro k _
  have hk : I.cost i (bundle B k) ≤ c * J.cost i (bundle B k) := by
    unfold Instance.cost; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun e _ => hc e
  calc I.cost i (bundle B k) / I.w k ≤ c * J.cost i (bundle B k) / J.w k := by
          rw [← hw k]; exact div_le_div_of_nonneg_right hk (le_of_lt (hpos k))
      _ = c * (J.cost i (bundle B k) / J.w k) := by ring
      _ ≤ c * univ.sup' univ_nonempty (fun k => J.cost i (bundle B k) / J.w k) :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => J.cost i (bundle B k) / J.w k)
            (mem_univ k)) hc0

end WPS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I J : Instance N M) (hw : ∀ k, I.w k = J.w k) (hpos : ∀ k, 0 < I.w k) (i : N) (c : ℝ)
    (hc0 : 0 ≤ c) (hlow : ∀ e, J.v i e ≤ I.v i e) (hup : ∀ e, I.v i e ≤ c * J.v i e) :
    WMMS J i ≤ WMMS I i ∧ WMMS I i ≤ c * WMMS J i := by
  have hposJ : ∀ k, 0 < J.w k := fun k => by rw [← hw k]; exact hpos k
  constructor
  · unfold WMMS
    rw [hw i]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hposJ i))
    apply Finset.le_inf'
    intro B _
    have h := WPS.unf_le J I (fun k => (hw k).symm) hposJ i 1 zero_le_one (fun e => by simpa using hlow e) B
    rw [one_mul] at h
    exact le_trans (Finset.inf'_le _ (mem_univ B)) h
  · obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (M → N)))
      univ_nonempty (fun B => unfairness J i B)
    unfold WMMS
    rw [hA, hw i]
    calc J.w i * univ.inf' univ_nonempty (fun B => unfairness I i B)
        ≤ J.w i * unfairness I i A :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ A)) (le_of_lt (hposJ i))
      _ ≤ J.w i * (c * unfairness J i A) :=
          mul_le_mul_of_nonneg_left (WPS.unf_le I J hw hpos i c hc0 hup A) (le_of_lt (hposJ i))
      _ = c * (J.w i * unfairness J i A) := by ring
