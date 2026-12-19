-- Prove2me | solution 1 for ChoresWMMS.item_cost_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:37:47.054752+00:00
-- url     : https://prove2.me/submissions/669d38f4-3608-46da-b58e-efe5ebcbfb6f

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N)
    (hnn : ∀ e, 0 ≤ I.v i e) :
    (∀ e, ∃ j, I.v i e ≤ WMMS I i / I.w i * I.w j) ∧
      ∀ W : ℝ, (∀ j, I.w j ≤ W) → ∀ e, I.v i e ≤ WMMS I i / I.w i * W := by
  obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  have hW : WMMS I i / I.w i = unfairness I i B := by
    unfold WMMS; rw [hB]; have := hpos i; field_simp
  have hU0 : 0 ≤ unfairness I i B := by
    unfold unfairness
    obtain ⟨j⟩ := (inferInstance : Nonempty N)
    exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hnn e)) (hpos j).le)
      (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ j))
  have key : ∀ e, I.v i e ≤ unfairness I i B * I.w (B e) := by
    intro e
    have h1 : I.v i e ≤ I.cost i (bundle B (B e)) := by
      unfold Instance.cost
      exact Finset.single_le_sum (fun x _ => hnn x) (by simp [bundle])
    have h2 : I.cost i (bundle B (B e)) / I.w (B e) ≤ unfairness I i B :=
      Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ _)
    rw [div_le_iff₀ (hpos _)] at h2
    linarith
  refine ⟨fun e => ⟨B e, by rw [hW]; exact key e⟩, fun W hWj e => ?_⟩
  rw [hW]
  exact le_trans (key e) (mul_le_mul_of_nonneg_left (hWj _) hU0)
