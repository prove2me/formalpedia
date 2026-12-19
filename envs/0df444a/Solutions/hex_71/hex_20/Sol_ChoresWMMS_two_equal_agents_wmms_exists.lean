-- Prove2me | solution 1 for ChoresWMMS.two_equal_agents_wmms_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:35:53.668508+00:00
-- url     : https://prove2.me/submissions/dc746c4f-be2d-4152-8b0e-b39b315d9a3d

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

namespace CAC

theorem bundle_swap {M : Type} [Fintype M] (P : M → Fin 2) (k : Fin 2) :
    bundle (fun e => Equiv.swap (0 : Fin 2) 1 (P e)) k = bundle P (Equiv.swap (0 : Fin 2) 1 k) := by
  ext e
  simp only [bundle, mem_filter, mem_univ, true_and]
  constructor
  · intro h; rw [← h, Equiv.swap_apply_self]
  · intro h; rw [h, Equiv.swap_apply_self]

theorem cost_split {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M) (i : Fin 2)
    (B : M → Fin 2) : I.cost i (bundle B 0) + I.cost i (bundle B 1) = I.cost i univ := by
  unfold Instance.cost bundle
  have := Finset.sum_fiberwise univ B (fun e => I.v i e)
  rw [Fin.sum_univ_two] at this
  exact this

end CAC

open CAC

theorem solution {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M) (hI : I.Valid)
    (hw : I.w 0 = I.w 1) : ∃ A : M → Fin 2, IsApproxWMMS I 1 A := by
  have hpos := hI.1
  have hcnn : ∀ i S, 0 ≤ I.cost i S := fun i S => Finset.sum_nonneg fun e _ => hI.2 i e
  have hwk : ∀ k, I.w k = I.w 0 := by intro k; fin_cases k <;> simp [hw]
  -- agent 0's WMMS-defining partition
  obtain ⟨P, -, hP⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (M → Fin 2)))
    univ_nonempty (fun B => unfairness I 0 B)
  have hW0 : ∀ k, I.cost 0 (bundle P k) ≤ WMMS I 0 := by
    intro k
    unfold WMMS; rw [hP]; unfold unfairness
    have := Finset.le_sup' (fun k => I.cost 0 (bundle P k) / I.w k) (mem_univ k)
    calc I.cost 0 (bundle P k) = I.w 0 * (I.cost 0 (bundle P k) / I.w k) := by
          rw [hwk k]; field_simp [ne_of_gt (hpos 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (le_of_lt (hpos 0))
  -- agent 1's WMMS is at least half of its total cost
  have hW1 : I.cost 1 univ / 2 ≤ WMMS I 1 := by
    unfold WMMS
    have : I.cost 1 univ / 2 = I.w 1 * (I.cost 1 univ / (2 * I.w 1)) := by
      field_simp [ne_of_gt (hpos 1)]
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (hpos 1))
    apply Finset.le_inf'
    intro B _
    unfold unfairness
    have h0 := Finset.le_sup' (fun k => I.cost 1 (bundle B k) / I.w k) (mem_univ 0)
    have h1 := Finset.le_sup' (fun k => I.cost 1 (bundle B k) / I.w k) (mem_univ 1)
    have hs := cost_split I 1 B
    rw [← hs, div_le_iff₀ (by linarith [hpos 1])]
    rw [div_le_iff₀ (hpos 0)] at h0
    rw [div_le_iff₀ (hpos 1)] at h1
    rw [hw] at h0
    nlinarith
  have hs := cost_split I 1 P
  by_cases hc : I.cost 1 (bundle P 0) ≤ I.cost 1 (bundle P 1)
  · refine ⟨fun e => Equiv.swap (0 : Fin 2) 1 (P e), fun i => ?_⟩
    rw [bundle_swap, one_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Equiv.swap_apply_left]; exact hW0 1
    · simp only [Fin.mk_one, Fin.isValue, Equiv.swap_apply_right]; linarith
  · refine ⟨P, fun i => ?_⟩
    rw [one_mul]
    fin_cases i
    · exact hW0 0
    · simp only [Fin.mk_one, Fin.isValue]; linarith
