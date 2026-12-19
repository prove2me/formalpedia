-- Prove2me | solution 1 for AutobidInapprox.cap_one_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:12:05.012885+00:00
-- url     : https://prove2.me/submissions/e2338118-b619-4a03-a77f-b84f8207637d

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (hM : I.M = 1) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.welfare x = I.optAllocWelfare := by
  obtain ⟨hm, hx, htop, hfull, -, -⟩ := heq
  have hm1 : ∀ i, m i = 1 := fun i => le_antisymm (hM ▸ (hm i).2) (hm i).1
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  rw [opt_alloc_welfare_eq]
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  unfold Instance.welfare
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i', hi'⟩ := hex j
  calc ∑ i, x i j * I.val i j = ∑ i, x i j * vmax j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases (hx i j).1.lt_or_eq with hpos | h0
        · have ht := ((htop i j hpos).1 i')
          unfold Instance.bid at ht
          rw [hm1, hm1] at ht
          have hle : I.val i j ≤ vmax j := Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
          rw [hi'] at hle ⊢
          congr 1
          linarith
        · rw [← h0]; simp
    _ = vmax j := by rw [← Finset.sum_mul, hfull1 j, one_mul]
