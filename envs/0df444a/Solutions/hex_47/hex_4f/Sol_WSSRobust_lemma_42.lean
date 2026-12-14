-- Prove2me | solution 1 for WSSRobust.lemma_42
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:09.23885+00:00
-- url     : https://prove2.me/submissions/7172fe72-b30b-4629-bb2c-dd5bdeba702e

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

open WSSRobust

private lemma tv_symm {d : ℕ} (x y : Fin d → ℝ) : tvDist x y = tvDist y x := by
  unfold tvDist
  simp_rw [abs_sub_comm (x _) (y _)]

private lemma tv_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    tvDist x z ≤ tvDist x y + tvDist y z := by
  unfold tvDist
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => abs_sub_le (x i) (y i) (z i)) (by norm_num)

theorem solution {d k : ℕ} (hk : Odd k) (p : Fin d → ℝ) (phat : Fin k → Fin d → ℝ) (r : ℝ)
    (hgood : (k + 1) / 2 ≤ (Finset.univ.filter fun l => tvDist (phat l) p ≤ r).card) :
    (∃ l : Fin k,
      (k + 1) / 2 ≤ (Finset.univ.filter fun m => tvDist (phat m) (phat l) ≤ 2 * r).card) ∧
    ∀ l : Fin k,
      (k + 1) / 2 ≤ (Finset.univ.filter fun m => tvDist (phat m) (phat l) ≤ 2 * r).card →
        tvDist (phat l) p ≤ 3 * r := by
  let good := Finset.univ.filter fun l => tvDist (phat l) p ≤ r
  change (k + 1) / 2 ≤ good.card at hgood
  have hmajor : k < (k + 1) / 2 + (k + 1) / 2 := by
    obtain ⟨n, hn⟩ := hk
    omega
  constructor
  · obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < good.card by omega)
    refine ⟨l, hgood.trans (Finset.card_le_card ?_)⟩
    intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply (tv_triangle (phat m) p (phat l)).trans
    rw [tv_symm p (phat l), two_mul]
    exact add_le_add (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hl).2
  · intro l hl
    let near := Finset.univ.filter fun m => tvDist (phat m) (phat l) ≤ 2 * r
    change (k + 1) / 2 ≤ near.card at hl
    have hsum : (Finset.univ : Finset (Fin k)).card < good.card + near.card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hmajor.trans_le (Nat.add_le_add hgood hl)
    obtain ⟨m, hm⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ good) (Finset.subset_univ near) hsum
    obtain ⟨hg, hn⟩ := Finset.mem_inter.mp hm
    apply (tv_triangle (phat l) (phat m) p).trans
    rw [tv_symm (phat l) (phat m)]
    exact (add_le_add (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hg).2).trans
      (show 2 * r + r ≤ 3 * r by linarith)
