-- Prove2me | solution 1 for HolmesPeres2026.ex52
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:24:28.236761+00:00
-- url     : https://prove2.me/submissions/2a3053d3-9b05-41d3-92f4-229d13619d38

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026 Finset

theorem w14_HolmesPeres2026_ex52_two_special {m : ℕ} (a b : Fin (m + 2)) (hab : a ≠ b)
    (x y c : ℝ) :
    ∏ i : Fin (m + 2), (if i = a then x else if i = b then y else c) = x * y * c ^ m := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ a), if_pos rfl]
  have hb : b ∈ (univ : Finset (Fin (m + 2))).erase a := mem_erase.2 ⟨hab.symm, mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hb, if_neg hab.symm, if_pos rfl]
  have : ∀ i ∈ ((univ : Finset (Fin (m + 2))).erase a).erase b,
      (if i = a then x else if i = b then y else c) = c := by
    intro i hi
    rw [mem_erase, mem_erase] at hi
    rw [if_neg hi.2.1, if_neg hi.1]
  rw [Finset.prod_congr rfl this, Finset.prod_const, card_erase_of_mem hb,
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  simp [mul_assoc]

theorem w14_HolmesPeres2026_ex52_F2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide

theorem w14_HolmesPeres2026_ex52_tail (α β : ℝ) (n : ℕ) :
    coverTail (twoState α β) 0 (fun _ => 2) (n + 2)
      = (1 - α) ^ (n + 2) + (α * (1 - β) ^ (n + 1)
        + (((n : ℝ) + 1) * (α * β * (1 - α) ^ n) + α * (1 - α) ^ (n + 1))) := by
  have F2 := w14_HolmesPeres2026_ex52_F2
  set c0 : Fin (n + 2 + 1) → Fin 2 := fun _ => 0 with hc0
  set z1 : Fin (n + 2 + 1) → Fin 2 := fun i => if i = 0 then 0 else 1 with hz1
  set upd : Fin (n + 2) → Fin (n + 2 + 1) → Fin 2 :=
    fun k i => if i = k.succ then 1 else 0 with hupd
  have hset : (univ.filter fun ω : Fin (n + 2 + 1) → Fin 2 =>
      ω 0 = 0 ∧ ¬ Covered (fun _ => 2) ω) = insert c0 (insert z1 (univ.image upd)) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · rintro ⟨h0, hc⟩
      unfold Covered at hc
      push Not at hc
      rcases Fin.exists_fin_two.1 hc with hv | hv
      · -- visits of 0 at most once
        right; left
        have h1 := Finset.card_le_one.1 (Nat.lt_succ_iff.1 hv)
        funext i
        by_cases hi : i = 0
        · simp [hz1, hi, h0]
        · have : ω i ≠ 0 := by
            intro h
            exact hi (h1 i (by simp [h]) 0 (by simp [h0]))
          rcases F2 (ω i) with h | h
          · exact absurd h this
          · simp [hz1, hi, h]
      · have h1 := Finset.card_le_one.1 (Nat.lt_succ_iff.1 hv)
        by_cases hex : ∃ s, ω s = 1
        · obtain ⟨s, hs⟩ := hex
          have hs0 : s ≠ 0 := by
            intro h; rw [h, h0] at hs; exact absurd hs (by decide)
          obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hs0
          right; right
          refine ⟨k, ?_⟩
          funext i
          by_cases hi : i = k.succ
          · simp [hupd, hi, hs]
          · have : ω i ≠ 1 := by
              intro h
              exact hi (h1 i (by simp [h]) k.succ (by simp [hs]))
            rcases F2 (ω i) with h | h
            · simp [hupd, hi, h]
            · exact absurd h this
        · left
          push Not at hex
          funext i
          rcases F2 (ω i) with h | h
          · simp [hc0, h]
          · exact absurd h (hex i)
    · rintro (rfl | rfl | ⟨k, rfl⟩)
      · refine ⟨rfl, fun hc => ?_⟩
        have := hc 1
        simp [visits, hc0] at this
      · refine ⟨by simp [hz1], fun hc => ?_⟩
        have := hc 0
        simp [visits, hz1, Finset.filter_eq'] at this
      · refine ⟨by simp [hupd, (Fin.succ_ne_zero k).symm], fun hc => ?_⟩
        have := hc 1
        simp [visits, hupd, Finset.filter_eq'] at this
  have h1 : c0 ∉ insert z1 (univ.image upd) := by
    simp only [mem_insert, mem_image, mem_univ, true_and]
    rintro (h | ⟨k, h⟩)
    · have := congrFun h (Fin.succ 0)
      simp [hc0, hz1] at this
    · have := congrFun h k.succ
      simp [hc0, hupd] at this
  have h2 : z1 ∉ univ.image upd := by
    simp only [mem_image, mem_univ, true_and]
    rintro ⟨k, h⟩
    obtain ⟨k', hk'⟩ := exists_ne k
    have := congrFun h k'.succ
    simp [hz1, hupd, hk'] at this
  have hinj : ∀ k ∈ (univ : Finset (Fin (n + 2))), ∀ k' ∈ (univ : Finset (Fin (n + 2))),
      upd k = upd k' → k = k' := by
    intro k _ k' _ h
    have := congrFun h k.succ
    simp only [hupd, if_true] at this
    by_contra hne
    rw [if_neg (by simpa using hne)] at this
    exact absurd this (by decide)
  have w0 : pathWeight (twoState α β) c0 = (1 - α) ^ (n + 2) := by
    simp [pathWeight, hc0, twoState]
  have w1 : pathWeight (twoState α β) z1 = α * (1 - β) ^ (n + 1) := by
    unfold pathWeight
    rw [Fin.prod_univ_succ]
    simp [hz1, twoState, Fin.succ_ne_zero]
  have wk : ∀ k : Fin (n + 2), pathWeight (twoState α β) (upd k)
      = ∏ i : Fin (n + 2), (if i = k then α else if i.castSucc = k.succ then β else 1 - α) := by
    intro k
    unfold pathWeight
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = k
    · subst hi
      simp [hupd, twoState, (Fin.castSucc_lt_succ (i := i)).ne]
    · by_cases hi2 : i.castSucc = k.succ
      · simp [hupd, twoState, hi, hi2]
      · simp [hupd, twoState, hi, hi2]
  have wlast : pathWeight (twoState α β) (upd (Fin.last (n + 1))) = α * (1 - α) ^ (n + 1) := by
    rw [wk, Fin.prod_univ_castSucc]
    simp [(Fin.castSucc_lt_last _).ne, mul_comm]
  have wmid : ∀ k : Fin (n + 1), pathWeight (twoState α β) (upd k.castSucc)
      = α * β * (1 - α) ^ n := by
    intro k
    rw [wk]
    have : ∀ i : Fin (n + 2), (if i = k.castSucc then α
        else if i.castSucc = k.castSucc.succ then β else 1 - α)
        = (if i = k.castSucc then α else if i = k.succ then β else 1 - α) := by
      intro i
      simp only [Fin.succ_castSucc, Fin.castSucc_inj]
    simp only [this]
    exact w14_HolmesPeres2026_ex52_two_special _ _ (Fin.castSucc_lt_succ (i := k)).ne _ _ _
  unfold coverTail
  rw [hset, sum_insert h1, sum_insert h2, sum_image hinj, w0, w1, Fin.sum_univ_castSucc, wlast]
  simp only [wmid, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem w14_HolmesPeres2026_ex52_tail0 (α β : ℝ) :
    coverTail (twoState α β) 0 (fun _ => 2) 0 = 1 := by
  have : (univ.filter fun ω : Fin (0 + 1) → Fin 2 => ω 0 = 0 ∧ ¬ Covered (fun _ => 2) ω)
      = {fun _ => 0} := by decide
  unfold coverTail
  rw [this]
  simp [pathWeight]

theorem w14_HolmesPeres2026_ex52_tail1 (α β : ℝ) :
    coverTail (twoState α β) 0 (fun _ => 2) 1 = 1 := by
  have : (univ.filter fun ω : Fin (1 + 1) → Fin 2 => ω 0 = 0 ∧ ¬ Covered (fun _ => 2) ω)
      = {![0, 0], ![0, 1]} := by decide
  unfold coverTail
  rw [this, sum_pair (by decide)]
  simp [pathWeight, twoState]

theorem solution {α β : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    expCover (twoState α β) 0 (fun _ => 2) = 1 - α + (1 + β) / α + α / β := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hx0 : 0 ≤ 1 - α := by linarith
  have hx1 : 1 - α < 1 := by linarith
  have hy0 : 0 ≤ 1 - β := by linarith
  have hy1 : 1 - β < 1 := by linarith
  have hGx := hasSum_geometric_of_lt_one hx0 hx1
  have hGy := hasSum_geometric_of_lt_one hy0 hy1
  have hN := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖(1 - α : ℝ)‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have hg := (hGx.mul_left ((1 - α) ^ 2)).add ((hGy.mul_left (α * (1 - β))).add
    (((hN.add hGx).mul_right (α * β)).add (hGx.mul_left (α * (1 - α)))))
  have hfun : (fun n : ℕ => coverTail (twoState α β) 0 (fun _ => 2) (n + 2))
      = fun n : ℕ => (1 - α) ^ 2 * (1 - α) ^ n + (α * (1 - β) * (1 - β) ^ n
        + (((n : ℝ) * (1 - α) ^ n + (1 - α) ^ n) * (α * β) + α * (1 - α) * (1 - α) ^ n)) := by
    funext n
    rw [w14_HolmesPeres2026_ex52_tail]
    ring
  rw [← hfun] at hg
  have hs := (hasSum_nat_add_iff 2).1 hg
  unfold expCover
  rw [hs.tsum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    w14_HolmesPeres2026_ex52_tail0, w14_HolmesPeres2026_ex52_tail1]
  have ha : α ≠ 0 := hα0.ne'
  have hb : β ≠ 0 := hβ0.ne'
  simp only [sub_sub_cancel]
  field_simp
  ring
