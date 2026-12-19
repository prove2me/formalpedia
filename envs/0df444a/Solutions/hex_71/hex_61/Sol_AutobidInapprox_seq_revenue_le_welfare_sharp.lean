-- Prove2me | solution 1 for AutobidInapprox.seq_revenue_le_welfare_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:37:18.475781+00:00
-- url     : https://prove2.me/submissions/67f3fc18-5b44-4c38-9b0a-d0c42af9eb86

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

open AutobidInapprox

theorem srs_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem srs_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem srs_other (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : ∃ i' : Fin n, i' ≠ i := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun e => ?_⟩
    have := congrArg Fin.val e; simp at this; omega
  · refine ⟨⟨0, by omega⟩, fun e => ?_⟩
    have := congrArg Fin.val e; simp at this; omega

theorem solution (n : ℕ) (hn : 2 ≤ n) (η β M : ℝ) (hη : 0 < η)
    (hβ : 0 ≤ β) (hM : 1 + β / η ≤ M) :
    ∃ (m : ℕ → Fin n → ℝ) (x : ℕ → Fin n → Fin n → ℝ),
      (Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0) :
          Instance (Fin n) (Fin n)).IsSecondPriceSeq 1 β m x ∧
      (Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0) :
          Instance (Fin n) (Fin n)).seqWelfare 1 x = n * η ∧
      (Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0) :
          Instance (Fin n) (Fin n)).seqRevenue 1 m x = n * η + n * β := by
  set J : Instance (Fin n) (Fin n) := Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0)
    with hJ
  set μ : ℝ := 1 + β / η with hμ
  have hbid : ∀ (i j : Fin n), J.bid (fun _ => μ) i j = η + β := by
    intro i j
    simp only [Instance.bid, hJ, hμ]
    field_simp
  have hho : ∀ i : Fin n, J.highestOther (fun _ => μ) i i = η + β := by
    intro i
    obtain ⟨i', hi'⟩ := srs_other n hn i
    apply le_antisymm
    · exact srs_ho_le J _ i i (by linarith) (fun k _ => (hbid k i).le)
    · have := srs_bid_le_ho J (fun _ => μ) hi' i
      rwa [hbid] at this
  have hsel : ∀ (i : Fin n) (f : Fin n → ℝ), ∑ j, (if i = j then (1 : ℝ) else 0) * f j = f i := by
    intro i f
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hμ1 : 1 ≤ μ := by
    have : 0 ≤ β / η := div_nonneg hβ hη.le
    linarith
  refine ⟨fun _ _ => μ, fun _ i j => if i = j then 1 else 0, ⟨le_rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro t _
    refine ⟨fun _ => ⟨hμ1, hM⟩, ?_, ?_, ?_⟩
    · intro i j
      by_cases h : i = j <;> simp [h]
    · intro i j _ i'
      show J.bid (fun _ => μ) i' j ≤ J.bid (fun _ => μ) i j
      rw [hbid, hbid]
    · intro j
      simp
  · intro i
    simp only [Finset.Icc_self, Finset.sum_singleton, div_one, one_mul, Nat.cast_one]
    rw [hsel i (J.val i), hsel i (J.highestOther (fun _ => μ) i), hho]
    show η ≥ η + β - β
    linarith
  · simp only [Instance.seqWelfare, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      div_one, one_mul]
    rw [Finset.sum_congr rfl (fun i _ => hsel i (J.val i))]
    simp [hJ]
  · simp only [Instance.seqRevenue, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      div_one, one_mul]
    have : ∀ i : Fin n, ∑ j, (if i = j then (1 : ℝ) else 0) * J.highestOther (fun _ => μ) i j =
        η + β := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [hho]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
