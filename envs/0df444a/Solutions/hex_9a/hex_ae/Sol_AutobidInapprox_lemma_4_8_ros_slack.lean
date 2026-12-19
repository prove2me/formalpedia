-- Prove2me | solution 1 for AutobidInapprox.lemma_4_8_ros_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:43:28.489482+00:00
-- url     : https://prove2.me/submissions/c9a8497a-022a-440d-95f9-a2a559d5f8ff

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (T t₀ : ℕ)
    (hT : t₀ + 1 ≤ T)
    (hpre : 0 ≤ ∑ τ ∈ Finset.Icc 1 t₀, ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j))
    (hpost : ∀ τ ∈ Finset.Icc (t₀ + 2) T,
      0 ≤ ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j))
    (hm : ∀ o, 1 ≤ m (t₀ + 1) o ∧ m (t₀ + 1) o ≤ I.M) (hx : ∀ j, 0 ≤ x (t₀ + 1) i j ∧ x (t₀ + 1) i j ≤ 1) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j ≥
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j -
        I.M * (∑ j, ∑ o, I.val o j) / T := by
  set s : ℕ → ℝ := fun τ => ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j)
    with hsdef
  have hT1 : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hM : 0 ≤ I.M := by linarith [(hm i).1, (hm i).2]
  set B := I.M * ∑ j, ∑ o, I.val o j with hB
  -- one-round lower bound
  have hround : -B ≤ s (t₀ + 1) := by
    rw [hB, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hb : I.highestOther (m (t₀ + 1)) i j ≤ I.M * ∑ o, I.val o j := by
      unfold Instance.highestOther
      refine (Finset.fold_max_le _).2 ⟨mul_nonneg hM (Finset.sum_nonneg fun o _ => hv o j),
        fun o _ => ?_⟩
      unfold Instance.bid
      calc m (t₀ + 1) o * I.val o j ≤ I.M * I.val o j :=
            mul_le_mul_of_nonneg_right (hm o).2 (hv o j)
        _ ≤ I.M * ∑ o, I.val o j := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun o _ => hv o j) (Finset.mem_univ o)) hM
    have hO0 : 0 ≤ I.highestOther (m (t₀ + 1)) i j := by
      unfold Instance.highestOther
      exact Finset.le_fold_max _ |>.2 (Or.inl le_rfl)
    obtain ⟨hx0, hx1⟩ := hx j
    have h1 : x (t₀ + 1) i j * I.highestOther (m (t₀ + 1)) i j ≤ I.highestOther (m (t₀ + 1)) i j :=
      mul_le_of_le_one_left hO0 hx1
    have h2 : 0 ≤ x (t₀ + 1) i j * I.val i j := mul_nonneg hx0 (hv i j)
    linarith
  -- splitting the sum
  have hsplit : ∑ τ ∈ Finset.Icc 1 T, s τ =
      ∑ τ ∈ Finset.Icc 1 t₀, s τ + s (t₀ + 1) + ∑ τ ∈ Finset.Icc (t₀ + 2) T, s τ := by
    have e1 : Finset.Icc 1 T = Finset.Ioc 0 T := by ext a; simp; omega
    have e2 : Finset.Icc 1 t₀ = Finset.Ioc 0 t₀ := by ext a; simp; omega
    have e3 : Finset.Icc (t₀ + 2) T = Finset.Ioc (t₀ + 1) T := by ext a; simp; omega
    rw [e1, e2, e3, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (t₀ + 1)) hT,
      Finset.sum_Ioc_succ_top (Nat.zero_le t₀)]
  have hpost' : 0 ≤ ∑ τ ∈ Finset.Icc (t₀ + 2) T, s τ := Finset.sum_nonneg hpost
  have htot : -B ≤ ∑ τ ∈ Finset.Icc 1 T, s τ := by rw [hsplit]; linarith
  have hdiff : ∑ τ ∈ Finset.Icc 1 T, s τ = ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j -
      ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_sub_distrib _ _
  rw [hdiff] at htot
  rw [ge_iff_le, ← sub_nonneg]
  have e : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j -
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - B / T) =
      (1 / (T : ℝ)) * ((∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j -
      ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j) + B) := by
    field_simp
    ring
  rw [e]
  exact mul_nonneg (by positivity) (by linarith)
