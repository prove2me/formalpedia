-- Prove2me | solution 1 for OpenPitMIP.Vrhs.eq_36
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:53.324871+00:00
-- url     : https://prove2.me/submissions/adc25ee8-2575-448c-a965-ae2d5c4bf2a2

import Mathlib
import Definitions.hex_b4.hex_c3.Def_OpenPitMIP_Vrhs_Setting

open OpenPitMIP.Vrhs OpenPitMIP.Vrhs.PCPSPC

theorem solution {B D C : Type} [Fintype B] [Fintype D] [Fintype C] [DecidableEq C] {T m : ℕ}
    (I : PCPSPC B D C T m) (hI : I.Standing) (d : D) (t : Fin T) (n : ℕ) (hn : 1 ≤ n)
    (c : ℕ → C) (h1 : ∀ k ∈ Finset.Ico 1 n, I.cprec (c k) (c (k + 1)))
    (α : B → ℝ) (hα : ∀ b ∈ I.blocksOf {c n}, 0 ≤ α b ∧ α b ≤ 1)
    (h33 : ∑ b ∈ I.blocksOf {c n}, α b * I.q b ≤ I.Ud d t - I.qSet (I.rcl (c 1) \ I.rcl (c n)))
    (κ : OpenPitMIP.UltPit.Integrality) (x : C → Fin T → ℝ) (y : B → D → Fin T → ℝ) (hxy : I.Feasible κ x y) :
    ∑ b ∈ I.blocksOf {c n}, α b * I.q b * y b d t ≤ I.delta d t c n n * cum x (c n) t := by
  have hy := hxy.2.2.2.2.1
  have hx (s : Fin T) : 0 ≤ x (c n) s := by
    obtain ⟨b, hb⟩ := hI.clu_surjective (c n)
    rw [← hb, hxy.1]
    exact Finset.sum_nonneg fun e _ => hy b e s
  have ht : x (c n) t ≤ cum x (c n) t :=
    Finset.single_le_sum (f := x (c n)) (fun s _ => hx s) (Finset.mem_Iic.mpr le_rfl)
  calc
    _ ≤ ∑ b ∈ I.blocksOf {c n}, α b * I.q b * cum x (c n) t := by
      refine Finset.sum_le_sum fun b hb => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hα b hb).1 (hI.q_nonneg b))
      have hbc : I.clu b = c n := by simpa [blocksOf] using hb
      apply le_trans _ ht
      rw [← hbc, hxy.1]
      exact Finset.single_le_sum (f := fun e => y b e t) (fun e _ => hy b e t)
        (Finset.mem_univ d)
    _ = (∑ b ∈ I.blocksOf {c n}, α b * I.q b) * cum x (c n) t := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      rw [delta, if_neg (lt_irrefl n)]
      exact mul_le_mul_of_nonneg_right h33 ((hx t).trans ht)
