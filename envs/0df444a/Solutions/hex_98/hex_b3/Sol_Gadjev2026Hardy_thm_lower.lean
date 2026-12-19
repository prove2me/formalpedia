-- Prove2me | solution 1 for Gadjev2026Hardy.thm_lower
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-19T07:01:15.526374+00:00
-- url     : https://prove2.me/submissions/63b83717-3f4e-4209-a6bb-bfd24a460af5

import Theorems.hex_a4.hex_0a.Thm_Gadjev2026Hardy_thm_explicit
import Theorems.hex_8a.hex_42.Thm_Gadjev2026Hardy_exists_alphaRoot
import Theorems.hex_7d.hex_7a.Thm_Gadjev2026Hardy_isHardyConst_dConst
import Theorems.hex_65.hex_c9.Thm_Gadjev2026Hardy_partial_sum_aStar
import Theorems.hex_30.hex_a7.Thm_Gadjev2026Hardy_fStar_pos
import Theorems.hex_08.hex_b8.Thm_Gadjev2026Hardy_hasDerivAt_antideriv

open Gadjev2026Hardy Finset Real Filter

namespace HardyProfile
noncomputable section

variable {p b α δ x : ℝ} {k n : ℕ}

private def F (p α x : ℝ) :=
  conjExp p * x ^ (1 / conjExp p) * Real.sin (α * Real.log x)

private lemma dF (hp : 2 < p) (hx : 1 ≤ x) :
    HasDerivAt (F p α) (fStar p α x) x := hasDerivAt_antideriv (by linarith) (by linarith)

private lemma sample (hp : 2 < p) (hk : 1 ≤ k) :
    ∃ z ∈ Set.Ioo (k:ℝ) ((k:ℝ)+1), fStar p α z = aStar p α k := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (F p α) (fStar p α)
    (show (k:ℝ) < k+1 by linarith)
    (fun x hx => (dF hp (hk1.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => dF hp (hk1.trans hx.1.le))
  refine ⟨z,hz,?_⟩
  rw [he, add_sub_cancel_left, div_one]
  cases k with
  | zero => omega
  | succ k =>
    unfold F
    rw [← partial_sum_aStar (by linarith : 1 < p), sum_Icc_succ_top (by omega), Nat.cast_succ,
      ← partial_sum_aStar (by linarith : 1 < p), add_sub_cancel_left]


private lemma apos (hp : 2 < p) (hb : 1 < b) (hα : IsAlphaRoot p b α)
    (hk : 1 ≤ k) (hkb : (k:ℝ)+1 ≤ b) : 0 < aStar p α k := by
  obtain ⟨z,hz,he⟩ := sample (α := α) hp hk
  rw [← he]
  exact fStar_pos hp hb hα ((show 1 ≤ (k:ℝ) by exact_mod_cast hk).trans hz.1.le) (hz.2.trans_le hkb)


private lemma apply_const (hp : 2 < p) (hn : 2 ≤ n) (hα : IsAlphaRoot p ((n:ℝ)+1) α)
    {d : ℝ} (hd : d * powSum p n (aStar p α) ≤ hardyLHS p n (aStar p α)) :
    d ≤ dConst p n := by
  let a := fun k => if k ∈ Icc 1 n then aStar p α k else 0
  have hn1 : 1 < (n:ℝ)+1 := by
    have : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hpos (k : ℕ) (hk : k ∈ Icc 1 n) : 0 < aStar p α k :=
    apos hp hn1 hα (mem_Icc.mp hk).1 (add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp hk).2) 1)
  have hnn : ∀ k, 0 ≤ a k := by
    intro k
    unfold a
    split_ifs with hk
    · exact (hpos k hk).le
    · exact le_rfl
  have h := isHardyConst_dConst (by linarith : 1 ≤ p) (by omega : 1 ≤ n) a hnn
  have hs : powSum p n a = powSum p n (aStar p α) := by
    exact sum_congr rfl fun k hk => by simp only [a, if_pos hk]
  have hl : hardyLHS p n a = hardyLHS p n (aStar p α) := by
    refine sum_congr rfl fun k hk => ?_
    have e : ∑ j ∈ Icc 1 k, a j = ∑ j ∈ Icc 1 k, aStar p α j := by
      exact sum_congr rfl fun j hj => if_pos
        (Icc_subset_Icc le_rfl (mem_Icc.mp hk).2 hj : j ∈ Icc 1 n)
    rw [e]
  rw [hs,hl] at h
  have hS : 0 < powSum p n (aStar p α) :=
    sum_pos (fun k hk => rpow_pos_of_pos (hpos k hk) _) ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  exact le_of_mul_le_mul_right (hd.trans h) hS

end
end HardyProfile

open HardyProfile

theorem solution {p : ℝ} (hp : 2 < p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n →
      conjExp p ^ p - c₁ / Real.log n ^ 2 ≤ dConst p n := by
  obtain ⟨c,hc,ht⟩ := thm_explicit hp
  refine ⟨c,hc,?_⟩
  intro n hn
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  obtain ⟨α,hα⟩ := exists_alphaRoot (by linarith : 1 < p) (show 1 < (n:ℝ)+1 by linarith)
  exact apply_const hp hn hα (ht n hn α hα)

