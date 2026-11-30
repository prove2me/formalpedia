-- Prove2me | solution 1 for ThreeSumFuture.pooled_paired_cleanup_barrier
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T00:52:59.053516+00:00
-- url     : https://prove2.me/submissions/c0aa298b-7b91-447f-8030-e0301e85bd1d

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

public section

theorem solution (gamma h g cap bank query prime family depth : ℝ)
    (hgamma1 : 1 ≤ gamma) (hgamma2 : gamma ≤ 2)
    (hcap : g ≤ cap) (hfamily : |2 * prime - (h + g)| ≤ family)
    (hdepth : depth + cap ≤ 2 * prime)
    (hbank : 2 * (bank + family) < gamma * depth)
    (hquery : depth + 2 * (h + query - prime + family) < gamma * depth)
    (hfield : 2 * (prime + family) < gamma * depth)
    (hbase : depth + 2 * (h - prime + family) < gamma * depth) :
    2 * bank < gamma * h ∧ 2 * h - g + 2 * query < gamma * h ∧
      h + g < gamma * h ∧ 2 * h - g < gamma * h := by
  let difference := 2 * prime - (h + g)
  let excess := max 0 difference
  have hnonneg : 0 ≤ excess := le_max_left _ _
  have hrel : 2 * prime = h + g + difference := by dsimp [difference]; linarith
  have hpos : difference ≤ family := le_abs_self difference |>.trans hfamily
  have hneg : -difference ≤ family := neg_le_abs difference |>.trans hfamily
  have hf : excess ≤ family := max_le ((abs_nonneg difference).trans hfamily) hpos
  have hd : depth ≤ h + excess := by linarith [le_max_right (0 : ℝ) difference]
  have hqprice : excess ≤ 2 * family - difference :=
    max_le (by linarith [(abs_nonneg difference).trans hfamily]) (by linarith)
  have hfprice : 2 * excess ≤ 2 * family + difference := by
    change 2 * max 0 difference ≤ _
    by_cases hs : 0 ≤ difference
    · rw [max_eq_right hs]; linarith
    · rw [max_eq_left (le_of_not_ge hs)]; linarith
  have hg : 0 ≤ gamma := by linarith
  have hg1 : 0 ≤ gamma - 1 := by linarith
  have hpenalty : gamma * excess ≤ 2 * excess := by
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hgamma2 hnonneg)
  have he1 : gamma * depth ≤ gamma * (h + excess) := mul_le_mul_of_nonneg_left hd hg
  have he2 : (gamma - 1) * depth ≤ (gamma - 1) * (h + excess) :=
    mul_le_mul_of_nonneg_left hd hg1
  constructor
  · linarith [mul_add gamma h excess]
  constructor
  · linarith [mul_add (gamma - 1) h excess, sub_mul gamma 1 h,
      sub_mul gamma 1 excess]
  constructor
  · linarith [mul_add gamma h excess]
  · linarith [mul_add (gamma - 1) h excess, sub_mul gamma 1 h,
      sub_mul gamma 1 excess]
