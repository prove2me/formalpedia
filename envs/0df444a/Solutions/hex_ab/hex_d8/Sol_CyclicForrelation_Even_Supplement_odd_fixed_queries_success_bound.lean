-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.odd_fixed_queries_success_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:37:20.309292+00:00
-- url     : https://prove2.me/submissions/525acbf7-ed91-4bc4-aebf-1c02c9400574

import Theorems.hex_58.hex_8f.Thm_CyclicForrelation_Even_Supplement_odd_answers_factor
import Theorems.hex_d5.hex_f4.Thm_CyclicForrelation_Even_Supplement_cap_constant_ge_half
import Theorems.hex_c0.hex_a7.Thm_CyclicForrelation_Even_fixed_queries_success_bound

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε1 : ε < 1 / 2)
    (q : ℕ) (L : List (Fin (2 * m + 1) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    (((Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |g (L.map (fun p => oddPlantedTuple s.1 s.2.1 (fun _ => s.2.2) p.1 p.2)) -
          signValue s.2.2 * capConstant n| ≤ ε)).card : ℕ) : ℝ) ≤
      (1 / 2 + ((q : ℝ) / m) ^ m / (2 * (cubeSize n : ℝ) ^ (m - 1))) *
        (Fintype.card (MultiShiftSeed n m) : ℝ) := by
  classical
  obtain ⟨L', h, hlen, hfac⟩ := odd_answers_factor n m L
  have hc : 1 / 2 ≤ |capConstant n| := cap_constant_ge_half n
  have hcpos : 0 < |capConstant n| := by linarith
  have hc0 : capConstant n ≠ 0 := abs_pos.mp hcpos
  have key := fixed_queries_success_bound n m hm (2 * ε) (by linarith) q L' (hlen.trans hL)
    (fun a => g (h a) / capConstant n)
  refine le_trans ?_ key
  have hsub : Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |g (L.map (fun p => oddPlantedTuple s.1 s.2.1 (fun _ => s.2.2) p.1 p.2)) -
          signValue s.2.2 * capConstant n| ≤ ε) ⊆
      Finset.univ.filter (fun s : MultiShiftSeed n m =>
        |(fun a => g (h a) / capConstant n) (L'.map (fun p => constructionTwo s p.1 p.2)) -
          signValue s.2.2| ≤ 2 * ε) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs2 := hs.2
    rw [hfac] at hs2
    have hcon : (fun p : Fin (2 * m) × Cube n => constructionTwo s p.1 p.2) =
        (fun p => plantedTuple s.1 s.2.1 (fun _ => s.2.2) p.1 p.2) := rfl
    simp only [hcon]
    set x := g (h (L'.map (fun p => plantedTuple s.1 s.2.1 (fun _ => s.2.2) p.1 p.2)))
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hs2
    have heq : x / capConstant n - signValue s.2.2 =
        (x - signValue s.2.2 * capConstant n) / capConstant n := by
      field_simp
    rw [heq, abs_div, div_le_iff₀ hcpos]
    nlinarith
  exact_mod_cast Finset.card_le_card hsub
