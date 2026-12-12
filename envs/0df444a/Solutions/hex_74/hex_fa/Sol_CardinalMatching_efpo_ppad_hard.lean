-- Prove2me | solution 1 for CardinalMatching.efpo_ppad_hard
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:12:37.509422+00:00
-- url     : https://prove2.me/submissions/b91301f5-9836-4a73-9e15-d1c78a522700
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bb.hex_eb.Thm_CardinalMatching_modified_market_algorithms
import Theorems.hex_81.hex_4e.Thm_CardinalMatching_theorem_24
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Definitions.hex_3e.hex_e2.Def_CardinalMatching_ApproxHZProblem

open CardinalMatching

private lemma accuracy (n : ℕ) (hn : 1 ≤ n) :
    (n ≤ 3 → (2:ℝ)/3 ≤ (n:ℝ) ^ (-(1/8:ℝ))) ∧
    (4 ≤ n → 3/(n:ℝ) ≤ (n:ℝ) ^ (-(1/8:ℝ))) := by
  have hp : 0 < (n : ℝ) := by positivity
  have he : ((n:ℝ) ^ (-(1/8:ℝ))) ^ 8 = (n:ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hp.le, show -(1/8:ℝ) * ↑(8:ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
  constructor
  · intro h
    have h' : (n:ℝ) ≤ 3 := by exact_mod_cast h
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [he, ← one_div, le_div_iff₀ hp]
    linarith
  · intro h
    have h' : (4:ℝ) ≤ n := by exact_mod_cast h
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
    rw [he, div_pow, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^8),
        pow_succ (n:ℝ) 7, mul_comm _ (n:ℝ), ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    exact le_trans (by norm_num : (3:ℝ)^8 ≤ 4^7) (pow_le_pow_left₀ (by norm_num) h' 7)

private lemma uniform_small {n : ℕ} (hn : 1 ≤ n) (hs : n ≤ 3)
    (u : Fin n → Fin n → ℝ) (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) :
    IsApproxHZ u ((n:ℝ) ^ (-(1/8:ℝ))) (fun _ _ => 1 / (n:ℝ)) (fun _ => 0) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hε := (accuracy n hn).1 hs
  have sum1 : ∑ _j : Fin n, (1:ℝ) / n = 1 := by
    simp [nsmul_eq_mul, hp.ne']
  have range : 1 - (n:ℝ) ^ (-(1/8:ℝ)) ≤ ∑ _j : Fin n, (1:ℝ)/n ∧
      ∑ _j : Fin n, (1:ℝ)/n ≤ 1 := by rw [sum1]; constructor <;> linarith
  refine ⟨fun _ _ => by positivity, fun _ => le_rfl, fun _ => range,
    fun _ => range, fun _ => by simp, ?_⟩
  intro i
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (u i)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨u i j, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨fun l => if l = j then 1 else 0, fun l => by dsimp; split <;> norm_num,
      by simp, by simp, by simp⟩
  · rintro _ ⟨y, hy, hys, -, rfl⟩
    calc
      _ ≤ ∑ l, u i j * y l := Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_right (hj l hl) (hy l)
      _ = _ := by rw [← Finset.mul_sum, hys, mul_one]
  · have hl : (1:ℝ)/3 ≤ 1/n := one_div_le_one_div_of_le hp (by exact_mod_cast hs)
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => u i l * (1/(n:ℝ)))
      (fun l _ => mul_nonneg (hu i l).1 (by positivity)) (Finset.mem_univ j))
    linarith [(hu i j).2, mul_le_mul_of_nonneg_left hl (hu i j).1]

theorem solution (Q : TetrisHard.Rows.SearchProblem)
    (hQ : ∀ c : ℝ, 0 < c → SearchReduces Q (ApproxHZProblem c)) :
    SearchReduces Q EFPO := by
  apply ConstrSOSP.searchReduces_trans Q _ EFPO (hQ (1/8) (by norm_num))
  obtain ⟨F, G, hF, hG, h⟩ := modified_market_algorithms
  refine ⟨F, G, hF, hG, ?_⟩
  rintro _ ⟨n, u, hn, hu, rfl⟩
  obtain ⟨hv, ht⟩ := h n u hn hu
  refine ⟨hv, fun t hanswer => ?_⟩
  obtain ⟨y, r, hout, hcase⟩ := ht t hanswer
  refine ⟨n, u, y, r, rfl, hout, ?_⟩
  rcases hcase with ⟨hs, hy, hr⟩ | ⟨P, x, α, p, q, hn4, hu', hC, hR, he, hy, hr⟩
  · simp only [hy, hr, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_zero]
    apply uniform_small hn hs
    intro i j
    exact_mod_cast hu i j
  · rw [hy, hr, ← hu']
    obtain ⟨hx, hp, ha, hb, hc, hd⟩ := theorem_24 P x α p q hC hR he
    have hle := (accuracy n hn).2 hn4
    refine ⟨hx, hp, fun i => ⟨(sub_le_sub_left hle _).trans (ha i).1, (ha i).2⟩,
      fun j => ⟨(sub_le_sub_left hle _).trans (hb j).1, (hb j).2⟩, hc, fun i => ?_⟩
    obtain ⟨m, hm, hm'⟩ := hd i
    exact ⟨m, hm, (sub_le_sub_left hle _).trans hm'⟩
