-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.ball_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:47:18.150409+00:00
-- url     : https://prove2.me/submissions/1e4674b5-6c06-48da-8fb2-ae93e656f57d

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode
namespace IPPComplexities.Unconditional.Diag
namespace Ball
theorem pow_ineq (n : ℕ) (hn : 64 ≤ n) : 2 ^ (4 * n) ≤ 2 ^ (n / 2) * 15 ^ (n - n / 16) := by
  set a := n / 16 with ha
  set b := n % 16 with hb
  have hn' : n = 16 * a + b := by omega
  have hb16 : b < 16 := Nat.mod_lt _ (by norm_num)
  have ha4 : 4 ≤ a := by omega
  have h1 : n / 2 = 8 * a + b / 2 := by omega
  have h2 : n - n / 16 = 15 * a + b := by omega
  rw [h1, h2]
  have h3 : 2 ^ (4 * n) ≤ 2 ^ (8 * a + b / 2 + 58 * a + 3 * b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  refine h3.trans ?_
  have e1 : 2 ^ (8 * a + b / 2 + 58 * a + 3 * b) = 2 ^ (8 * a + b / 2) * ((2 ^ 58) ^ a * (2 ^ 3) ^ b) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have e2 : (15 : ℕ) ^ (15 * a + b) = (15 ^ 15) ^ a * 15 ^ b := by
    rw [← pow_mul, ← pow_add]
  rw [e1, e2]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left (by norm_num) a
  · exact Nat.pow_le_pow_left (by norm_num) b
theorem card_small_sets (n r : ℕ) (hr : r ≤ n) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ r)).card * 15 ^ (n - r)
      ≤ 16 ^ n := by
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  calc ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ r), 1 * 15 ^ (n - r)
      ≤ ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ r),
          1 ^ s.card * 15 ^ ((Finset.univ : Finset (Fin n)).card - s.card) := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [Finset.mem_filter] at hs
        simp only [one_mul, one_pow, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          1 ^ s.card * 15 ^ ((Finset.univ : Finset (Fin n)).card - s.card) := by
        rw [Finset.powerset_univ]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 16 ^ n := by
        rw [Finset.sum_pow_mul_eq_add_pow]; simp
end Ball
theorem _root_.solution : ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ y' : Input n,
    (Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16)).card ≤ 2 ^ (n / 2) := by
  refine ⟨64, fun n hn y' => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set r := n / 16 with hr
  have hinj : ((Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16))).card ≤
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ r)).card := by
    apply Finset.card_le_card_of_injOn (fun y => Finset.univ.filter (fun i => y i ≠ y' i))
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      unfold hamming at hy
      rw [div_le_iff₀ hnpos] at hy
      have h16 : 16 * (Finset.univ.filter (fun i => y i ≠ y' i)).card ≤ n := by
        have : ((16 * (Finset.univ.filter (fun i => y i ≠ y' i)).card : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      rw [hr, Nat.le_div_iff_mul_le (by norm_num)]; linarith
    · intro y _ z _ hyz
      funext i
      have := congrArg (fun s : Finset (Fin n) => i ∈ s) hyz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      cases hy : y i <;> cases hz : z i <;> cases hy' : y' i <;> simp_all
  have hcs := Ball.card_small_sets n r (by omega)
  have hp := Ball.pow_ineq n hn
  have h16 : (16 : ℕ) ^ n = 2 ^ (4 * n) := by rw [pow_mul]; norm_num
  have hpos : 0 < 15 ^ (n - r) := by positivity
  have : ((Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16))).card * 15 ^ (n - r)
      ≤ 2 ^ (n / 2) * 15 ^ (n - r) := by
    calc _ ≤ ((Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ r)).card * 15 ^ (n - r) :=
          Nat.mul_le_mul_right _ hinj
      _ ≤ 16 ^ n := hcs
      _ = 2 ^ (4 * n) := h16
      _ ≤ _ := hp
  exact Nat.le_of_mul_le_mul_right this hpos
end IPPComplexities.Unconditional.Diag
