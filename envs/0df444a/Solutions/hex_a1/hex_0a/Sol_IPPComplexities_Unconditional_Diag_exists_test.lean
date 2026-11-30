-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.exists_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:47.760134+00:00
-- url     : https://prove2.me/submissions/9c2c8c22-cd6d-49ca-8b0a-7985d2e01956

import Definitions.hex_d1.hex_07.Def_IPPComplexities_Unconditional_DiagAlg
namespace IPPComplexities.Unconditional.Diag
namespace Count
def mask (A : Finset ℕ) : ℕ := ∑ i ∈ A, 2 ^ i
lemma bit_eq_one_iff (S x : ℕ) : bit S x = 1 ↔ S.testBit x = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp [bit]
lemma bit_mask (A : Finset ℕ) (x : ℕ) : bit (mask A) x = 1 ↔ x ∈ A := by
  rw [bit_eq_one_iff, ← Nat.mem_bitIndices, ← List.mem_toFinset]
  have : (mask A).bitIndices.toFinset = A := Finset.toFinset_bitIndices_sum_two_pow A
  rw [this]
lemma mask_lt (A : Finset ℕ) (n : ℕ) (hA : A ⊆ Finset.range (2 ^ n)) : mask A < 2 ^ 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have h' : (mask A).testBit i = true := by simpa using h
  rw [← bit_eq_one_iff, bit_mask] at h'
  have := Finset.mem_range.1 (hA h')
  omega
lemma desc_mul_pow_le (M N : ℕ) (h : M ≤ N) (m : ℕ) :
    M.descFactorial m * N ^ m ≤ N.descFactorial m * M ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hk : (M - k) * N ≤ (N - k) * M := by
      rcases le_or_gt k M with hkM | hkM
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hkM
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : k + a - k = a := by omega
        have e2 : k + a + b - k = a + b := by omega
        rw [e1, e2]; nlinarith
      · rw [Nat.sub_eq_zero_of_le hkM.le]; simp
    calc (M - k) * M.descFactorial k * (N ^ k * N)
        = (M.descFactorial k * N ^ k) * ((M - k) * N) := by ring
      _ ≤ (N.descFactorial k * M ^ k) * ((N - k) * M) := Nat.mul_le_mul ih hk
      _ = (N - k) * N.descFactorial k * (M ^ k * M) := by ring
lemma choose_mul_pow_le (M N m : ℕ) (h : M ≤ N) :
    M.choose m * N ^ m ≤ N.choose m * M ^ m := by
  have key := desc_mul_pow_le M N h m
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
  have hf := Nat.factorial_pos m
  have : m.factorial * (M.choose m * N ^ m) ≤ m.factorial * (N.choose m * M ^ m) := by
    simpa [mul_assoc] using key
  exact Nat.le_of_mul_le_mul_left this hf
lemma arith (n : ℕ) (hn : 208 ≤ n) :
    codeLen n + (n / 4 + n / 2) * 2 ^ (n / 4) < n * 2 ^ (n / 4) := by
  unfold codeLen samples slots width dep
  set d := n / 16 with hd
  have hd1 : 16 * d ≤ n := by omega
  have hd2 : n < 16 * d + 16 := by omega
  have hd13 : 13 ≤ d := by omega
  set X := 2 ^ d with hXdef
  have hdX : d + 1 ≤ X := Nat.lt_two_pow_self
  have hX : 8192 ≤ X := by
    have : 2 ^ 13 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd13
    simpa [hXdef] using this
  have hs : 2 ^ (d + 1) = 2 * X := by rw [pow_succ]; ring
  rw [hs]
  have h1 : n + 2 * X + 1 ≤ 18 * X := by omega
  have h2 : n + 3 ≤ 18 * X := by omega
  have hl : 256 * (n + 2 * X + 1) * (2 * X) * (n + 3) ≤ 256 * (18 * X) * (2 * X) * (18 * X) := by
    apply Nat.mul_le_mul _ h2
    apply Nat.mul_le_mul _ le_rfl
    exact Nat.mul_le_mul le_rfl h1
  have hm : X ^ 4 ≤ 2 ^ (n / 4) := by
    rw [hXdef, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 52 ≤ n / 4 := by omega
  have hmain : 256 * (18 * X) * (2 * X) * (18 * X) < n / 4 * 2 ^ (n / 4) := by
    have e : 256 * (18 * X) * (2 * X) * (18 * X) = 165888 * X ^ 3 := by ring
    rw [e]
    have hX3 : 0 < X ^ 3 := by positivity
    calc 165888 * X ^ 3 < 52 * X * X ^ 3 := by nlinarith
      _ = 52 * X ^ 4 := by ring
      _ ≤ n / 4 * 2 ^ (n / 4) := Nat.mul_le_mul hq hm
  have hb : n / 4 + n / 2 + n / 4 ≤ n := by omega
  have : (n / 4 + n / 2 + n / 4) * 2 ^ (n / 4) ≤ n * 2 ^ (n / 4) := Nat.mul_le_mul hb le_rfl
  nlinarith
lemma key_ineq (n : ℕ) (hn : 208 ≤ n) :
    2 ^ codeLen n * (capSize n).choose (setSize n) < (2 ^ n).choose (setSize n) := by
  set m := setSize n
  set M := capSize n
  set N := 2 ^ n
  have hMN : M ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmN : m ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < N.choose m := Nat.choose_pos hmN
  have hpow : 2 ^ codeLen n * M ^ m < N ^ m := by
    have e1 : M ^ m = 2 ^ ((n / 4 + n / 2) * m) := by
      simp only [M, capSize, ← pow_mul]
    have e2 : N ^ m = 2 ^ (n * m) := by simp only [N, ← pow_mul]
    rw [e1, e2, ← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (arith n hn)
  have hc := choose_mul_pow_le M N m hMN
  have : 2 ^ codeLen n * M.choose m * N ^ m < N.choose m * N ^ m := by
    calc 2 ^ codeLen n * M.choose m * N ^ m = 2 ^ codeLen n * (M.choose m * N ^ m) := by ring
      _ ≤ 2 ^ codeLen n * (N.choose m * M ^ m) := Nat.mul_le_mul le_rfl hc
      _ = N.choose m * (2 ^ codeLen n * M ^ m) := by ring
      _ < N.choose m * N ^ m := Nat.mul_lt_mul_of_pos_left hpow hpos
  exact Nat.lt_of_mul_lt_mul_right this
end Count
open _root_.IPPComplexities.Unconditional.Diag.Count in
theorem _root_.solution : ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∃ S < 2 ^ 2 ^ n, Test n S := by
  refine ⟨208, fun n hn => ?_⟩
  classical
  let U := Finset.range (2 ^ n)
  let D : ℕ → Finset ℕ := fun r => U.filter (fun x => inD n r x)
  have hD : ∀ r, dCard n r = (D r).card := by
    intro r; unfold dCard; congr 1
  let R := (Finset.range (2 ^ codeLen n)).filter (fun r => dCard n r ≤ capSize n)
  let Bad := R.biUnion (fun r => (D r).powersetCard (setSize n))
  have hcard : Bad.card < (U.powersetCard (setSize n)).card := by
    calc Bad.card ≤ ∑ r ∈ R, ((D r).powersetCard (setSize n)).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ R, (capSize n).choose (setSize n) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [Finset.card_powersetCard]
          apply Nat.choose_le_choose
          rw [← hD]; exact (Finset.mem_filter.1 hr).2
      _ = R.card * (capSize n).choose (setSize n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ codeLen n * (capSize n).choose (setSize n) := by
          apply Nat.mul_le_mul _ le_rfl
          calc R.card ≤ (Finset.range (2 ^ codeLen n)).card := Finset.card_filter_le _ _
            _ = 2 ^ codeLen n := Finset.card_range _
      _ < (2 ^ n).choose (setSize n) := key_ineq n hn
      _ = (U.powersetCard (setSize n)).card := by rw [Finset.card_powersetCard, Finset.card_range]
  obtain ⟨A, hA, hAnot⟩ : ∃ A ∈ U.powersetCard (setSize n), A ∉ Bad := by
    by_contra h
    push Not at h
    exact absurd (Finset.card_le_card h) (not_le.2 hcard)
  obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.1 hA
  refine ⟨mask A, mask_lt A n hAU, ?_, ?_⟩
  · unfold popcount
    have : (Finset.range (2 ^ n)).filter (fun x => bit (mask A) x = 1) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, bit_mask]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨Finset.mem_range.1 (hAU h), h⟩
    rw [this, hAc]
  · intro r hr ⟨hc, hsub⟩
    apply hAnot
    refine Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hc⟩, ?_⟩
    refine Finset.mem_powersetCard.2 ⟨?_, hAc⟩
    intro x hx
    have hxU := hAU hx
    refine Finset.mem_filter.2 ⟨hxU, hsub x (Finset.mem_range.1 hxU) ((bit_mask A x).2 hx)⟩
end IPPComplexities.Unconditional.Diag
