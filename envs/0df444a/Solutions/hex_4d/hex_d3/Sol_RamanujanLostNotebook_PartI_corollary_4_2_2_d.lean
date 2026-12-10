-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_2_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:32:36.788731+00:00
-- url     : https://prove2.me/submissions/1bcfc14f-a839-4499-9b60-3c75ddb3741a

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_d`

Title: Zero u coefficient at index 23.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 4000000 in
theorem solution  :
    ch04U 23 = 0 := by
  let X : Polynomial ℤ := Polynomial.X
  let G (k : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range 24, X ^ (k * j)
  let F (k : ℕ) : Polynomial ℤ :=
    if k % 5 = 0 then 1 else
      if k % 5 = 1 ∨ k % 5 = 4 then 1 - X ^ k else G k
  let P (k : ℕ) : Polynomial ℤ :=
    ∏ i ∈ Finset.Icc 1 k, F i
  -- Equality through degree 23, witnessed by an explicit polynomial tail.
  let M (A B : Polynomial ℤ) : Prop :=
    ∃ R : Polynomial ℤ, A = B + X ^ 24 * R
  have hstep (k : ℕ) : P (k + 1) = P k * F (k + 1) := by
    have hi : Finset.Icc 1 (k + 1) =
        insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    dsimp only [P]
    rw [hi, Finset.prod_insert hn, mul_comm]
  have hgeom (k n : ℕ) :
      (∑ j ∈ Finset.range n, X ^ (k * j)) * (1 - X ^ k) =
        1 - X ^ (k * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_succ, pow_add]
      ring
  have hnext (k : ℕ) {A B : Polynomial ℤ}
      (hA : M (P k) A) (hB : M (A * F (k + 1)) B) :
      M (P (k + 1)) B := by
    obtain ⟨U, hU⟩ := hA
    obtain ⟨V, hV⟩ := hB
    refine ⟨V + U * F (k + 1), ?_⟩
    rw [hstep, hU]
    calc
      (A + X ^ 24 * U) * F (k + 1) =
          A * F (k + 1) + X ^ 24 * (U * F (k + 1)) := by ring
      _ = _ := by rw [hV]; ring
  -- For a reciprocal factor, verify the short certificate by multiplying
  -- by 1 - X^k; the full geometric sum is handled by hgeom.
  have hnextDen (k : ℕ) {A B : Polynomial ℤ}
      (hA : M (P k) A)
      (hF : F (k + 1) = G (k + 1))
      (hB : M A (B * (1 - X ^ (k + 1)))) :
      M (P (k + 1)) B := by
    apply hnext k hA
    obtain ⟨V, hV⟩ := hB
    have he : (k + 1) * 24 = 24 + k * 24 := by omega
    have hg : (1 - X ^ (k + 1)) * F (k + 1) =
        1 - X ^ 24 * X ^ (k * 24) := by
      calc
        (1 - X ^ (k + 1)) * F (k + 1) =
            F (k + 1) * (1 - X ^ (k + 1)) := mul_comm _ _
        _ = 1 - X ^ ((k + 1) * 24) := by
          rw [hF]
          exact hgeom (k + 1) 24
        _ = _ := by rw [he, pow_add]
    refine ⟨V * F (k + 1) - B * X ^ (k * 24), ?_⟩
    calc
      A * F (k + 1) =
          B * ((1 - X ^ (k + 1)) * F (k + 1)) +
            X ^ 24 * (V * F (k + 1)) := by rw [hV]; ring
      _ = _ := by rw [hg]; ring
  let Q0 : Polynomial ℤ := 1
  have h0 : M (P 0) Q0 := by
    have he : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    refine ⟨0, ?_⟩
    simp [P, Q0, he]
  let Q1 : Polynomial ℤ := 1 - X
  have h1 : M (P 1) Q1 := by
    apply hnext 0 h0
    refine ⟨(0), ?_⟩
    have hf : F 1 = 1 - X ^ 1 := by norm_num [F]
    rw [hf] <;> dsimp only [Q0, Q1] <;> ring
  let Q2 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 7 + X ^ 8 - X ^ 9 + X ^ 10 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 15 + X ^ 16 - X ^ 17 + X ^ 18 - X ^ 19 + X ^ 20 - X ^ 21 + X ^ 22 - X ^ 23
  have h2 : M (P 2) Q2 := by
    refine hnextDen 1 (A := Q1) (B := Q2) h1 (by norm_num [F]) ?_
    refine ⟨(1 - X), ?_⟩
    dsimp only [Q1, Q2]
    ring
  let Q3 : Polynomial ℤ := 1 - X + X ^ 2 + X ^ 6 - X ^ 7 + X ^ 8 + X ^ 12 - X ^ 13 + X ^ 14 + X ^ 18 - X ^ 19 + X ^ 20
  have h3 : M (P 3) Q3 := by
    refine hnextDen 2 (A := Q2) (B := Q3) h2 (by norm_num [F]) ?_
    refine ⟨(0), ?_⟩
    dsimp only [Q2, Q3]
    ring
  let Q4 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 7 + X ^ 8 - X ^ 10 + X ^ 11 - X ^ 13 + X ^ 14 - X ^ 16 + X ^ 17 - X ^ 19 + X ^ 20 - X ^ 22 + X ^ 23
  have h4 : M (P 4) Q4 := by
    apply hnext 3 h3
    refine ⟨(-1), ?_⟩
    have hf : F 4 = 1 - X ^ 4 := by norm_num [F]
    rw [hf] <;> dsimp only [Q3, Q4] <;> ring
  have h5 : M (P 5) Q4 := by
    apply hnext 4 h4
    refine ⟨0, ?_⟩
    have hf : F 5 = 1 := by norm_num [F]
    rw [hf] <;> simp
  let Q6 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6
  have h6 : M (P 6) Q6 := by
    apply hnext 5 h5
    refine ⟨(X - X ^ 2 + X ^ 4 - X ^ 5), ?_⟩
    have hf : F 6 = 1 - X ^ 6 := by norm_num [F]
    rw [hf] <;> dsimp only [Q4, Q6] <;> ring
  let Q7 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 - X ^ 13 + X ^ 14 - X ^ 15 + X ^ 16 - X ^ 18 + X ^ 19 - X ^ 20 + X ^ 21 - X ^ 22 + X ^ 23
  have h7 : M (P 7) Q7 := by
    refine hnextDen 6 (A := Q6) (B := Q7) h6 (by norm_num [F]) ?_
    refine ⟨(-X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6), ?_⟩
    dsimp only [Q6, Q7]
    ring
  let Q8 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 + X ^ 10 - X ^ 11 + X ^ 16 - X ^ 20 + X ^ 21 - X ^ 22 + X ^ 23
  have h8 : M (P 8) Q8 := by
    refine hnextDen 7 (A := Q7) (B := Q8) h7 (by norm_num [F]) ?_
    refine ⟨(1 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7), ?_⟩
    dsimp only [Q7, Q8]
    ring
  let Q9 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 2 * X ^ 11 + X ^ 13 - X ^ 14 + X ^ 15 - X ^ 19 + X ^ 21 - X ^ 22 + X ^ 23
  have h9 : M (P 9) Q9 := by
    apply hnext 8 h8
    refine ⟨(-X + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 8), ?_⟩
    have hf : F 9 = 1 - X ^ 9 := by norm_num [F]
    rw [hf] <;> dsimp only [Q8, Q9] <;> ring
  have h10 : M (P 10) Q9 := by
    apply hnext 9 h9
    refine ⟨0, ?_⟩
    have hf : F 10 = 1 := by norm_num [F]
    rw [hf] <;> simp
  let Q11 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + X ^ 12 - X ^ 14 + 2 * X ^ 15 - X ^ 16 + X ^ 17 - X ^ 18 - X ^ 19 + X ^ 20 - X ^ 21 + X ^ 22 + X ^ 23
  have h11 : M (P 11) Q11 := by
    apply hnext 10 h10
    refine ⟨(-1 + X - X ^ 2 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 10), ?_⟩
    have hf : F 11 = 1 - X ^ 11 := by norm_num [F]
    rw [hf] <;> dsimp only [Q9, Q11] <;> ring
  let Q12 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - X ^ 13 + 2 * X ^ 15 - 2 * X ^ 16 + 2 * X ^ 17 - 2 * X ^ 18 + X ^ 20 - 2 * X ^ 21 + 3 * X ^ 22 - 2 * X ^ 23
  have h12 : M (P 12) Q12 := by
    refine hnextDen 11 (A := Q11) (B := Q12) h11 (by norm_num [F]) ?_
    refine ⟨(2 - X + 2 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 6 + X ^ 8 - 2 * X ^ 9 + 3 * X ^ 10 - 2 * X ^ 11), ?_⟩
    dsimp only [Q11, Q12]
    ring
  let Q13 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - X ^ 14 + 3 * X ^ 15 - 2 * X ^ 16 + X ^ 17 - X ^ 18 - X ^ 19 + 2 * X ^ 20 - 2 * X ^ 21 + 2 * X ^ 22
  have h13 : M (P 13) Q13 := by
    refine hnextDen 12 (A := Q12) (B := Q13) h12 (by norm_num [F]) ?_
    refine ⟨(-3 + 2 * X - X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 + X ^ 6 - X ^ 7 - X ^ 8 + 2 * X ^ 9 - 2 * X ^ 10 + 2 * X ^ 11), ?_⟩
    dsimp only [Q12, Q13]
    ring
  let Q14 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 3 * X ^ 16 + X ^ 17 - 2 * X ^ 19 + 3 * X ^ 20 - 3 * X ^ 21 + 2 * X ^ 22 + X ^ 23
  have h14 : M (P 14) Q14 := by
    apply hnext 13 h13
    refine ⟨(-2 + 3 * X - 2 * X ^ 2 + X ^ 4 - 3 * X ^ 5 + 2 * X ^ 6 - X ^ 7 + X ^ 8 + X ^ 9 - 2 * X ^ 10 + 2 * X ^ 11 - 2 * X ^ 12), ?_⟩
    have hf : F 14 = 1 - X ^ 14 := by norm_num [F]
    rw [hf] <;> dsimp only [Q13, Q14] <;> ring
  have h15 : M (P 15) Q14 := by
    apply hnext 14 h14
    refine ⟨0, ?_⟩
    have hf : F 15 = 1 := by norm_num [F]
    rw [hf] <;> simp
  let Q16 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 2 * X ^ 17 - X ^ 18 - 2 * X ^ 19 + 4 * X ^ 20 - 4 * X ^ 21 + 3 * X ^ 22
  have h16 : M (P 16) Q16 := by
    apply hnext 15 h15
    refine ⟨(X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 6 - 4 * X ^ 7 + 3 * X ^ 8 - X ^ 9 + 2 * X ^ 11 - 3 * X ^ 12 + 3 * X ^ 13 - 2 * X ^ 14 - X ^ 15), ?_⟩
    have hf : F 16 = 1 - X ^ 16 := by norm_num [F]
    rw [hf] <;> dsimp only [Q14, Q16] <;> ring
  let Q17 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 3 * X ^ 17 - 2 * X ^ 18 - X ^ 19 + 4 * X ^ 20 - 5 * X ^ 21 + 4 * X ^ 22 - X ^ 23
  have h17 : M (P 17) Q17 := by
    refine hnextDen 16 (A := Q16) (B := Q17) h16 (by norm_num [F]) ?_
    refine ⟨(1 - X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 7 + 4 * X ^ 8 - 4 * X ^ 9 + 3 * X ^ 10 - 2 * X ^ 11 - X ^ 12 + 4 * X ^ 13 - 5 * X ^ 14 + 4 * X ^ 15 - X ^ 16), ?_⟩
    dsimp only [Q16, Q17]
    ring
  let Q18 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 3 * X ^ 17 - X ^ 18 - 2 * X ^ 19 + 5 * X ^ 20 - 5 * X ^ 21 + 3 * X ^ 22
  have h18 : M (P 18) Q18 := by
    refine hnextDen 17 (A := Q17) (B := Q18) h17 (by norm_num [F]) ?_
    refine ⟨(-1 + X - X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 10 + 3 * X ^ 11 - X ^ 12 - 2 * X ^ 13 + 5 * X ^ 14 - 5 * X ^ 15 + 3 * X ^ 16), ?_⟩
    dsimp only [Q17, Q18]
    ring
  let Q19 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 3 * X ^ 17 - X ^ 18 - 3 * X ^ 19 + 6 * X ^ 20 - 6 * X ^ 21 + 3 * X ^ 22 + X ^ 23
  have h19 : M (P 19) Q19 := by
    apply hnext 18 h18
    refine ⟨(-1 + X - X ^ 2 + X ^ 4 - 2 * X ^ 5 + 3 * X ^ 6 - 2 * X ^ 7 + 2 * X ^ 9 - 4 * X ^ 10 + 4 * X ^ 11 - 3 * X ^ 12 + X ^ 13 + 2 * X ^ 14 - 5 * X ^ 15 + 5 * X ^ 16 - 3 * X ^ 17), ?_⟩
    have hf : F 19 = 1 - X ^ 19 := by norm_num [F]
    rw [hf] <;> dsimp only [Q18, Q19] <;> ring
  have h20 : M (P 20) Q19 := by
    apply hnext 19 h19
    refine ⟨0, ?_⟩
    have hf : F 20 = 1 := by norm_num [F]
    rw [hf] <;> simp
  let Q21 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 3 * X ^ 17 - X ^ 18 - 3 * X ^ 19 + 6 * X ^ 20 - 7 * X ^ 21 + 4 * X ^ 22
  have h21 : M (P 21) Q21 := by
    apply hnext 20 h20
    refine ⟨(X - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 6 - 2 * X ^ 7 + 3 * X ^ 8 - 2 * X ^ 9 + 2 * X ^ 11 - 4 * X ^ 12 + 4 * X ^ 13 - 3 * X ^ 14 + X ^ 15 + 3 * X ^ 16 - 6 * X ^ 17 + 6 * X ^ 18 - 3 * X ^ 19 - X ^ 20), ?_⟩
    have hf : F 21 = 1 - X ^ 21 := by norm_num [F]
    rw [hf] <;> dsimp only [Q19, Q21] <;> ring
  let Q22 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 3 * X ^ 17 - X ^ 18 - 3 * X ^ 19 + 6 * X ^ 20 - 7 * X ^ 21 + 5 * X ^ 22 - X ^ 23
  have h22 : M (P 22) Q22 := by
    refine hnextDen 21 (A := Q21) (B := Q22) h21 (by norm_num [F]) ?_
    refine ⟨(1 - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5 - X ^ 7 + 2 * X ^ 8 - 3 * X ^ 9 + 2 * X ^ 10 - 2 * X ^ 12 + 4 * X ^ 13 - 4 * X ^ 14 + 3 * X ^ 15 - X ^ 16 - 3 * X ^ 17 + 6 * X ^ 18 - 7 * X ^ 19 + 5 * X ^ 20 - X ^ 21), ?_⟩
    dsimp only [Q21, Q22]
    ring
  let Q23 : Polynomial ℤ := 1 - X + X ^ 2 - X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 - X ^ 9 + 2 * X ^ 10 - 3 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 14 + 4 * X ^ 15 - 4 * X ^ 16 + 3 * X ^ 17 - X ^ 18 - 3 * X ^ 19 + 6 * X ^ 20 - 7 * X ^ 21 + 5 * X ^ 22
  have h23 : M (P 23) Q23 := by
    refine hnextDen 22 (A := Q22) (B := Q23) h22 (by norm_num [F]) ?_
    refine ⟨(-1 + X - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 - X ^ 8 + 2 * X ^ 9 - 3 * X ^ 10 + 2 * X ^ 11 - 2 * X ^ 13 + 4 * X ^ 14 - 4 * X ^ 15 + 3 * X ^ 16 - X ^ 17 - 3 * X ^ 18 + 6 * X ^ 19 - 7 * X ^ 20 + 5 * X ^ 21), ?_⟩
    dsimp only [Q22, Q23]
    ring
  obtain ⟨R, hR⟩ := h23
  unfold ch04U
  change (P 23).coeff 23 = 0
  rw [hR]
  norm_num [Q23, X, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_mul']
