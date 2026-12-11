-- Prove2me | solution 2 for ParityEntropyCodeV3.linear_code_signed_indicator_exact_rayleigh
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:42:35.745634+00:00
-- url     : https://prove2.me/submissions/4226743e-a64c-4197-a5cb-5e3345fa0fb3

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Theorems.hex_d2.hex_5a.Thm_ParityEntropyCodeV3_sumRange_add
import Theorems.hex_92.hex_5d.Thm_ParityEntropyCodeV3_sumRange_congr
import Theorems.hex_3f.hex_f9.Thm_ParityEntropyCodeV3_sumRange_flip_bijection
import Theorems.hex_ba.hex_47.Thm_ParityEntropyCodeV3_sumRange_mul_left

open ParityEntropyCodeV3

theorem solution
    (n : Nat) (rho : Nat -> Int) (q p pow2r : Int) (inC inC0 : Nat -> Bool)
    (hsub : ∀ x, x < 2 ^ n -> inC0 x = true -> inC x = true)
    (hdist : ∀ x i, x < 2 ^ n -> i < n -> inC x = true -> inC (x ^^^ (1 <<< i)) = false)
    (hbal : sumRange (2 ^ n) (fun x => signedSubcodeInd inC inC0 x) = 0)
    (hR : 0 < totalRateSum rho n) (hp0 : 0 < p) (hpq : p < q) (hpow : 2 ≤ pow2r) :
    let W := (q - p) + p * pow2r
    let D := 2 * (q - p) + p * pow2r
    let R := totalRateSum rho n
    let cardC := sumRange (2 ^ n) (fun x => if inC x then 1 else 0)
    let microMean := sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x)
    let microVar := sumRange (2 ^ n) (fun x =>
      codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x))
    let microDir2 := microCodeDir2Prefix n rho q p pow2r inC inC0 n
    (0 < W) ∧ (0 < D) ∧
    (microMean = 0) ∧
    (microVar = W * cardC) ∧
    (∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) = D) ∧
    (microDir2 = 2 * R * (q - p) * microVar) ∧
    ((R * (q - p)) * (p * pow2r) < (R * (q - p)) * D) ∧
    (pow2r = 2 -> D = 2 * q) := by
  have hmean : sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x) = 0 := by
    have hrew : sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x) =
        ((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => signedSubcodeInd inC inC0 x) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro x hx
      unfold codeWeight signedSubcodeInd
      cases hc0 : inC0 x
      · cases hc : inC x <;> simp
      · have hc : inC x = true := hsub x hx hc0
        simp [hc]
    rw [hrew, hbal, Int.mul_zero]
  have hvar : sumRange (2 ^ n) (fun x =>
      codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x)) =
      ((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => if inC x then 1 else 0) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro x hx
    unfold codeWeight signedSubcodeInd
    cases hc0 : inC0 x
    · cases hc : inC x <;> simp
    · have hc : inC x = true := hsub x hx hc0
      simp [hc]
  have hpairD : ∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) =
        2 * (q - p) + p * pow2r := by
    intro x i hx hi hcx
    have hcy : inC (x ^^^ (1 <<< i)) = false := hdist x i hx hi hcx
    unfold codeWeight
    simp [hcx, hcy]; omega
  have hdir_coord : ∀ i, i < n ->
      sumRange (2 ^ n) (fun x =>
        let y := x ^^^ (1 <<< i)
        let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
        codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d)) =
      2 * (q - p) * (((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => if inC x then 1 else 0)) := by
    intro i hi
    have hpt : ∀ x, x < 2 ^ n ->
        (let y := x ^^^ (1 <<< i)
         let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
         codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d)) =
        ((q - p) * ((q - p) + p * pow2r)) *
          ((if inC x then (1 : Int) else 0) + (if inC (x ^^^ (1 <<< i)) then (1 : Int) else 0)) := by
      intro x hx
      have hy_lt : x ^^^ (1 <<< i) < 2 ^ n := by
        have hi_lt : 1 <<< i < 2 ^ n := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hi
        exact Nat.xor_lt_two_pow hx hi_lt
      cases hcx : inC x
      · cases hcy : inC (x ^^^ (1 <<< i))
        · have hx0 : inC0 x = false := by
            cases h : inC0 x
            · rfl
            · have := hsub x hx h; rw [this] at hcx; contradiction
          have hy0 : inC0 (x ^^^ (1 <<< i)) = false := by
            cases h : inC0 (x ^^^ (1 <<< i))
            · rfl
            · have := hsub _ hy_lt h; rw [this] at hcy; contradiction
          simp [signedSubcodeInd, hcx, hcy, hx0, hy0]
        · have hx0 : inC0 x = false := by
            cases h : inC0 x
            · rfl
            · have := hsub x hx h; rw [this] at hcx; contradiction
          unfold codeWeight signedSubcodeInd
          cases hy0 : inC0 (x ^^^ (1 <<< i)) <;> simp [hcx, hcy, hx0, hy0]
      · have hcy : inC (x ^^^ (1 <<< i)) = false := hdist x i hx hi hcx
        have hy0 : inC0 (x ^^^ (1 <<< i)) = false := by
          cases h : inC0 (x ^^^ (1 <<< i))
          · rfl
          · have := hsub _ hy_lt h; rw [this] at hcy; contradiction
        unfold codeWeight signedSubcodeInd
        cases hx0 : inC0 x <;> simp [hcx, hcy, hy0] <;> grind
    rw [sumRange_congr (2 ^ n) _ _ hpt, sumRange_mul_left, sumRange_add]
    rw [sumRange_flip_bijection n i hi (fun x => if inC x then (1 : Int) else 0)]
    grind
  have hdir : ∀ k, k ≤ n ->
      microCodeDir2Prefix n rho q p pow2r inC inC0 k =
        2 * totalRateSum rho k * (q - p) *
          (((q - p) + p * pow2r) * sumRange (2 ^ n) (fun x => if inC x then 1 else 0)) := by
    intro k hk
    induction k with
    | zero => simp [microCodeDir2Prefix, totalRateSum]
    | succ j ih =>
      simp only [microCodeDir2Prefix, totalRateSum]
      rw [ih (by omega), hdir_coord j (by omega)]
      grind
  have hW_pos : 0 < (q - p) + p * pow2r := by
    have : 0 < p * pow2r := Int.mul_pos hp0 (by omega)
    omega
  have hD_pos : 0 < 2 * (q - p) + p * pow2r := by
    have : 0 < p * pow2r := Int.mul_pos hp0 (by omega)
    omega
  refine ⟨hW_pos, hD_pos, hmean, hvar, hpairD, ?_, ?_, ?_⟩
  · rw [hvar, hdir n (Nat.le_refl n)]
  · have hpos : 0 < totalRateSum rho n * (q - p) := Int.mul_pos hR (by omega)
    have : 0 < totalRateSum rho n * (q - p) * (2 * (q - p)) := Int.mul_pos hpos (by omega)
    grind
  · intro h2; subst h2; omega
