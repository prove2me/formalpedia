-- Prove2me | solution 1 for CompetitionComplexity.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-17T08:44:38.154977+00:00
-- url     : https://prove2.me/submissions/203ed662-f7ce-49e3-8ca1-c827fbee9548

import Mathlib
import Definitions.hex_c1.hex_b6.Def_CompetitionComplexity_Recursion
import Definitions.hex_e4.hex_e0.Def_CompetitionComplexity_Gamma

open CompetitionComplexity

/-! Outline of Proposition 3 (Brustle–Correa–Dütting–Verdugo, p.17).

Method (paper p.17): reduce (a) and (b) to three one-index facts about the
ρ-sequence, proved from the recursion (9) plus `WellDef`, then do the product
algebra on `Yseq`. Holes: `rho_pos`, `rho_le_one`, `rho_decreasing`. -/

namespace P2MHole01_f962945f
theorem solution (ε : ℝ) (hε : (0 : ℝ) < ε) (n m j : ℕ) (hn : (2 : ℕ) ≤ n) (hm : (3 : ℕ) ≤ m)
  (hw : WellDef ε n m) (h1 : (1 : ℕ) ≤ j) (hj : j ≤ m) : (0 : ℝ) < rho ε n j := by
  cases j with
  | zero => exfalso; omega
  | succ j =>
    cases j with
    | zero =>
      norm_num [rho]
    | succ j =>
      rw [rho]
      apply Real.rpow_pos_of_pos
      have hbase : 0 < ((n : ℝ) - 1) * rho ε n (j + 1) ^ n - ε :=
        hw.2 (j + 2) (by omega) (by omega)
      positivity
end P2MHole01_f962945f

/-- Step 1: under `WellDef ε n m`, every `rho ε n j` with `1 ≤ j ≤ m` is strictly
positive. `rho 1 = 1`; for `j ≥ 2` the rpow base `((n−1)·rho (j−1)ⁿ − ε)/n` is `> 0`
by `WellDef` at `i = j` and `n ≥ 2 > 0`. -/
theorem rho_pos (ε : ℝ) (hε : 0 < ε) (n m j : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m)
    (hw : WellDef ε n m) (h1 : 1 ≤ j) (hj : j ≤ m) : 0 < rho ε n j := by
  (first | exact P2MHole01_f962945f.solution ε hε n m j hn hm hw h1 hj | (apply P2MHole01_f962945f.solution <;> assumption))

namespace P2MHole02_d510e673
/-- Recursion (9) for `i + 1 ≥ 2`, i.e. `i ≥ 1`. -/
theorem rho_succ (ε : ℝ) (n i : ℕ) (hi : 1 ≤ i) :
    rho ε n (i + 1) = ((((n : ℝ) - 1) * rho ε n i ^ n - ε) / n) ^ (1 / ((n : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

theorem solution (ε : ℝ) (hε : (0 : ℝ) < ε) (n m j : ℕ) (hn : (2 : ℕ) ≤ n) (hm : (3 : ℕ) ≤ m)
  (hw : WellDef ε n m) (h1 : (1 : ℕ) ≤ j) (hj : j ≤ m) : rho ε n j ≤ (1 : ℝ) := by
  -- Under WellDef, the recursion stays in [0, 1].
  have step : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ rho ε n k ∧ rho ε n k ≤ 1 := by
    intro k hk1 hkm
    induction k, hk1 using Nat.le_induction with
    | base =>
      simp [rho]
    | succ k hk1 ih =>
      obtain ⟨h0, hle⟩ := ih (by omega)
      -- WellDef ε n m gives the defining inequality at i = k + 1 (2 ≤ k + 1 ≤ m).
      have hpos : 0 < ((n : ℝ) - 1) * rho ε n k ^ n - ε :=
        hw.2 (k + 1) (by omega) (by omega)
      rw [rho_succ ε n k hk1]
      have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1' : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      constructor
      · exact Real.rpow_nonneg (div_nonneg (le_of_lt hpos) hn1.le) _
      · exact Real.rpow_le_one (div_nonneg (le_of_lt hpos) hn1.le) (by
          rw [div_le_one hn1]
          have hpow : (rho ε n k) ^ n ≤ 1 := by simpa using pow_le_pow_left₀ h0 hle n
          have hmul : ((n : ℝ) - 1) * (rho ε n k) ^ n ≤ (n : ℝ) := by
            calc
              ((n : ℝ) - 1) * (rho ε n k) ^ n ≤ ((n : ℝ) - 1) * 1 :=
                mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one hn1')
              _ ≤ (n : ℝ) := by linarith
          nlinarith) (by exact div_nonneg zero_le_one (le_trans zero_le_one hn1'))
  exact (step j h1 hj).2
end P2MHole02_d510e673

-- riskiest
/-- Step 2: under `0 < ε` and `WellDef ε n m`, every `rho ε n j` with `1 ≤ j ≤ m`
satisfies `rho ε n j ≤ 1`. Induction on `j`: `rho 1 = 1`; for `j ≥ 2`, the rpow base
is `< 1` because `(n−1)·rho (j−1)ⁿ − ε ≤ (n−1)·1ⁿ − ε < n` (induction hypothesis
and `rho (j−1) ≤ 1`), and `x^(1/(n−1)) < 1` for `x ∈ (0,1)` and `n ≥ 2`. -/
theorem rho_le_one (ε : ℝ) (hε : 0 < ε) (n m j : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m)
    (hw : WellDef ε n m) (h1 : 1 ≤ j) (hj : j ≤ m) : rho ε n j ≤ 1 := by
  (first | exact P2MHole02_d510e673.solution ε hε n m j hn hm hw h1 hj | (apply P2MHole02_d510e673.solution <;> assumption))

namespace P2MHole03_84abd646
namespace AuxCC

/-- `rho ε n (i + 1) = (((n − 1)·rho iⁿ − ε)/n)^(1/(n−1))` for `i ≥ 1` (the `(j + 2)` branch of `rho`). -/
theorem rho_succ (ε : ℝ) (hε : (0 : ℝ) < ε) (n m : ℕ) (hn : (2 : ℕ) ≤ n) (hw : WellDef ε n m)
    (i : ℕ) (hi : 1 ≤ i) :
    rho ε n (i + 1) = ((((n : ℝ) - 1) * rho ε n i ^ n - ε) / n) ^ (1 / ((n : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

/-- For `1 ≤ i ≤ m`: `0 < rho ε n i ≤ 1`. -/
theorem rho_pos_le_one (ε : ℝ) (hε : (0 : ℝ) < ε) (n m : ℕ) (hn : (2 : ℕ) ≤ n) (hw : WellDef ε n m)
    (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : 0 < rho ε n i ∧ rho ε n i ≤ 1 := by
  have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR0 : (0 : ℝ) < n := by linarith [hnR2]
  have hnR1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [hnR2]
  have he0 : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := by positivity
  obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
  induction i0 with
  | zero =>
    simp [rho]
  | succ k ih =>
    let a := rho ε n (k + 1)
    obtain ⟨ha0, ha1⟩ := ih (by omega) (by omega)
    have haR : (0 : ℝ) ≤ a := ha0.le
    have hB0 : 0 < ((n : ℝ) - 1) * a ^ n - ε := hw.2 (k + 2) (by omega) (by omega)
    have hBpos : 0 < (((n : ℝ) - 1) * a ^ n - ε) / n := div_pos hB0 hnR0
    rw [rho_succ ε hε n m hn hw (k + 1) (by omega)]
    constructor
    · exact Real.rpow_pos_of_pos hBpos _
    · have h1 : ((n : ℝ) - 1) * a ^ n - ε ≤ n := by
        calc
          ((n : ℝ) - 1) * a ^ n - ε ≤ ((n : ℝ) - 1) * a ^ n := by linarith
          _ ≤ ((n : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ haR ha1) hnR1.le
          _ ≤ n := by linarith
      have hB1 : (((n : ℝ) - 1) * a ^ n - ε) / n ≤ 1 := (div_le_one hnR0).mpr h1
      exact Real.rpow_le_one (hBpos.le) hB1 he0

/-- For `1 ≤ i ≤ m − 1`: `rho ε n (i + 1) ≤ rho ε n i`. -/
theorem rho_monotone (ε : ℝ) (hε : (0 : ℝ) < ε) (n m : ℕ) (hn : (2 : ℕ) ≤ n) (hw : WellDef ε n m)
    (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m - 1) : rho ε n (i + 1) ≤ rho ε n i := by
  have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR0 : (0 : ℝ) < n := by linarith [hnR2]
  have hnR1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [hnR2]
  have he0 : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := by positivity
  let a := rho ε n i
  obtain ⟨ha0, ha1⟩ := rho_pos_le_one ε hε n m hn hw i hi (by omega)
  have haR : (0 : ℝ) ≤ a := ha0.le
  let B := (((n : ℝ) - 1) * a ^ n - ε) / n
  have hB0 : 0 < ((n : ℝ) - 1) * a ^ n - ε := hw.2 (i + 1) (by omega) (by omega)
  have hBpos : 0 < B := div_pos hB0 hnR0
  have hB1 : B ≤ a ^ n := by
    rw [div_le_iff₀ hnR0]
    calc
      ((n : ℝ) - 1) * a ^ n - ε ≤ ((n : ℝ) - 1) * a ^ n := by linarith
      _ ≤ (n : ℝ) * a ^ n := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg haR n)
      _ = a ^ n * n := mul_comm (n : ℝ) (a ^ n)
  have hB2 : a ^ n ≤ a ^ (n - 1) := by
    have hnn : n = n - 1 + 1 := by omega
    rw [hnn, pow_succ']
    exact (mul_le_mul_of_nonneg_right ha1 (pow_nonneg haR (n - 1))).trans (one_mul (a ^ (n - 1))).le
  have hB : B ≤ a ^ (n - 1) := hB1.trans hB2
  have hnz : (n : ℝ) - 1 ≠ 0 := hnR1.ne'
  have hexp : ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1)) = 1 := by
    field_simp [hnz]
    try ring
  calc
    rho ε n (i + 1) = B ^ (1 / ((n : ℝ) - 1)) :=
      (rho_succ ε hε n m hn hw i hi).trans (by rfl)
    _ ≤ (a ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) := Real.rpow_le_rpow hBpos.le hB he0
    _ = a := by
      calc
        (a ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = a ^ (((n : ℝ) - 1) * (1 / ((n : ℝ) - 1))) := by
          have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
            have hnsub : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
            have hc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              simpa [hnsub] using (Nat.cast_add_one (n - 1)).symm
            rw [← hc]
            ring
          rw [← Real.rpow_natCast a (n - 1), (Real.rpow_mul haR ((n - 1 : ℕ) : ℝ) (1 / ((n : ℝ) - 1))).symm, hcast]
        _ = a ^ (1 : ℝ) := congrArg (fun k : ℝ => a ^ k) hexp
        _ = a := Real.rpow_one a

end AuxCC

open CompetitionComplexity AuxCC in
theorem solution (ε : ℝ) (hε : (0 : ℝ) < ε) (n m j : ℕ) (hn : (2 : ℕ) ≤ n) (hm : (3 : ℕ) ≤ m)
  (hw : WellDef ε n m) (hj2 : (2 : ℕ) ≤ j) (hj : j ≤ m) : rho ε n j ≤ rho ε n (j - (1 : ℕ)) := by
  have hij : 1 ≤ j - 1 := by omega
  have hred : j = j - 1 + 1 := by omega
  rw [hred]
  exact AuxCC.rho_monotone ε hε n m hn hw (j - 1) hij (by omega)
end P2MHole03_84abd646

/-- Step 3: under `0 < ε`, `2 ≤ n`, `WellDef ε n m`, the sequence is decreasing:
for `2 ≤ j ≤ m`, `rho ε n j ≤ rho ε n (j − 1)`. Let `X = ((n−1)·rho (j−1)ⁿ − ε)/n > 0`
(`WellDef`); with `rho (j−1) ≤ 1` (Step 2) and `> 0` (Step 1),
`X < (n−1)·rhoⁿ(j−1)/n ≤ rhoⁿ(j−1) ≤ rho^(n−1)(j−1)`, and `x ↦ x^(1/(n−1))`
is increasing on `(0,∞)` with `(rho (j−1))^(n−1)^(1/(n−1)) = rho (j−1)`. -/
theorem rho_decreasing (ε : ℝ) (hε : 0 < ε) (n m j : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m)
    (hw : WellDef ε n m) (hj2 : 2 ≤ j) (hj : j ≤ m) : rho ε n j ≤ rho ε n (j - 1) := by
  (first | exact P2MHole03_84abd646.solution ε hε n m j hn hm hw hj2 hj | (apply P2MHole03_84abd646.solution <;> assumption))

/-- Step 4: splitting off the last factor of the product of (10):
`Y_{j+1} = Y_j · ρ_{ε,m−j}`. -/
theorem Yseq_succ_mul (ε : ℝ) (n m j : ℕ) :
    Yseq ε n m (j + 1) = Yseq ε n m j * rho ε n (m - j) := by
  rw [Yseq, Yseq, Finset.prod_range_succ]

/-- Step 5: under `WellDef ε n m`, `0 < Yseq ε n m j` for `j ≤ m`: a product of
positive `rho`s (Step 1), since each index `m − k` with `k < j ≤ m` lies in `[1, m]`. -/
theorem Yseq_pos (ε : ℝ) (hε : 0 < ε) (n m j : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m)
    (hw : WellDef ε n m) (hj : j ≤ m) : 0 < Yseq ε n m j := by
  rw [Yseq]
  refine Finset.prod_pos fun k hk => ?_
  exact rho_pos ε hε n m (m - k) hn hm hw (by have h := Finset.mem_range.mp hk; omega) (by have h := Finset.mem_range.mp hk; omega)

/-- **Proposition 3.**
Brustle, Correa, Dütting, Verdugo, *The Competition Complexity of Dynamic Pricing*, accepted
manuscript (LSE eprint 124364) of Math. Oper. Res. 49(3) (2024), Proposition 3, p.17:
"Let ε > 0, let n ≥ 2 and m ≥ 3 be two positive integers such that ρε,m is well defined, and let Y
be as defined in (10). Then, the following holds:
(a) For every j ∈ {1,...,m−1} we have that Yj+1 ≤ Yj.
(b) For every j ∈ {2,...,m−1} we have that Y²_j ≤ Yj−1Yj+1."

**Formalization Note.** `Yseq ε n m j = Π_{k=0}^{j−1} ρ_{ε,m−k}` for every `j`; at `j = m` this is
the `Yₘ` used by (a) and (b) at `j = m − 1` (the proof uses `Yₘ/Y_{m−1} = ρ_{ε,1} = 1`). -/
theorem solution (ε : ℝ) (hε : 0 < ε) (n m : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m)
    (hw : WellDef ε n m) :
    (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → Yseq ε n m (j + 1) ≤ Yseq ε n m j) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ m - 1 →
      Yseq ε n m j ^ 2 ≤ Yseq ε n m (j - 1) * Yseq ε n m (j + 1)) := by
  refine ⟨fun j hj1 hjm => ?_, fun j hj2 hjm => ?_⟩
  · -- (a) Y_{j+1} = Y_j · ρ_{m−j} ≤ Y_j · 1 = Y_j, with 1 ≤ m − j ≤ m
    have hρ : rho ε n (m - j) ≤ 1 := rho_le_one ε hε n m (m - j) hn hm hw (by omega) (by omega)
    have hY : 0 ≤ Yseq ε n m j := le_of_lt (Yseq_pos ε hε n m j hn hm hw (by omega))
    calc
      Yseq ε n m (j + 1) = Yseq ε n m j * rho ε n (m - j) := by rw [Yseq_succ_mul]
      _ ≤ Yseq ε n m j * 1 := mul_le_mul_of_nonneg_left hρ hY
      _ = Yseq ε n m j := by ring
  · -- (b) with a := Y_{j−1}, ρa := ρ_{m−j+1}, ρb := ρ_{m−j}: Y_j = a·ρa and
    -- Y_{j+1} = a·ρa·ρb; since ρa ≤ ρb (decreasing, at index m−j+1 ∈ [2,m]) and
    -- 0 ≤ a·ρa, (a·ρa)² ≤ (a·ρa)·(a·ρb) = Y_{j−1}·Y_{j+1}
    have ha : 0 ≤ Yseq ε n m (j - 1) := le_of_lt (Yseq_pos ε hε n m (j - 1) hn hm hw (by omega))
    have hρa : 0 ≤ rho ε n (m - j + 1) := le_of_lt (rho_pos ε hε n m (m - j + 1) hn hm hw (by omega) (by omega))
    have hρdec : rho ε n (m - j + 1) ≤ rho ε n (m - j) :=
      rho_decreasing ε hε n m (m - j + 1) hn hm hw (by omega) (by omega)
    set a := Yseq ε n m (j - 1)
    set ρa := rho ε n (m - j + 1)
    set ρb := rho ε n (m - j)
    have hYj : Yseq ε n m j = a * ρa := by
      dsimp only [a, ρa]
      calc
        Yseq ε n m j = Yseq ε n m ((j - 1) + 1) := by congr; omega
        _ = Yseq ε n m (j - 1) * rho ε n (m - (j - 1)) := Yseq_succ_mul ε n m (j - 1)
        _ = Yseq ε n m (j - 1) * rho ε n (m - j + 1) :=
          by rw [(by omega : m - (j - 1) = m - j + 1)]
    calc
      Yseq ε n m j ^ 2 = (a * ρa) ^ 2 := by rw [hYj]
      _ = a * ρa * (a * ρa) := by ring
      _ ≤ a * ρa * (a * ρb) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρdec ha) (mul_nonneg ha hρa)
      _ = Yseq ε n m (j - 1) * (Yseq ε n m j * rho ε n (m - j)) :=
        by simpa [a, ρa, ρb, hYj, mul_comm, mul_left_comm]
      _ = Yseq ε n m (j - 1) * Yseq ε n m (j + 1) := by rw [Yseq_succ_mul]
