-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_3_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:22:21.479616+00:00
-- url     : https://prove2.me/submissions/773acb23-68ac-45f9-8563-96c839c5faf5

import Definitions.hex_0a.hex_f3.Def_RamanujanLostNotebook_PartI_ch03_ch03H1
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ca.hex_db.Def_RNotes_PartI_Chapter03_Entry_3_2_3
import Mathlib
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_3_b`

Title: Alternate Rogers series product b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.3, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_3.entry_3_2_3_H1` (`H1 q = poch (q^2) (q^4) / (poch (q^2) (q^5) * poch (q^3) (q^5))`; intermediate `Entry_3_2_3.rogers_H1`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `ch03H1` versus rnote `RNotes.PartI.Chapter03.H1` (both `q ^ (n * (n + 2))`). Difference: platform series use `q ^ (n ^ 2)` and `qPoch` while rnote uses `q ^ (n * n)` and `RNotes.Upstream.finiteQPochhammer`/`finiteQPoch` (upstream library abbreviations; agreement unchecked); `qPochInf` versus rnote `poch = RNotes.qPochhammerInfinity` (same product `∏' (1 - a * q ^ k)`).
Difference: extra conjuncts: `Summable`, product `≠ 0`, three `Multipliable` facts, `qPoch (q^4) (q^4) j ≠ 0`.
-/
namespace RamanujanLostNotebook.PartI

/-- The platform finite q-Pochhammer symbol agrees with the
upstream recursive symbol at arbitrary parameters. -/
private theorem p323b_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
  exact (RNotes.finiteQPoch_eq_prod_range a b n).symm

private theorem p323b_inf (a b : ℂ) :
    qPochInf a b = RNotes.qPochhammerInfinity a b := by
  rfl

private theorem p323b_H1 (q : ℂ) :
    ch03H1 q = RNotes.PartI.Chapter03.H1 q := by
  unfold ch03H1 RNotes.PartI.Chapter03.H1
  apply tsum_congr
  intro n
  rw [p323b_poch]

/-- Uniform boundedness of the inverse Euler prefixes at q^4,
combined with n <= n*(n+2), supplies a geometric majorant. -/
private theorem p323b_summable (q : ℂ) (hq : ‖q‖ < 1)
    (h4 : ‖q ^ 4‖ < 1) :
    Summable (fun n : ℕ => q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n) := by
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) h4
      (RNotes.eulerPochhammerInfinity_ne_zero (q ^ 4) h4)
  have hs : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  refine hs.of_norm_bounded ?_
  intro n
  have hn : n ≤ n * (n + 2) := by
    have h : 1 ≤ n + 2 := by omega
    simpa only [mul_one] using Nat.mul_le_mul_left n h
  rw [p323b_poch, div_eq_mul_inv, norm_mul, norm_pow]
  have hp : ‖q‖ ^ (n * (n + 2)) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
  calc
    _ ≤ ‖q‖ ^ n * C :=
      mul_le_mul hp (hC n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) n)
    _ = C * ‖q‖ ^ n := mul_comm _ _

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n)) ∧
    ((((qPochInf (q ^ 2)) (q ^ 5)) * ((qPochInf (q ^ 3)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 4) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch (q ^ 4) (q ^ 4) j ≠ 0) ∧
    (ch03H1 q = qPochInf (q ^ 2) (q ^ 4) / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by
  have h2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hp2 : qPochInf (q ^ 2) (q ^ 5) ≠ 0 := by
    rw [p323b_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 5) h2 h5
  have hp3 : qPochInf (q ^ 3) (q ^ 5) ≠ 0 := by
    rw [p323b_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 3) (q ^ 5) h3 h5
  have hm24 : Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 4) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 2) (q ^ 4))
    exact (RNotes.qPochhammer_converges (q ^ 2) (q ^ 4) h4).multipliable
  have hm25 : Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 2) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 2) (q ^ 5) h5).multipliable
  have hm35 : Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 3) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 3) (q ^ 5) h5).multipliable
  have hden : ∀ j : ℕ, qPoch (q ^ 4) (q ^ 4) j ≠ 0 := by
    intro j
    rw [p323b_poch]
    exact RNotes.finiteEulerPochhammer_ne_zero (q ^ 4) h4 j
  refine ⟨p323b_summable q hq h4, mul_ne_zero hp2 hp3,
    hm24, hm25, hm35, hden, ?_⟩
  rw [p323b_H1, p323b_inf (q ^ 2) (q ^ 4),
    p323b_inf (q ^ 2) (q ^ 5), p323b_inf (q ^ 3) (q ^ 5)]
  exact RNotes.PartI.Chapter03.Entry_3_2_3.entry_3_2_3_H1 q hq
