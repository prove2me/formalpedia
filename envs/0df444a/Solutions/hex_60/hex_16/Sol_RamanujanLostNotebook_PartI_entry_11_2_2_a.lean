-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_2_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:50:41.400608+00:00
-- url     : https://prove2.me/submissions/c357811d-cab8-4e2a-92e6-1346035a6c9e

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_05.hex_ca.Def_RNotes_PartI_Chapter11_Entry_11_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_2_2_a`

Title: Rogers–Ramanujan–Slater series identity (11.2.5).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.2.2, p. 252, eq. (11.2.5).
Follows from: `RNotes.PartI.Chapter11.Entry_11_2_2.entry_11_2_2_part01` (module `RNotes.PartI.Chapter11.Entry_11_2_2`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_2_2.part01` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.2.5); this node is part 01 of the three parts of Entry 11.2.2. The same namespace has the public lemmas `poch4_ne`, `poch2_ne`, `summable_B`, `summable_C` (whether they cover these series is unchecked).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) n ≠ 0` and `qPochInf (-q) q ≠ 0`, absent from the rnote statement.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter11 (poch G)
open RNotes.PartI.Chapter11.Entry_11_2_2

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter11 (poch G)
open RNotes.PartI.Chapter11.Entry_11_2_2
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) n ≠ 0) ∧
    qPochInf (-q) q ≠ 0 ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (3 * n ^ 2) / (qPoch (q ^ 4) (q ^ 4) n * qPoch (-q) (q ^ 2) n))
      (rrG q / qPochInf (-q) q) := by
  have hpoch (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.PartI.Chapter11.poch a b n := by
    unfold qPoch RNotes.PartI.Chapter11.poch
    rfl
  have hinf (a b : ℂ) :
      qPochInf a b = RNotes.qPochhammerInfinity a b := by
    unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
    rfl
  have hg (z : ℂ) : rrG z = RNotes.PartI.Chapter11.G z := by
    unfold rrG RNotes.PartI.Chapter11.G
    simp only [hpoch]
  simp only [hpoch, hinf, hg]
  refine ⟨fun n => mul_ne_zero (poch4_ne hq n) (poch2_ne hq n), ?_, ?_⟩
  · exact RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq)
  · let f : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2) /
        (poch (q ^ 4) (q ^ 4) n * poch (-q) (q ^ 2) n)
    change HasSum f (G q / RNotes.qPochhammerInfinity (-q) q)
    have hstep (n : ℕ) :
        f (n + 1) = f n * (-(q ^ (6 * n + 3)) *
          (1 - q ^ 4 * (q ^ 4) ^ n)⁻¹ *
          (1 - (-q) * (q ^ 2) ^ n)⁻¹) := by
      have he : 3 * (n + 1) ^ 2 = 3 * n ^ 2 + (6 * n + 3) := by ring
      dsimp [f]
      rw [he, pow_succ (-1 : ℂ) n, pow_add q (3 * n ^ 2) (6 * n + 3)]
      rw [show poch (q ^ 4) (q ^ 4) (n + 1) =
          poch (q ^ 4) (q ^ 4) n * (1 - q ^ 4 * (q ^ 4) ^ n)
          from Finset.prod_range_succ _ _]
      rw [show poch (-q) (q ^ 2) (n + 1) =
          poch (-q) (q ^ 2) n * (1 - (-q) * (q ^ 2) ^ n)
          from Finset.prod_range_succ _ _]
      simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
    have hs : Summable f := by
      refine summable_of_ratio_geom f
        (K := (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹)
        (ρ := ‖q‖ ^ 6) (by positivity)
        (pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) ?_
      intro n
      rw [hstep n, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (ratio_bound hq 3 (fac4_norm hq n) (fac2_norm hq n) n) (norm_nonneg _)
    have ht : (∑' n : ℕ, f n) = G q / RNotes.qPochhammerInfinity (-q) q :=
      entry_11_2_2_part01 q hq
    rw [← ht]
    exact hs.hasSum
