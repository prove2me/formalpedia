-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_8_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:43.912893+00:00
-- url     : https://prove2.me/submissions/bb9913c0-a35a-4b43-9f67-87fbc9ea4b3e

import Definitions.hex_92.hex_2b.Def_RamanujanLostNotebook_PartI_ch08_ch08Gaussian
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_db.hex_44.Def_RNotes_P2M_PartI_ch08_gaussian_sum_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_8_2_2`

Title: Gaussian formula for signed numerator continuants.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.2, p. 200, eq. (8.2.6).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (N v : ℕ)
    (epsilon : ℤ)
    (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hindex : (N : ℤ) - 1 = 3 * (v : ℤ) + epsilon) :
    HasSum (fun nr : ℕ × ℕ =>
      let n := nr.1
      let r := nr.2
      (if (epsilon - (n : ℤ) - (r : ℤ)) % 3 = 0 then
        (-1 : ℂ) ^ ((epsilon - (n : ℤ) - (r : ℤ)) / 3) *
          q ^ (n * (n + 1) / 2 + r * (r - 1) / 2) *
          ch08Gaussian q ((n : ℤ) + 1) r *
          ch08Gaussian (q ^ 3)
            ((n : ℤ) + ((N : ℤ) - 1 - (n : ℤ) - (r : ℤ)) / 3) n
      else 0)) ((-1 : ℂ) ^ v * ch08P q 0 N) := by
  let f : ℕ × ℕ → ℂ := fun nr =>
    let n := nr.1
    let r := nr.2
    (if (epsilon - (n : ℤ) - (r : ℤ)) % 3 = 0 then
      (-1 : ℂ) ^ ((epsilon - (n : ℤ) - (r : ℤ)) / 3) *
        q ^ (n * (n + 1) / 2 + r * (r - 1) / 2) *
        ch08Gaussian q ((n : ℤ) + 1) r *
        ch08Gaussian (q ^ 3)
          ((n : ℤ) + ((N : ℤ) - 1 - (n : ℤ) - (r : ℤ)) / 3) n
    else 0)
  have hsupp : ∀ p ∉ Finset.range N ×ˢ Finset.range N, f p = 0 := by
    intro p hp
    obtain ⟨n, r⟩ := p
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    simp only [f]
    by_cases hdiv : (epsilon - (n:ℤ) - (r:ℤ)) % 3 = 0
    · rw [if_pos hdiv]
      have hle : N ≤ n + r := by omega
      have ht : ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ)) ≤ -1 := by omega
      have hq' : ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ)) / 3 ≤ -1 := by omega
      have hu : (n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ)) / 3 < (n:ℤ) := by omega
      rw [ch08Gaussian_neg (q^3) _ n hu]
      simp
    · rw [if_neg hdiv]
  change HasSum f ((-1 : ℂ) ^ v * ch08P q 0 N)
  have hsum_eq : (∑ p ∈ Finset.range N ×ˢ Finset.range N, f p) =
      (-1 : ℂ)^v * ch08P q 0 N := by
    rw [Finset.sum_product]
    have hrow : ∀ n ∈ Finset.range N,
        (∑ r ∈ Finset.range N, f (n, r)) = (-1:ℂ)^v * PowerSeries.coeff N (Fser q n) := by
      intro n hn
      have hn' : n < N := Finset.mem_range.mp hn
      have hf : ∀ r, f (n, r) = q ^ tri n *
          (if (epsilon - (n:ℤ) - (r:ℤ)) % 3 = 0 then
            (-1:ℂ) ^ ((epsilon - (n:ℤ) - (r:ℤ))/3) * q ^ btri r *
              ch08Gaussian q ((n:ℤ) + 1) r *
              ch08Gaussian (q^3) ((n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ))/3) n else 0) := by
        intro r
        simp only [f]
        by_cases hdiv : (epsilon - (n:ℤ) - (r:ℤ)) % 3 = 0
        · rw [if_pos hdiv, if_pos hdiv, pow_add]
          simp only [tri, btri]
          ring
        · rw [if_neg hdiv, if_neg hdiv]
          simp
      rw [Finset.sum_congr rfl (fun r _ => hf r)]
      rw [← Finset.mul_sum]
      exact row_eq hq N v epsilon hindex n hn'
    rw [Finset.sum_congr rfl hrow]
    rw [← Finset.mul_sum]
    have hSF : (∑ n ∈ Finset.range N, PowerSeries.coeff N (Fser q n)) = SF q N := by
      rw [SF, Finset.sum_range_succ, coeff_Fser_le q N N le_rfl, add_zero]
    rw [hSF, SF_eq, ch08P_zero]
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hsupp
