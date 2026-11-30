-- Prove2me | solution 1 for Montgomery.mul_k_erase_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:26:54.890018+00:00
-- url     : https://prove2.me/submissions/ed62bbe0-b6c6-4dc1-a0fc-f8b6a8027771

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_5f.hex_6a.Thm_Montgomery_k_eq_sum_ext
public import Theorems.hex_c1.hex_d1.Thm_Montgomery_card_ext_ge
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδ : δ * r ≤ 1 / 2)
    (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    (n : ℝ) * k G part (I.erase i) ≤ (1 + 2 * δ * r) * k G part I := by
  have hG := hD.partite
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδ0 := hD.δ_nonneg
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hsum : (1 - r * δ) * n * k G part (I.erase i) ≤ (k G part I : ℝ) := by
    rw [k_eq_sum_ext hG I hi]
    push_cast
    calc (1 - r * δ) * n * (k G part (I.erase i) : ℝ)
        = ∑ _t ∈ cl G part (I.erase i), (1 - r * δ) * (n : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; simp only [k]; ring
      _ ≤ _ := sum_le_sum fun t ht => by
          have ht' := (mem_cl_iff hG).1 ht
          have hpart : ∀ y ∈ t, part y ≠ i := fun y hy h => by
            have : part y ∈ t.image part := mem_image_of_mem part hy
            rw [ht'.2, h] at this
            simp at this
          have hcard : (#t : ℝ) ≤ r := by
            have : #t ≤ r := by
              calc #t = #(t.image part) :=
                    (card_image_of_injOn (injOn_part_of_isClique hG ht'.1)).symm
                _ ≤ #(univ : Finset (Fin r)) := card_le_card (subset_univ _)
                _ = r := by simp
            exact_mod_cast this
          have := card_ext_ge hD t i hpart
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hcard) hδ0) hn]
  have hk : (0 : ℝ) ≤ k G part (I.erase i) := Nat.cast_nonneg _
  have h1p : (0 : ℝ) ≤ 1 + 2 * δ * r := by nlinarith [mul_nonneg hδ0 hr0]
  have h1 := mul_le_mul_of_nonneg_left hsum h1p
  have h2 : 0 ≤ (δ * r) * (1 - 2 * (δ * r)) * (n * k G part (I.erase i)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hδ0 hr0) (by linarith)) (mul_nonneg hn hk)
  nlinarith [h1, h2]
end Montgomery
