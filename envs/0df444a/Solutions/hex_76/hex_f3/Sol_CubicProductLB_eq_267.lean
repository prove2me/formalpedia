-- Prove2me | solution 1 for CubicProductLB.eq_267
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:58:19.57463+00:00
-- url     : https://prove2.me/submissions/1d2f4920-1f76-45e0-9685-daa7749e3074

import Mathlib
import Definitions.hex_03.hex_b5.Def_CubicProductLB_targetBit
import Definitions.hex_84.hex_c0.Def_CubicProductLB_TriplePartition
import Definitions.hex_39.hex_3d.Def_ShallowSym_weight

section
namespace Q662.Dev.Eq267
open CubicProductLB

theorem weight_iota {M : ℕ} (P : TriplePartition M) (y : Fin M → Bool) :
    ShallowSym.weight (P.iota y) = 3 * ShallowSym.weight y := by
  unfold ShallowSym.weight TriplePartition.iota
  rw [Finset.card_eq_sum_card_fiberwise (f := P.block)
    (t := Finset.univ.filter fun j => y j = true)]
  · rw [Finset.sum_congr rfl (g := fun _ => 3)]
    · simp [mul_comm]
    · intro j hj
      have h := P.card_block j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have : (Finset.univ.filter fun i => y (P.block i) = true).filter (fun a => P.block a = j)
          = Finset.univ.filter fun i => P.block i = j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact hj, h⟩
      rw [this]; exact h
  · intro i hi
    simpa using hi

theorem chk_eq_267 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (M : ℕ) (P : TriplePartition M) :
    (∀ y : Fin M → Bool, ShallowSym.weight (P.iota y) = 3 * ShallowSym.weight y) ∧
    (∀ y : Fin M → Bool, q ∣ 3 * ShallowSym.weight y ↔ q ∣ ShallowSym.weight y) ∧
    targetBit q (3 * M) ∘ P.iota = targetBit q M := by
  have h2 : ∀ w : ℕ, q ∣ 3 * w ↔ q ∣ w := by
    intro w
    rw [hq.dvd_mul]
    constructor
    · rintro (h | h)
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h
        omega
      · exact h
    · exact Or.inr
  refine ⟨weight_iota P, fun y => h2 _, ?_⟩
  funext y
  simp only [Function.comp, targetBit, weight_iota, h2]
end Q662.Dev.Eq267
end

theorem solution : type_of% @Q662.Dev.Eq267.chk_eq_267 := @Q662.Dev.Eq267.chk_eq_267
