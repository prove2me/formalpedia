-- Prove2me | solution 1 for CubicProductLB.eq_295
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:58:19.177793+00:00
-- url     : https://prove2.me/submissions/e3f71553-ead9-406a-a0c9-d8fdd9b72456

import Mathlib
import Definitions.hex_ef.hex_f4.Def_CubicProductLB_IsTwoSimple
import Definitions.hex_c9.hex_cd.Def_CubicProductLB_IsMultilinearRep
import Definitions.hex_03.hex_b5.Def_CubicProductLB_targetBit

section
namespace Q662.Dev.Easy
open CubicProductLB

theorem sum_two_simple {M : ℕ} (g : (Fin M → Bool) → ZMod 2) (hg : IsTwoSimple g) :
    ∑ y, g y = 0 := by
  obtain ⟨s, gs, js, hsum, hinv⟩ := hg
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  have h2 : ∀ y : Fin M → Bool, gs q (Function.update y (js q) (!(y (js q)))) = gs q y := fun y => by
    rw [hinv]
  refine Finset.sum_involution (fun y _ => Function.update y (js q) (!(y (js q)))) ?_ ?_ ?_ ?_
  · intro y _; rw [h2]; exact CharTwo.add_self_eq_zero _
  · intro y _ _ h
    have := congrFun h (js q); simp at this
  · intro y _; exact Finset.mem_univ _
  · intro y _; ext i; by_cases h : i = js q <;> simp [h]


def subsetEquiv (M : ℕ) : (Fin M → Bool) ≃ Finset (Fin M) where
  toFun y := Finset.univ.filter fun i => y i = true
  invFun S i := decide (i ∈ S)
  left_inv y := by ext i; simp
  right_inv S := by ext i; simp

theorem sum_weight (M : ℕ) (F : ℕ → ZMod 2) :
    ∑ y : Fin M → Bool, F (ShallowSym.weight y) = ∑ w ∈ Finset.range (M + 1), (M.choose w) • F w := by
  have h := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin M))) F
  simp only [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [← h]
  exact Fintype.sum_equiv (subsetEquiv M) _ _ (fun y => rfl)

theorem sum_target (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (d : ℕ) :
    ∑ y : Fin (2 ^ d) → Bool, targetBit q (2 ^ d) y = 1 := by
  have := sum_weight (2 ^ d) (fun w => if q ∣ w then (1 : ZMod 2) else 0)
  unfold targetBit
  rw [this]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro w hw hw0
    have hwl : w < 2 ^ d + 1 := Finset.mem_range.mp hw
    by_cases hlt : w = 2 ^ d
    · subst hlt
      have : ¬ q ∣ 2 ^ d := by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
        omega
      simp [this]
    · have hev : 2 ∣ (2 ^ d).choose w :=
        Nat.Prime.dvd_choose_pow Nat.prime_two hw0 hlt
      have : ((2 ^ d).choose w : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hev
      simp [nsmul_eq_mul, this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h


theorem chk_eq_295 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (d : ℕ) :
    ¬ IsTwoSimple (targetBit q (2 ^ d)) ∧
    ∀ δ : ZMod 2, ¬ IsTwoSimple (fun y => targetBit q (2 ^ d) y + δ) := by
  have key : ∀ δ : ZMod 2, ¬ IsTwoSimple (fun y => targetBit q (2 ^ d) y + δ) := by
    intro δ hs
    have h16 := sum_two_simple _ hs
    rw [Finset.sum_add_distrib, sum_target q hq h3 d] at h16
    have : (Finset.univ : Finset (Fin (2 ^ d) → Bool)).card = 2 ^ (2 ^ d) := by simp
    simp only [Finset.sum_const, this, nsmul_eq_mul] at h16
    have h2 : ((2 ^ (2 ^ d) : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 (by positivity)
    rw [h2] at h16; simp at h16
  refine ⟨?_, key⟩
  have := key 0
  simpa using this

end Q662.Dev.Easy
end

theorem solution : type_of% @Q662.Dev.Easy.chk_eq_295 := @Q662.Dev.Easy.chk_eq_295
