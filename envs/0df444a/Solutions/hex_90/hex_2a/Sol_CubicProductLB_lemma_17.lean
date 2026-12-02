-- Prove2me | solution 1 for CubicProductLB.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:58:20.253145+00:00
-- url     : https://prove2.me/submissions/3dd51295-ab23-4701-a6b7-4ca45a5c0e7a

import Mathlib
import Definitions.hex_ef.hex_f4.Def_CubicProductLB_IsTwoSimple
import Definitions.hex_c9.hex_cd.Def_CubicProductLB_IsMultilinearRep
import Definitions.hex_03.hex_b5.Def_CubicProductLB_targetBit

section
namespace Q662.Dev.Easy
open CubicProductLB

theorem sum_ind (M : ℕ) (S : Finset (Fin M)) :
    ∑ y : Fin M → Bool, ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) =
      if S = Finset.univ then 1 else 0 := by
  have h1 : ∀ y : Fin M → Bool, ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) =
      ∏ j, (if j ∈ S then (if y j then (1 : ZMod 2) else 0) else 1) := by
    intro y
    rw [Finset.prod_ite_mem]; simp
  simp_rw [h1]
  have := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset Bool))
    (fun j b => if j ∈ S then (if b then (1 : ZMod 2) else 0) else 1)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  have h2 : ∀ j : Fin M, ∑ b : Bool, (if j ∈ S then (if b then (1 : ZMod 2) else 0) else 1)
      = if j ∈ S then 1 else 0 := by
    intro j; by_cases h : j ∈ S <;> simp [h]; decide
  simp_rw [h2]
  by_cases hS : S = Finset.univ
  · subst hS; simp
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra hh; simp only [not_exists, not_not] at hh; exact hS (Finset.eq_univ_iff_forall.mpr hh)
    rw [if_neg hS]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem full_coeff {M : ℕ} (g : (Fin M → Bool) → ZMod 2) (c : Finset (Fin M) → ZMod 2)
    (hc : IsMultilinearRep g c) : c Finset.univ = ∑ y : Fin M → Bool, g y := by
  have : ∑ y : Fin M → Bool, g y = ∑ y : Fin M → Bool, ∑ S : Finset (Fin M),
      c S * ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) :=
    Finset.sum_congr rfl fun y _ => hc y
  rw [this, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ind]
  simp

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


theorem chk_lemma_17 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (d : ℕ)
    (c : Finset (Fin (2 ^ d)) → ZMod 2) (hc : IsMultilinearRep (targetBit q (2 ^ d)) c) :
    c Finset.univ = 1 := by
  rw [full_coeff _ c hc]; exact sum_target q hq h3 d

end Q662.Dev.Easy
end

theorem solution : type_of% @Q662.Dev.Easy.chk_lemma_17 := @Q662.Dev.Easy.chk_lemma_17
