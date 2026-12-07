-- Prove2me | solution 1 for OptDQI.lemma_E_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:01:14.330478+00:00
-- url     : https://prove2.me/submissions/d1a8c73c-874a-4b96-adc4-78ba7534727c

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

theorem e2_aux_ip {k : ℕ} (x y : Fin (k+1) → ZMod 2) :
    ip x y = x 0 * y 0 + ip (Fin.tail x) (Fin.tail y) := by
  unfold ip; rw [Fin.sum_univ_succ]; rfl

noncomputable def e2_h (k : ℕ) (c : ZMod 2) : ℤ :=
  ∑ w : V k, if ip w.1 w.2 = c then 1 else 0

theorem e2_step (k : ℕ) (c : ZMod 2) :
    e2_h (k+1) c = ∑ a : ZMod 2, ∑ b : ZMod 2, e2_h k (c - a * b) := by
  unfold e2_h
  let e : V (k+1) ≃ (ZMod 2 × (Fin k → ZMod 2)) × (ZMod 2 × (Fin k → ZMod 2)) :=
    (Fin.consEquiv (fun _ => ZMod 2)).symm.prodCongr (Fin.consEquiv (fun _ => ZMod 2)).symm
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have : ip (e.symm ((a, x), (b, y))).1 (e.symm ((a, x), (b, y))).2 = a * b + ip x y := by
    rw [e2_aux_ip]; rfl
  rw [this]
  congr 1
  apply propext; constructor <;> intro h
  · rw [← h]; ring
  · rw [h]; ring

theorem e2_main (k : ℕ) : 2 * e2_h k 0 = 4 ^ k + 2 ^ k ∧ 2 * e2_h k 1 = 4 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [e2_h, ip]
  | succ n ih =>
    rw [e2_step, e2_step]
    have hs : ∀ f : ZMod 2 → ℤ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
    simp only [hs]
    have h1 : (1:ZMod 2) - 1 * 1 = 0 := by decide
    have h2 : (0:ZMod 2) - 1 * 1 = 1 := by decide
    simp only [h1, h2, mul_zero, zero_mul, sub_zero, pow_succ]
    obtain ⟨a, b⟩ := ih
    constructor <;> linarith

theorem e2_nc (k : ℕ) (c : ZMod 2) : (({w : V k | ip w.1 w.2 = c} : Set (V k)).ncard : ℤ) = e2_h k c := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter]
  push_cast; rfl

end OptDQI

open OptDQI in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ((Rset k).ncard : ℤ) = 2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
      ((Sset k).ncard : ℤ) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  have hR := e2_nc k 0
  have hS := e2_nc k 1
  unfold Rset Sset
  rw [hR, hS]
  obtain ⟨a, b⟩ := e2_main k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1, Nat.add_sub_cancel]
  have p1 : (2:ℤ) ^ (2*m+1) = 2 ^ (2*m) * 2 := pow_succ _ _
  have p2 : (2:ℤ) ^ (m+1) = 2 ^ m * 2 := pow_succ _ _
  rw [show (4:ℤ) ^ (m+1) = 2 ^ (2*m) * 4 by rw [pow_succ, pow_mul]; norm_num] at a b
  rw [p1]; rw [p2] at a b
  constructor <;> linarith
