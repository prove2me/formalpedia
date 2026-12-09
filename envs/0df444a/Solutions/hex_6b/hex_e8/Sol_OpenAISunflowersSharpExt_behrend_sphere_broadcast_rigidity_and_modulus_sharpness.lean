-- Prove2me | solution 1 for OpenAISunflowersSharpExt.behrend_sphere_broadcast_rigidity_and_modulus_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:07:56.303608+00:00
-- url     : https://prove2.me/submissions/9dda19e2-cefa-437a-badb-c35330df748e

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_fb.hex_57.Thm_OpenAISunflowersSharpExt_exists_pos_of_sumNat_pos
import Theorems.hex_c0.hex_e9.Thm_OpenAISunflowersSharpExt_greedy_capped_sum_exists
import Theorems.hex_7b.hex_46.Thm_OpenAISunflowersSharpExt_sumShiftSq_eq
import Theorems.hex_8a.hex_bd.Thm_OpenAISunflowersSharpExt_sumShiftSq_eq_zero_iff

open OpenAISunflowersSharpExt

theorem solution
    (u v1 : Int) (gs vs : List Int) (a c q : Int) (ha : 2 ≤ a) (hc : 1 ≤ c) (hq : 2 ≤ q) :
    (sumInt gs = (gs.length : Int) * u →
      sumSqInt gs = (gs.length : Int) * (u * u) →
      sumShiftSqInt u gs = 0 ∧ (∀ x ∈ gs, x = u)) ∧
    (sumInt vs = (vs.length : Int) * v1 →
      sumSqInt vs = (vs.length : Int) * (v1 * v1) →
      sumShiftSqInt v1 vs = 0 ∧ (∀ x ∈ vs, x = v1)) ∧
    (let L := (a + c - 1) * (q - 1) + 1
     c * (q - 1) + (a - 1) * (q - 1) = L - 1 ∧ 0 < L - 1) ∧
    (∀ m qn Lp : Nat, 1 ≤ m → 2 ≤ qn → 1 ≤ Lp → Lp ≤ m * (qn - 1) →
      ∃ xs : List Nat,
        xs.length = m ∧
        (∀ x ∈ xs, x ≤ qn - 1) ∧
        (∃ x ∈ xs, 0 < x) ∧
        sumNat xs = Lp ∧
        sumNat xs % Lp = 0) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro hsum hsq
    have h0 : sumShiftSqInt u gs = 0 := by
      rw [sumShiftSq_eq u gs, hsum, hsq]
      have h2 : 2 * u * ((gs.length : Int) * u) = 2 * ((gs.length : Int) * (u * u)) := by ac_rfl
      rw [h2]; omega
    exact ⟨h0, (sumShiftSq_eq_zero_iff u gs).mp h0⟩
  · intro hsum hsq
    have h0 : sumShiftSqInt v1 vs = 0 := by
      rw [sumShiftSq_eq v1 vs, hsum, hsq]
      have h2 : 2 * v1 * ((vs.length : Int) * v1) = 2 * ((vs.length : Int) * (v1 * v1)) := by ac_rfl
      rw [h2]; omega
    exact ⟨h0, (sumShiftSq_eq_zero_iff v1 vs).mp h0⟩
  · have hca : c + (a - 1) = a + c - 1 := by omega
    rw [← Int.add_mul, hca]; omega
  · have hpos : 0 < (a + c - 1) * (q - 1) := Int.mul_pos (by omega) (by omega)
    omega
  · intro m qn Lp _hm _hq hLp_pos hLp_le
    rcases greedy_capped_sum_exists m qn Lp hLp_le with ⟨xs, hlen, hbd, hsum⟩
    have hnz : ∃ x ∈ xs, 0 < x := exists_pos_of_sumNat_pos xs (by omega)
    exact ⟨xs, hlen, hbd, hnz, hsum, by rw [hsum]; exact Nat.mod_self Lp⟩
