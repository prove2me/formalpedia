-- Prove2me | solution 1 for StretchDepth.planted_distribution
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:53:27.787484+00:00
-- url     : https://prove2.me/submissions/7a760df5-6705-42e5-a316-530b9b2cae0a

import Mathlib
import Definitions.hex_71.hex_40.Def_StretchDepth_PartialAssign

set_option autoImplicit false

namespace SDP
open StretchDepth

theorem card_bits (k : ℕ) : (Fintype.card (Bits k) : ℝ) = 2 ^ k := by
  simp [Bits, Fintype.card_fun]

theorem swap_update {n N : ℕ} (w : Bits n) (f : (Bits n → Bits N) → Bits N → ℝ) :
    ∑ G : Bits n → Bits N, ∑ z : Bits N, f (Function.update G w z) z =
      ∑ G : Bits n → Bits N, ∑ _u : Bits N, f G (G w) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (Bits n → Bits N) × Bits N ≃ (Bits n → Bits N) × Bits N :=
    { toFun := fun p => (Function.update p.1 w p.2, p.1 w)
      invFun := fun p => (Function.update p.1 w p.2, p.1 w)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact Fintype.sum_equiv e _ _ (fun p => by simp [e])

theorem rot3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem rot3' {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end SDP

open StretchDepth in
theorem solution {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : (Bits n → Bits N) → Finset (Bits n) → Bits N → ℝ) :
    avgPlanted p (fun G S _ z => F G S z) =
        (∑ z : Bits N, avgGS p fun G S => F G S z) / 2 ^ N ∧
      avgPlanted p (fun G S w z => F (Function.update G w z) S z) =
        (∑ w : Bits n, avgGS p fun G S => F G S (G w)) / 2 ^ n := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  unfold avgPlanted avgGS
  simp only [Finset.mul_sum, Finset.sum_div]
  constructor
  · calc _ = ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), ∑ z : Bits N,
            (2 : ℝ) ^ n * (setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, SDP.card_bits, Finset.mul_sum]
      _ = ∑ z : Bits N, ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
            (2 : ℝ) ^ n * (setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          exact SDP.rot3 _
      _ = _ := by
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          field_simp
  · calc _ = ∑ S : Finset (Bits n), ∑ w : Bits n, ∑ G : Bits n → Bits N, ∑ z : Bits N,
            setWeight p S * (F (Function.update G w z) S z / (2 ^ n * 2 ^ N)) /
              2 ^ (N * 2 ^ n) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          exact Finset.sum_comm
      _ = ∑ S : Finset (Bits n), ∑ w : Bits n, ∑ G : Bits n → Bits N,
            (2 : ℝ) ^ N * (setWeight p S * (F G S (G w) / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          apply Finset.sum_congr rfl; intro S _
          apply Finset.sum_congr rfl; intro w _
          rw [SDP.swap_update w (fun G z => setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) /
            2 ^ (N * 2 ^ n))]
          apply Finset.sum_congr rfl; intro G _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, SDP.card_bits]
      _ = ∑ w : Bits n, ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
            (2 : ℝ) ^ N * (setWeight p S * (F G S (G w) / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) :=
          SDP.rot3' _
      _ = _ := by
          apply Finset.sum_congr rfl; intro w _
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          field_simp
