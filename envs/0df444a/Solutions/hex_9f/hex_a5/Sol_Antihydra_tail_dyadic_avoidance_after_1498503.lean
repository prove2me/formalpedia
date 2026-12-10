-- Prove2me | solution 1 for Antihydra.tail_dyadic_avoidance_after_1498503
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T00:50:45.306105+00:00
-- url     : https://prove2.me/submissions/4c247446-7458-4f03-860c-e35bca420b1f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_14.hex_65.Def_AntihydraTwoOrder
import Theorems.hex_de.hex_43.Thm_Antihydra_odd_run_counter_exact
import Theorems.hex_7b.hex_6c.Thm_Antihydra_twoOrder_dvd_iff
import Theorems.hex_89.hex_88.Thm_Antihydra_nonneg_first_2996805
import Theorems.hex_95.hex_8d.Thm_Antihydra_tail_dyadic_avoidance_after_2996805

theorem solution
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, a n % 4 = 2 → 0 ≤ b n →
      1498503 < n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1) →
      ¬ (2 ^ ((b n).toNat + 4) ∣ 3 * a n - 2) := by
  intro n h4 hb _ hdvd
  have ha2 : ∀ k, 2 ≤ a k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => rw [a_rec]; omega
  by_cases hbig : 2996805 < n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1)
  · exact Antihydra.tail_dyadic_avoidance_after_2996805 a b a_ini a_rec b_ini b_rec n h4 hb hbig hdvd
  · have hnn := Antihydra.nonneg_first_2996805 a b a_ini a_rec b_ini b_rec
      (n + 1 + Antihydra.twoOrder ((3 * a n) / 2 - 1)) (by omega)
    have hex := Antihydra.odd_run_counter_exact a b ha2 a_rec b_rec (n + 1)
    rw [a_rec n] at hex
    have hb1 : b (n + 1) = b n + 2 := by rw [b_rec]; simp [show a n % 2 = 0 by omega]
    have hpos : 0 < 3 * a n / 2 - 1 := by have := ha2 n; omega
    have h2 : 3 * a n - 2 = 2 * (3 * a n / 2 - 1) := by omega
    rw [h2, show (b n).toNat + 4 = ((b n).toNat + 3) + 1 by omega, Nat.pow_succ,
      Nat.mul_comm _ 2] at hdvd
    have hd : 2 ^ ((b n).toNat + 3) ∣ 3 * a n / 2 - 1 :=
      Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd
    have hle := (Antihydra.twoOrder_dvd_iff _ hpos _).1 hd
    have := Int.toNat_of_nonneg hb
    omega
