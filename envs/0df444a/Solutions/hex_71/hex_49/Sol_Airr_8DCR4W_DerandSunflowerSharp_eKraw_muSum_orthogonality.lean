-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.eKraw_muSum_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:04:45.215751+00:00
-- url     : https://prove2.me/submissions/7d0e9066-5ff5-435e-93fd-382cb325ff0c

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right
import Theorems.hex_be.hex_bc.Thm_Airr_8DCR4W_DerandSunflowerSharp_eKraw_zero_left
import Theorems.hex_87.hex_ed.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_add
import Theorems.hex_6f.hex_21.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_congr
import Theorems.hex_dc.hex_36.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_const
import Theorems.hex_7d.hex_12.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_mul_const

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) :
    ∀ (m j1 j2 : Nat),
      muSum a b m (fun xs => eKraw a b j1 xs * eKraw a b j2 xs) =
      if j1 = j2 then (a + b) ^ m * (binom m j1 : Int) * (a * b) ^ j1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro j1 j2
    unfold muSum
    cases j1 with
    | zero =>
      cases j2 with
      | zero =>
        simp only [eKraw, binom, Int.pow_zero, Int.mul_one, Int.natCast_one, ↓reduceIte]
      | succ k2 =>
        simp only [eKraw, Int.mul_zero, reduceCtorEq, ↓reduceIte]
    | succ k1 =>
      cases j2 with
      | zero =>
        simp only [eKraw, Int.zero_mul, reduceCtorEq, ↓reduceIte]
      | succ k2 =>
        simp only [eKraw, Int.zero_mul]
        by_cases h : k1 + 1 = k2 + 1
        · simp only [h, ↓reduceIte, binom, Int.natCast_zero, Int.mul_zero, Int.zero_mul]
        · simp only [h, ↓reduceIte]
  | succ m ih =>
    intro j1 j2
    cases j1 with
    | zero =>
      cases j2 with
      | zero =>
        unfold muSum
        have hstep : (fun xs => eKraw a b 0 (false :: xs) * eKraw a b 0 (false :: xs)) = (fun _ => 1) := rfl
        have hstep2 : (fun xs => eKraw a b 0 (true :: xs) * eKraw a b 0 (true :: xs)) = (fun _ => 1) := rfl
        rw [hstep, hstep2, muSum_const]
        simp only [binom_zero_right, Int.natCast_one, Int.pow_zero, Int.mul_one, ↓reduceIte]
        rw [← Int.add_mul, Int.add_comm b a, ← Int.pow_succ']
      | succ k2 =>
        unfold muSum
        have hf : ∀ xs, eKraw a b 0 (false :: xs) * eKraw a b (k2 + 1) (false :: xs) =
            eKraw a b 0 xs * eKraw a b (k2 + 1) xs + a * (eKraw a b 0 xs * eKraw a b k2 xs) := by
          intro xs
          have hc : eKraw a b (k2 + 1) (false :: xs) = eKraw a b (k2 + 1) xs + a * eKraw a b k2 xs := rfl
          rw [eKraw_zero_left, eKraw_zero_left, hc, Int.one_mul, Int.one_mul, Int.one_mul]
        have ht : ∀ xs, eKraw a b 0 (true :: xs) * eKraw a b (k2 + 1) (true :: xs) =
            eKraw a b 0 xs * eKraw a b (k2 + 1) xs + (-b) * (eKraw a b 0 xs * eKraw a b k2 xs) := by
          intro xs
          have hc : eKraw a b (k2 + 1) (true :: xs) = eKraw a b (k2 + 1) xs + (-b) * eKraw a b k2 xs := rfl
          rw [eKraw_zero_left, eKraw_zero_left, hc, Int.one_mul, Int.one_mul, Int.one_mul]
        rw [muSum_congr a b m _ _ hf, muSum_congr a b m _ _ ht,
            muSum_add, muSum_add, muSum_mul_const, muSum_mul_const,
            ih 0 (k2 + 1), ih 0 k2]
        simp only [reduceCtorEq, ↓reduceIte, Int.zero_add]
        let X := (if 0 = k2 then (a + b) ^ m * (binom m 0 : Int) * (a * b) ^ 0 else 0)
        change b * (a * X) + a * (-b * X) = 0
        rw [← Int.mul_assoc b a X, ← Int.mul_assoc a (-b) X, Int.mul_neg, Int.mul_comm b a,
            Int.neg_mul, Int.add_right_neg]
    | succ k1 =>
      cases j2 with
      | zero =>
        unfold muSum
        have hf : ∀ xs, eKraw a b (k1 + 1) (false :: xs) * eKraw a b 0 (false :: xs) =
            eKraw a b (k1 + 1) xs * eKraw a b 0 xs + a * (eKraw a b k1 xs * eKraw a b 0 xs) := by
          intro xs
          have hc : eKraw a b (k1 + 1) (false :: xs) = eKraw a b (k1 + 1) xs + a * eKraw a b k1 xs := rfl
          rw [eKraw_zero_left, eKraw_zero_left, hc, Int.mul_one, Int.mul_one, Int.mul_one]
        have ht : ∀ xs, eKraw a b (k1 + 1) (true :: xs) * eKraw a b 0 (true :: xs) =
            eKraw a b (k1 + 1) xs * eKraw a b 0 xs + (-b) * (eKraw a b k1 xs * eKraw a b 0 xs) := by
          intro xs
          have hc : eKraw a b (k1 + 1) (true :: xs) = eKraw a b (k1 + 1) xs + (-b) * eKraw a b k1 xs := rfl
          rw [eKraw_zero_left, eKraw_zero_left, hc, Int.mul_one, Int.mul_one, Int.mul_one]
        rw [muSum_congr a b m _ _ hf, muSum_congr a b m _ _ ht,
            muSum_add, muSum_add, muSum_mul_const, muSum_mul_const,
            ih (k1 + 1) 0, ih k1 0]
        simp only [reduceCtorEq, ↓reduceIte, Int.zero_add]
        let X := (if k1 = 0 then (a + b) ^ m * (binom m k1 : Int) * (a * b) ^ k1 else 0)
        change b * (a * X) + a * (-b * X) = 0
        rw [← Int.mul_assoc b a X, ← Int.mul_assoc a (-b) X, Int.mul_neg, Int.mul_comm b a,
            Int.neg_mul, Int.add_right_neg]
      | succ k2 =>
        unfold muSum
        have hfalse : ∀ xs,
            eKraw a b (k1 + 1) (false :: xs) * eKraw a b (k2 + 1) (false :: xs) =
            (eKraw a b (k1 + 1) xs * eKraw a b (k2 + 1) xs +
              a * (eKraw a b (k1 + 1) xs * eKraw a b k2 xs)) +
            (a * (eKraw a b k1 xs * eKraw a b (k2 + 1) xs) +
              (a * a) * (eKraw a b k1 xs * eKraw a b k2 xs)) := by
          intro xs
          let u1 := eKraw a b (k1 + 1) xs
          let v1 := eKraw a b k1 xs
          let u2 := eKraw a b (k2 + 1) xs
          let v2 := eKraw a b k2 xs
          change (u1 + a * v1) * (u2 + a * v2) = (u1 * u2 + a * (u1 * v2)) + (a * (v1 * u2) + a * a * (v1 * v2))
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have c1 : u1 * (a * v2) = a * (u1 * v2) := by rw [Int.mul_left_comm]
          have c2 : a * v1 * u2 = a * (v1 * u2) := by rw [Int.mul_assoc]
          have c3 : a * v1 * (a * v2) = a * a * (v1 * v2) := by
            rw [Int.mul_assoc a v1 (a * v2), Int.mul_left_comm v1 a v2, ← Int.mul_assoc a a]
          rw [c1, c2, c3]
        have htrue : ∀ xs,
            eKraw a b (k1 + 1) (true :: xs) * eKraw a b (k2 + 1) (true :: xs) =
            (eKraw a b (k1 + 1) xs * eKraw a b (k2 + 1) xs +
              (-b) * (eKraw a b (k1 + 1) xs * eKraw a b k2 xs)) +
            ((-b) * (eKraw a b k1 xs * eKraw a b (k2 + 1) xs) +
              (b * b) * (eKraw a b k1 xs * eKraw a b k2 xs)) := by
          intro xs
          let u1 := eKraw a b (k1 + 1) xs
          let v1 := eKraw a b k1 xs
          let u2 := eKraw a b (k2 + 1) xs
          let v2 := eKraw a b k2 xs
          change (u1 + (-b) * v1) * (u2 + (-b) * v2) =
            (u1 * u2 + (-b) * (u1 * v2)) + ((-b) * (v1 * u2) + b * b * (v1 * v2))
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have c1 : u1 * (-b * v2) = -b * (u1 * v2) := by rw [Int.mul_left_comm]
          have c2 : -b * v1 * u2 = -b * (v1 * u2) := by rw [Int.mul_assoc]
          have c3 : -b * v1 * (-b * v2) = b * b * (v1 * v2) := by
            rw [Int.mul_assoc (-b) v1 (-b * v2), Int.mul_left_comm v1 (-b) v2,
                ← Int.mul_assoc (-b) (-b), Int.neg_mul_neg]
          rw [c1, c2, c3]
        rw [muSum_congr a b m _ _ hfalse, muSum_congr a b m _ _ htrue,
            muSum_add, muSum_add, muSum_add, muSum_add, muSum_add, muSum_add,
            muSum_mul_const, muSum_mul_const, muSum_mul_const,
            muSum_mul_const, muSum_mul_const, muSum_mul_const]
        let S_uu := muSum a b m (fun xs => eKraw a b (k1 + 1) xs * eKraw a b (k2 + 1) xs)
        let S_uv := muSum a b m (fun xs => eKraw a b (k1 + 1) xs * eKraw a b k2 xs)
        let S_vu := muSum a b m (fun xs => eKraw a b k1 xs * eKraw a b (k2 + 1) xs)
        let S_vv := muSum a b m (fun xs => eKraw a b k1 xs * eKraw a b k2 xs)
        have hcomb :
            b * ((S_uu + a * S_uv) + (a * S_vu + a * a * S_vv)) +
            a * ((S_uu + -b * S_uv) + (-b * S_vu + b * b * S_vv)) =
            (a + b) * S_uu + (a * b) * (a + b) * S_vv := by
          have x1 : b * (a * S_uv) + a * (-b * S_uv) = 0 := by
            rw [← Int.mul_assoc b a, ← Int.mul_assoc a (-b), Int.mul_neg, Int.mul_comm b a,
                Int.neg_mul, Int.add_right_neg]
          have x2 : b * (a * S_vu) + a * (-b * S_vu) = 0 := by
            rw [← Int.mul_assoc b a, ← Int.mul_assoc a (-b), Int.mul_neg, Int.mul_comm b a,
                Int.neg_mul, Int.add_right_neg]
          have x3 : b * S_uu + a * S_uu = (a + b) * S_uu := by
            rw [← Int.add_mul, Int.add_comm b a]
          have x4 : b * (a * a * S_vv) + a * (b * b * S_vv) = a * b * (a + b) * S_vv := by
            have t1 : b * (a * a * S_vv) = (a * b * a) * S_vv := by
              rw [← Int.mul_assoc b (a * a), ← Int.mul_assoc b a a, Int.mul_comm b a]
            have t2 : a * (b * b * S_vv) = (a * b * b) * S_vv := by
              rw [← Int.mul_assoc a (b * b), ← Int.mul_assoc a b b]
            rw [t1, t2, ← Int.add_mul, ← Int.mul_add]
          rw [Int.mul_add b, Int.mul_add b, Int.mul_add b,
              Int.mul_add a, Int.mul_add a, Int.mul_add a]
          omega
        change b * ((S_uu + a * S_uv) + (a * S_vu + a * a * S_vv)) +
            a * ((S_uu + -b * S_uv) + (-b * S_vu + b * b * S_vv)) = _
        rw [hcomb]
        have huu : S_uu = if k1 + 1 = k2 + 1 then (a + b) ^ m * (binom m (k1 + 1) : Int) * (a * b) ^ (k1 + 1) else 0 :=
          ih (k1 + 1) (k2 + 1)
        have hvv : S_vv = if k1 = k2 then (a + b) ^ m * (binom m k1 : Int) * (a * b) ^ k1 else 0 :=
          ih k1 k2
        rw [huu, hvv]
        by_cases h : k1 = k2
        · subst h
          simp only [↓reduceIte]
          have hpas : (binom (m + 1) (k1 + 1) : Int) = (binom m k1 : Int) + (binom m (k1 + 1) : Int) := by
            change ((binom m k1 + binom m (k1 + 1) : Nat) : Int) = _
            exact Int.natCast_add _ _
          rw [hpas]
          have t1 : (a + b) * ((a + b) ^ m * (binom m (k1 + 1) : Int) * (a * b) ^ (k1 + 1)) =
              (a + b) ^ (m + 1) * (binom m (k1 + 1) : Int) * (a * b) ^ (k1 + 1) := by
            rw [← Int.mul_assoc (a + b) ((a + b) ^ m * (binom m (k1 + 1) : Int)),
                ← Int.mul_assoc (a + b) ((a + b) ^ m), ← Int.pow_succ']
          have t2 : a * b * (a + b) * ((a + b) ^ m * (binom m k1 : Int) * (a * b) ^ k1) =
              (a + b) ^ (m + 1) * (binom m k1 : Int) * (a * b) ^ (k1 + 1) := by
            rw [Int.mul_assoc (a * b) (a + b),
                ← Int.mul_assoc (a + b) ((a + b) ^ m * (binom m k1 : Int)),
                ← Int.mul_assoc (a + b) ((a + b) ^ m), ← Int.pow_succ',
                Int.mul_left_comm (a * b) ((a + b) ^ (m + 1) * (binom m k1 : Int)) ((a * b) ^ k1),
                ← Int.pow_succ']
          rw [t1, t2, Int.mul_add, Int.add_mul, Int.add_comm]
        · have hne : k1 + 1 ≠ k2 + 1 := by omega
          simp only [hne, h, ↓reduceIte, Int.mul_zero, Int.add_zero]
