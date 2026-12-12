-- Prove2me | solution 1 for OV99.n5_balanced_subcase_212_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:57:19.547572+00:00
-- url     : https://prove2.me/submissions/da33162b-ff74-4790-acc4-f63bff5534e5

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_30.hex_2b.Thm_OV99_ring_eq_of_norm
import Theorems.hex_57.hex_cd.Thm_OV99_sq_nonneg

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (p q : Int) (hq : 0 < q) (hdom : p * p < 24 * (q * q)) :
    let m2 := p * p
    let q2 := q * q
    let d1 := 24 * q2 - m2
    let d2 := 3 * m2 * m2 + 136 * m2 * q2 + 5808 * q2 * q2
    -- Pure polynomial identity in (m2, q2) without any division:
    10 * (6 * q2 * d2 + 128 * (66 * q2 + m2) * q2 * d1) - 17 * d1 * d2 =
      3 * (m2 - 4 * q2) * (m2 - 4 * q2) * (17 * m2 + 132 * q2) ∧
    0 < d1 ∧ 0 < d2 ∧
    0 ≤ 3 * (m2 - 4 * q2) * (m2 - 4 * q2) * (17 * m2 + 132 * q2) ∧
    (3 * (m2 - 4 * q2) * (m2 - 4 * q2) * (17 * m2 + 132 * q2) = 0 ↔ m2 = 4 * q2) := by
  have hm2 : 0 ≤ p * p := sq_nonneg p
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hm4 : 0 ≤ (p * p) * (p * p) := Int.mul_nonneg hm2 hm2
  have hmq : 0 ≤ (p * p) * (q * q) := Int.mul_nonneg hm2 (by omega)
  have hq4 : 0 < (q * q) * (q * q) := Int.mul_pos hq2 hq2
  have hid :
      10 * (6 * (q * q) * (3 * (p * p) * (p * p) + 136 * (p * p) * (q * q) + 5808 * (q * q) * (q * q)) +
            128 * (66 * (q * q) + p * p) * (q * q) * (24 * (q * q) - p * p)) -
      17 * (24 * (q * q) - p * p) * (3 * (p * p) * (p * p) + 136 * (p * p) * (q * q) + 5808 * (q * q) * (q * q)) =
      3 * (p * p - 4 * (q * q)) * (p * p - 4 * (q * q)) * (17 * (p * p) + 132 * (q * q)) := by
    let env : Nat → Int | 0 => p * p | 1 => q * q | _ => 0
    let vm := RExpr.var 0; let vq := RExpr.var 1
    let a := RExpr.add; let s := RExpr.sub; let m := RExpr.mul
    let d1 := s (m (RExpr.const 24) vq) vm
    let d2 := a (a (m (m (RExpr.const 3) vm) vm) (m (m (RExpr.const 136) vm) vq))
                (m (m (RExpr.const 5808) vq) vq)
    let eL := s (m (RExpr.const 10) (a (m (m (RExpr.const 6) vq) d2)
      (m (m (m (RExpr.const 128) (a (m (RExpr.const 66) vq) vm)) vq) d1)))
      (m (m (RExpr.const 17) d1) d2)
    let eR := m (m (m (RExpr.const 3) (s vm (m (RExpr.const 4) vq))) (s vm (m (RExpr.const 4) vq)))
                (a (m (RExpr.const 17) vm) (m (RExpr.const 132) vq))
    exact ring_eq_of_norm env eL eR (by decide)
  have hsq : 0 ≤ (p * p - 4 * (q * q)) * (p * p - 4 * (q * q)) := sq_nonneg _
  have hpos17 : 0 < 17 * (p * p) + 132 * (q * q) := by omega
  have hnn : 0 ≤ 3 * (p * p - 4 * (q * q)) * (p * p - 4 * (q * q)) * (17 * (p * p) + 132 * (q * q)) := by
    have h1 : 0 ≤ 3 * ((p * p - 4 * (q * q)) * (p * p - 4 * (q * q))) := by omega
    rw [Int.mul_assoc 3]
    exact Int.mul_nonneg h1 (by omega)
  refine ⟨hid, by omega, ?_, hnn, ?_⟩
  · have : 3 * (p * p) * (p * p) = 3 * ((p * p) * (p * p)) := Int.mul_assoc 3 _ _
    have : 136 * (p * p) * (q * q) = 136 * ((p * p) * (q * q)) := Int.mul_assoc 136 _ _
    have : 5808 * (q * q) * (q * q) = 5808 * ((q * q) * (q * q)) := Int.mul_assoc 5808 _ _
    omega
  · constructor
    · intro heq
      rw [Int.mul_assoc 3] at heq
      rcases Int.lt_or_eq_of_le hsq with hgt | hz
      · have : 0 < 3 * ((p * p - 4 * (q * q)) * (p * p - 4 * (q * q))) * (17 * (p * p) + 132 * (q * q)) :=
          Int.mul_pos (by omega) hpos17
        omega
      · have sqz : ∀ a : Int, a * a = 0 → a = 0 := by
          intro a ha
          rcases Int.lt_trichotomy a 0 with hlt | rfl | hgt
          · have := Int.mul_pos_of_neg_of_neg hlt hlt; omega
          · rfl
          · have := Int.mul_pos hgt hgt; omega
        have := sqz _ hz.symm
        omega
    · intro h4
      rw [h4]; simp
