-- Prove2me | solution 2 for HeisenbergDavenport.commutator_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:05:49.798759+00:00
-- url     : https://prove2.me/submissions/eaa16fdc-43db-486b-a43c-73aa8c2d4ef2

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_30.hex_77.Thm_HeisenbergDavenport_two_mul_inv2_mod

open HeisenbergDavenport

theorem solution (k : Nat) (u v : HElem) :
    HEqMod k (hmul k (hmul k (hinv u) (hinv v)) (hmul k u v)) ⟨0, 0, det2 u v⟩ := by
  have hexact :
      hmul k (hmul k (hinv u) (hinv v)) (hmul k u v) = ⟨0, 0, 2 * inv2 k * det2 u v⟩ := by
    unfold hmul hinv det2
    have hdet1 : (-u.x) * (-v.y) - (-u.y) * (-v.x) = u.x * v.y - u.y * v.x := by
      simp [Int.neg_mul, Int.mul_neg]
    have hdet2 : (-u.x + -v.x) * (u.y + v.y) - (-u.y + -v.y) * (u.x + v.x) = 0 := by
      have hx : -u.x + -v.x = -(u.x + v.x) := by omega
      have hy : -u.y + -v.y = -(u.y + v.y) := by omega
      rw [hx, hy]
      simp only [Int.neg_mul]
      rw [Int.mul_comm (u.x + v.x) (u.y + v.y)]
      omega
    rw [hdet1, hdet2]
    simp only [HElem.mk.injEq]
    refine ⟨by omega, by omega, ?_⟩
    have hadd :
        -u.a + -v.a + inv2 k * (u.x * v.y - u.y * v.x) +
          (u.a + v.a + inv2 k * (u.x * v.y - u.y * v.x)) + inv2 k * 0 =
        inv2 k * (u.x * v.y - u.y * v.x) + inv2 k * (u.x * v.y - u.y * v.x) := by omega
    rw [hadd]
    have h2 : ∀ z : Int, 2 * inv2 k * z = inv2 k * z + inv2 k * z := by
      intro z
      rw [Int.mul_assoc, Int.two_mul]
    rw [h2]
  rw [hexact]
  unfold HEqMod hmod
  simp only [HElem.mk.injEq, true_and]
  rw [Int.mul_emod, two_mul_inv2_mod, ← Int.mul_emod, Int.one_mul]
