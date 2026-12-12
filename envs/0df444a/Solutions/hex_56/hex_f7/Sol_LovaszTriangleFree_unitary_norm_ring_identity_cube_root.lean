-- Prove2me | solution 1 for LovaszTriangleFree.unitary_norm_ring_identity_cube_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:45:09.740836+00:00
-- url     : https://prove2.me/submissions/a0b8dd38-3e42-47ef-a67d-deecab5b0304

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
import Theorems.hex_f4.hex_10.Thm_LovaszTriangleFree_cr_add_left_cancel
import Theorems.hex_f9.hex_39.Thm_LovaszTriangleFree_cr_add_zero
import Theorems.hex_45.hex_86.Thm_LovaszTriangleFree_cr_mul_one
import Theorems.hex_d9.hex_8e.Thm_LovaszTriangleFree_cr_mul_zero
import Theorems.hex_28.hex_eb.Thm_LovaszTriangleFree_cr_right_distrib

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (x xbar : R)
    (hnorm : C.mul x xbar = C.one)
    (hsum : C.mul (C.add C.one x) (C.add C.one xbar) = C.one) :
    C.add (C.add (C.mul x x) x) C.one = C.zero ∧
    C.mul (C.mul x x) x = C.one ∧
    (F4.ring.mul F4.w F4.w2 = F4.ring.one ∧
     F4.ring.mul (F4.ring.add F4.ring.one F4.w) (F4.ring.add F4.ring.one F4.w2) = F4.ring.one) := by
  have hexp : C.add C.one (C.add (C.add xbar x) C.one) = C.add C.one C.zero := by
    calc
      C.add C.one (C.add (C.add xbar x) C.one)
          = C.add (C.add C.one xbar) (C.add x C.one) := by
            rw [C.add_assoc xbar x C.one, ← C.add_assoc C.one xbar (C.add x C.one)]
      _ = C.add (C.add (C.mul C.one C.one) (C.mul C.one xbar)) (C.add (C.mul x C.one) (C.mul x xbar)) := by
            rw [C.one_mul, C.one_mul, cr_mul_one, hnorm]
      _ = C.add (C.mul C.one (C.add C.one xbar)) (C.mul x (C.add C.one xbar)) := by
            rw [← C.left_distrib, ← C.left_distrib]
      _ = C.mul (C.add C.one x) (C.add C.one xbar) := by
            rw [← cr_right_distrib]
      _ = C.one := hsum
      _ = C.add C.one C.zero := (cr_add_zero C C.one).symm
  have hlin : C.add (C.add xbar x) C.one = C.zero := cr_add_left_cancel C hexp
  have hquad : C.add (C.add (C.mul x x) x) C.one = C.zero := by
    have hmul : C.mul x (C.add (C.add xbar x) C.one) = C.zero := by
      rw [hlin, cr_mul_zero]
    calc
      C.add (C.add (C.mul x x) x) C.one
          = C.add (C.add C.one (C.mul x x)) x := by
            rw [C.add_comm (C.add (C.mul x x) x) C.one, ← C.add_assoc]
      _ = C.add (C.add (C.mul x xbar) (C.mul x x)) (C.mul x C.one) := by
            rw [hnorm, cr_mul_one]
      _ = C.add (C.mul x (C.add xbar x)) (C.mul x C.one) := by
            rw [← C.left_distrib]
      _ = C.mul x (C.add (C.add xbar x) C.one) := by
            rw [← C.left_distrib]
      _ = C.zero := hmul
  have hcube : C.mul (C.mul x x) x = C.one := by
    have hmul2 : C.mul x (C.add (C.add (C.mul x x) x) C.one) = C.zero := by
      rw [hquad, cr_mul_zero]
    have hsum3 : C.add (C.add (C.mul x x) x) (C.mul (C.mul x x) x) = C.zero := by
      calc
        C.add (C.add (C.mul x x) x) (C.mul (C.mul x x) x)
            = C.add (C.mul (C.mul x x) x) (C.add (C.mul x x) x) := C.add_comm _ _
        _ = C.add (C.add (C.mul (C.mul x x) x) (C.mul x x)) x := (C.add_assoc _ _ _).symm
        _ = C.add (C.add (C.mul x (C.mul x x)) (C.mul x x)) (C.mul x C.one) := by
              rw [C.mul_comm (C.mul x x) x, cr_mul_one]
        _ = C.add (C.mul x (C.add (C.mul x x) x)) (C.mul x C.one) := by
              rw [← C.left_distrib]
        _ = C.mul x (C.add (C.add (C.mul x x) x) C.one) := by
              rw [← C.left_distrib]
        _ = C.zero := hmul2
    have heq : C.add (C.add (C.mul x x) x) (C.mul (C.mul x x) x) =
               C.add (C.add (C.mul x x) x) C.one := by
      rw [hsum3, hquad]
    exact cr_add_left_cancel C heq
  exact ⟨hquad, hcube, ⟨rfl, rfl⟩⟩
