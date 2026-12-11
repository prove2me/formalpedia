-- Prove2me | solution 1 for DualChowExtensions.sparse_paving_wd_monotonicity_all_j
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:12:18.296315+00:00
-- url     : https://prove2.me/submissions/1989f171-e253-4f57-bf7c-85769ffd650a

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution
    (C φj φjp Pj Rj : Int)
    (hC : 0 ≤ C) (hφjp_nn : 0 ≤ φjp) (hφ_dec : φjp ≤ φj) (hC_ge : φj ≤ C)
    (hPj : 0 ≤ Pj) (hRj : 0 ≤ Rj) :
    let wj := C + Pj
    let wjp := C + Pj + φj
    let dj := C + Rj
    let djp := dj - C + φjp
    wj * djp ≤ wjp * dj := by
  intro wj wjp dj djp
  have hid : wjp * dj - wj * djp
           = C * (C + φj - φjp) + (C - φjp) * Pj + φj * Rj := by
    have h1 : wjp * dj - wj * djp = (C - φjp) * wj + φj * dj := by
      have hw : wjp = wj + φj := rfl
      have hd : djp = dj - (C - φjp) := by dsimp only [djp]; omega
      rw [hw, hd, Int.add_mul, Int.mul_sub, Int.mul_comm wj (C - φjp)]
      omega
    rw [h1]
    have h2 : (C - φjp) * wj = (C - φjp) * C + (C - φjp) * Pj := by
      dsimp only [wj]; exact Int.mul_add _ _ _
    have h3 : φj * dj = φj * C + φj * Rj := by
      dsimp only [dj]; exact Int.mul_add _ _ _
    rw [h2, h3]
    have h4 : (C - φjp) * C + φj * C = C * (C + φj - φjp) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_comm φjp C, Int.mul_comm φj C]
      omega
    omega
  have t1 : 0 ≤ C * (C + φj - φjp) := Int.mul_nonneg hC (by omega)
  have t2 : 0 ≤ (C - φjp) * Pj := Int.mul_nonneg (by omega) hPj
  have t3 : 0 ≤ φj * Rj := Int.mul_nonneg (by omega) hRj
  omega
