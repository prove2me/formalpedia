-- Prove2me | solution 2 for QuantumImmunology.T12_lagrange_cross_norm_3d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:26:27.479157+00:00
-- url     : https://prove2.me/submissions/c19df7b6-8226-42bf-a136-88c00211ebdf

import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (rx ry rz sx sy sz : Int) :
    let lx := ry * sz - rz * sy
    let ly := rz * sx - rx * sz
    let lz := rx * sy - ry * sx
    let dot := rx * sx + ry * sy + rz * sz
    lx * lx + ly * ly + lz * lz + dot * dot
      = (rx * rx + ry * ry + rz * rz) * (sx * sx + sy * sy + sz * sz) := by
  dsimp only
  -- Verify componentwise polynomial identity by expanding both sides into canonical monomials
  have hx : (ry * sz - rz * sy) * (ry * sz - rz * sy)
      = (ry * ry) * (sz * sz) - 2 * ((ry * sy) * (rz * sz)) + (rz * rz) * (sy * sy) := by
    rw [sq_sub_eq]
    have a1 : ry * sz * (ry * sz) = (ry * ry) * (sz * sz) := by
      rw [Int.mul_assoc ry sz (ry * sz), ← Int.mul_assoc sz ry sz, Int.mul_comm sz ry,
          Int.mul_assoc ry sz sz, ← Int.mul_assoc]
    have a2 : rz * sy * (rz * sy) = (rz * rz) * (sy * sy) := by
      rw [Int.mul_assoc rz sy (rz * sy), ← Int.mul_assoc sy rz sy, Int.mul_comm sy rz,
          Int.mul_assoc rz sy sy, ← Int.mul_assoc]
    have a3 : ry * sz * (rz * sy) = (ry * sy) * (rz * sz) := by
      rw [Int.mul_assoc ry sz (rz * sy), Int.mul_comm sz (rz * sy),
          Int.mul_assoc rz sy sz, Int.mul_comm rz (sy * sz), Int.mul_assoc sy sz rz,
          Int.mul_comm sz rz, ← Int.mul_assoc ry sy (rz * sz)]
    rw [a1, a2, a3]
  have hy : (rz * sx - rx * sz) * (rz * sx - rx * sz)
      = (rz * rz) * (sx * sx) - 2 * ((rz * sz) * (rx * sx)) + (rx * rx) * (sz * sz) := by
    rw [sq_sub_eq]
    have a1 : rz * sx * (rz * sx) = (rz * rz) * (sx * sx) := by
      rw [Int.mul_assoc rz sx (rz * sx), ← Int.mul_assoc sx rz sx, Int.mul_comm sx rz,
          Int.mul_assoc rz sx sx, ← Int.mul_assoc]
    have a2 : rx * sz * (rx * sz) = (rx * rx) * (sz * sz) := by
      rw [Int.mul_assoc rx sz (rx * sz), ← Int.mul_assoc sz rx sz, Int.mul_comm sz rx,
          Int.mul_assoc rx sz sz, ← Int.mul_assoc]
    have a3 : rz * sx * (rx * sz) = (rz * sz) * (rx * sx) := by
      rw [Int.mul_assoc rz sx (rx * sz), Int.mul_comm sx (rx * sz),
          Int.mul_assoc rx sz sx, Int.mul_comm rx (sz * sx), Int.mul_assoc sz sx rx,
          Int.mul_comm sx rx, ← Int.mul_assoc rz sz (rx * sx)]
    rw [a1, a2, a3]
  have hz : (rx * sy - ry * sx) * (rx * sy - ry * sx)
      = (rx * rx) * (sy * sy) - 2 * ((rx * sx) * (ry * sy)) + (ry * ry) * (sx * sx) := by
    rw [sq_sub_eq]
    have a1 : rx * sy * (rx * sy) = (rx * rx) * (sy * sy) := by
      rw [Int.mul_assoc rx sy (rx * sy), ← Int.mul_assoc sy rx sy, Int.mul_comm sy rx,
          Int.mul_assoc rx sy sy, ← Int.mul_assoc]
    have a2 : ry * sx * (ry * sx) = (ry * ry) * (sx * sx) := by
      rw [Int.mul_assoc ry sx (ry * sx), ← Int.mul_assoc sx ry sx, Int.mul_comm sx ry,
          Int.mul_assoc ry sx sx, ← Int.mul_assoc]
    have a3 : rx * sy * (ry * sx) = (rx * sx) * (ry * sy) := by
      rw [Int.mul_assoc rx sy (ry * sx), Int.mul_comm sy (ry * sx),
          Int.mul_assoc ry sx sy, Int.mul_comm ry (sx * sy), Int.mul_assoc sx sy ry,
          Int.mul_comm sy ry, ← Int.mul_assoc rx sx (ry * sy)]
    rw [a1, a2, a3]
  have hd : (rx * sx + ry * sy + rz * sz) * (rx * sx + ry * sy + rz * sz)
      = (rx * rx) * (sx * sx) + (ry * ry) * (sy * sy) + (rz * rz) * (sz * sz)
        + 2 * ((rx * sx) * (ry * sy)) + 2 * ((ry * sy) * (rz * sz)) + 2 * ((rz * sz) * (rx * sx)) := by
    simp only [Int.add_mul, Int.mul_add]
    have b1 : rx * sx * (rx * sx) = (rx * rx) * (sx * sx) := by
      rw [Int.mul_assoc rx sx (rx * sx), ← Int.mul_assoc sx rx sx, Int.mul_comm sx rx,
          Int.mul_assoc rx sx sx, ← Int.mul_assoc]
    have b2 : ry * sy * (ry * sy) = (ry * ry) * (sy * sy) := by
      rw [Int.mul_assoc ry sy (ry * sy), ← Int.mul_assoc sy ry sy, Int.mul_comm sy ry,
          Int.mul_assoc ry sy sy, ← Int.mul_assoc]
    have b3 : rz * sz * (rz * sz) = (rz * rz) * (sz * sz) := by
      rw [Int.mul_assoc rz sz (rz * sz), ← Int.mul_assoc sz rz sz, Int.mul_comm sz rz,
          Int.mul_assoc rz sz sz, ← Int.mul_assoc]
    have c1 : ry * sy * (rx * sx) = rx * sx * (ry * sy) := Int.mul_comm _ _
    have c2 : rz * sz * (ry * sy) = ry * sy * (rz * sz) := Int.mul_comm _ _
    have c3 : rx * sx * (rz * sz) = rz * sz * (rx * sx) := Int.mul_comm _ _
    rw [b1, b2, b3, c1, c2, c3]
    omega
  rw [hx, hy, hz, hd]
  simp only [Int.add_mul, Int.mul_add]
  omega
