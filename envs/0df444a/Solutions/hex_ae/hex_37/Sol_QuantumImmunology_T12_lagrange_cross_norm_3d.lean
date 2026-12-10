-- Prove2me | solution 1 for QuantumImmunology.T12_lagrange_cross_norm_3d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:25:45.679747+00:00
-- url     : https://prove2.me/submissions/292c06ea-4b5c-467b-bef7-872541b27698

import Mathlib.Tactic

theorem solution (rx ry rz sx sy sz : Int) :
    let lx := ry * sz - rz * sy
    let ly := rz * sx - rx * sz
    let lz := rx * sy - ry * sx
    let dot := rx * sx + ry * sy + rz * sz
    lx * lx + ly * ly + lz * lz + dot * dot
      = (rx * rx + ry * ry + rz * rz) * (sx * sx + sy * sy + sz * sz) := by
  intro lx ly lz dot
  simp only [lx, ly, lz, dot]
  ring
