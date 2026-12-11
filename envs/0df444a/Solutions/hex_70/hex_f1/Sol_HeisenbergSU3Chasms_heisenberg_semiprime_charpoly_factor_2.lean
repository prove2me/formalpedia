-- Prove2me | solution 2 for HeisenbergSU3Chasms.heisenberg_semiprime_charpoly_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:05:36.08519+00:00
-- url     : https://prove2.me/submissions/8b7df009-2d1d-47e4-b837-bd379a83b5ea

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (p q lam : Rat) :
    let a := p - 1
    let b := q - 1
    let c0 := (p * q + 2) / 2
    let m00 := c0 - 2 * a * b - lam
    let m01 := -2 * b
    let m02 := -2 * a
    let m10 := -2 * a * b
    let m11 := c0 + a - 2 * b - lam
    let m12 := -a
    let m20 := -2 * a * b
    let m21 := -b
    let m22 := c0 + b - 2 * a - lam
    let det3 := m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
                m02 * (m10 * m21 - m11 * m20)
    det3 = -((-2 * lam + p * q + 2) *
             (-4 * lam * lam - 4 * lam * p * q + 4 * lam * p + 4 * lam * q + 8 * lam +
              3 * p * p * q * q + 6 * p * p * q + 6 * p * q * q - 44 * p * q +
              20 * p + 20 * q - 20)) / 8 := by
  grind
