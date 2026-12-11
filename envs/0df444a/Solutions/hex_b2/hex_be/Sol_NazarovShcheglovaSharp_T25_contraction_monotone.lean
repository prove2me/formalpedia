-- Prove2me | solution 1 for NazarovShcheglovaSharp.T25_contraction_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:24:04.098542+00:00
-- url     : https://prove2.me/submissions/5db55b24-afce-4328-abd8-eb6050dff896

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (m1 m2 : Nat) (h : m1 ≤ m2) :
    15 * (2 * m1 - 1) ≤ 15 * (2 * m2 - 1) := by omega
