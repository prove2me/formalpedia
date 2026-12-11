-- Prove2me | solution 1 for QuantumMorphogenesis.T03_bloch_cross_product_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:16:27.047606+00:00
-- url     : https://prove2.me/submissions/bd52b86e-3590-4a86-bbde-1340b6dc481f

import Mathlib

theorem solution (rx ry rz wx wy wz : Int) :
    rx * (ry * wz - rz * wy) + ry * (rz * wx - rx * wz) + rz * (rx * wy - ry * wx) = 0 := by ring
