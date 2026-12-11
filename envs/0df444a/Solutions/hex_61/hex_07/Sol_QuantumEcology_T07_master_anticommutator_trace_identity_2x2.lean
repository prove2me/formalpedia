-- Prove2me | solution 1 for QuantumEcology.T07_master_anticommutator_trace_identity_2x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:14:43.480296+00:00
-- url     : https://prove2.me/submissions/0a73444d-4a31-45f4-8b2a-afcec1460851

import Theorems.hex_0d.hex_c2.Thm_QuantumEcology_two_mul_eq

open QuantumEcology

theorem solution
    (y1 y2 y3 h1 h2 h3 s1 s2 s3 : Int) :
    -- Compute (Y*S + S*Y) entries:
    let d11 := 2 * y1 * s1 + 2 * y2 * s2
    let d12 := y1 * s2 + y2 * s3 + s1 * y2 + s2 * y3
    let d22 := 2 * y2 * s2 + 2 * y3 * s3
    -- LHS = Tr(Y*(H*D + D*H)) = 2 * Tr(Y*H*D) since Y, H, D are symmetric:
    -- Tr(Y*H*D) = (y1*h1 + y2*h2)*d11 + ((y1*h2 + y2*h3) + (y2*h1 + y3*h2))*d12 + (y2*h2 + y3*h3)*d22
    let lhs := 2 * ((y1 * h1 + y2 * h2) * d11
                  + (y1 * h2 + y2 * h3 + y2 * h1 + y3 * h2) * d12
                  + (y2 * h2 + y3 * h3) * d22)
    -- Term A: 2 * Tr(Y*H*Y*S)
    -- (Y*H*Y) entries:
    let q11 := y1 * (h1 * y1 + h2 * y2) + y2 * (h2 * y1 + h3 * y2)
    let q12 := y1 * (h1 * y2 + h2 * y3) + y2 * (h2 * y2 + h3 * y3)
    let q22 := y2 * (h1 * y2 + h2 * y3) + y3 * (h2 * y2 + h3 * y3)
    let termA := 2 * (q11 * s1 + 2 * q12 * s2 + q22 * s3)
    -- Term B: Tr(Y^2 * (H*S + S*H))
    let y2_11 := y1 * y1 + y2 * y2
    let y2_12 := y1 * y2 + y2 * y3
    let y2_22 := y2 * y2 + y3 * y3
    let hs11 := 2 * (h1 * s1 + h2 * s2)
    let hs12 := h1 * s2 + h2 * s3 + s1 * h2 + s2 * h3
    let hs22 := 2 * (h2 * s2 + h3 * s3)
    let termB := y2_11 * hs11 + 2 * y2_12 * hs12 + y2_22 * hs22
    lhs = termA + termB := by
  intro d11 d12 d22 lhs q11 q12 q22 termA y2_11 y2_12 y2_22 hs11 hs12 hs22 termB
  dsimp only [d11, d12, d22, lhs, q11, q12, q22, termA, y2_11, y2_12, y2_22, hs11, hs12, hs22, termB]
  simp only [two_mul_eq, Int.add_mul, Int.mul_add]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega
