-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_root_bracket_and_vertex_ordering_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:33:54.109418+00:00
-- url     : https://prove2.me/submissions/849d0cfa-c200-43d6-8beb-97bb48731f6a

import Mathlib.Tactic
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let a1 := q * q * A + q * A - 1
    let x_big := q * q * A - 1
    let x_mid := q * A - 1
    let x0_num := 2 * q * q * A - q - 2
    a1 < x0_num ∧
    x0_num < 2 * x_big ∧
    (2 * x_big - a1) < (a1 - 2 * x_mid) ∧
    4 * twistedGaloisPoly q A x_big > 0 ∧
    (x0_num * x0_num - 2 * (q * q * A - q - 2) * x0_num - 4 * (q * q * q * A - q - 1)) < 0 := by
  intro a1 x_big x_mid x0_num
  have h1 : 0 < q * A := by nlinarith
  have h2 : q * q * A ≥ 2 * (q * A) := by nlinarith
  have h3 : q * A ≥ 6 := by nlinarith
  have h4 : q * q * q * A ≥ 2 * (q * q * A) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [a1, x0_num]; nlinarith
  · simp only [x0_num, x_big]; nlinarith
  · simp only [a1, x_big, x_mid]; nlinarith
  · simp only [twistedGaloisPoly, x_big]; nlinarith
  · simp only [x0_num]; nlinarith
