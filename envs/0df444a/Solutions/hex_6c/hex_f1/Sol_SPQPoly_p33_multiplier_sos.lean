-- Prove2me | solution 1 for SPQPoly.p33_multiplier_sos
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T07:07:23.56198+00:00
-- url     : https://prove2.me/submissions/af865281-f3af-4cb7-8598-dd6bc165cfe8

import Definitions.hex_b6.hex_77.Def_SPQPoly_p33

open MvPolynomial SPQPoly

private abbrev P := MvPolynomial (Fin 3) ℝ

private noncomputable def weightedSq (c : ℝ) (f : P) : P := C c * f ^ 2

private theorem weightedSq_isSumSq (c : ℝ) (hc : 0 ≤ c) (f : P) :
    IsSumSq (weightedSq c f) := by
  have h : (C (Real.sqrt c) * f) ^ 2 = weightedSq c f := by
    rw [weightedSq, mul_pow, ← map_pow, Real.sq_sqrt hc]
  rw [← h, pow_two]
  exact IsSumSq.mul_self _

-- Complete squares in the Gram matrix of Ahmadi–Dibek–Hall, Theorem 3.3,
-- p. 12. Group the monomials by the permutations of x, y, z.
-- These terms are unchanged by cyclic permutation.
private noncomputable def invariantPart (x y z : P) : P :=
  let radius := x ^ 2 + y ^ 2 + z ^ 2
  let pairs := x * y + y * z + z * x
  let cubes := x ^ 3 + y ^ 3 + z ^ 3
  let mixed := x ^ 2 * (y + z) + y ^ 2 * (z + x) + z ^ 2 * (x + y)
  let xyz := x * y * z
  weightedSq (1 / 5328) (74 * radius + 147 * pairs) +
    weightedSq (49 / 1776) pairs +
    weightedSq (1 / 15552) (108 * (x + y + z) + 43 * cubes + 9 * mixed - 9 * xyz) +
    weightedSq (1 / 51865920) (3335 * cubes - 387 * mixed - 5445 * xyz) +
    weightedSq (1 / 504948988320) (225311 * mixed + 480900 * xyz) +
    weightedSq (3841407 / 12617416) xyz +
    weightedSq (13 / 224) ((x - y) * (x - z) * (y - z))

-- The other terms occur in triples, one for each choice of distinguished variable.
private noncomputable def cyclicPart (x y z : P) : P :=
  let pairs := 2 * y * z - x * z - x * y
  let cubes := 2 * x ^ 3 - y ^ 3 - z ^ 3
  let mixed := 2 * (y * z * (y + z)) - z * x * (z + x) - x * y * (x + y)
  let skew := z * x * (z - x) - x * y * (x - y)
  weightedSq (1 / 44496) (103 * (2 * x ^ 2 - y ^ 2 - z ^ 2) - 75 * pairs) +
    weightedSq (41 / 7416) pairs +
    weightedSq (1 / 46656) (108 * (2 * x - y - z) - 38 * cubes - 27 * mixed - 90 * skew) +
    weightedSq (1 / 43623360) (1870 * cubes + 216 * mixed - 2439 * skew) +
    weightedSq (1 / 1133908997760) (300778 * mixed + 37113 * skew) +
    weightedSq (477121 / 134748544) skew

theorem solution : IsSumSq ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * p33) := by
  let x : P := X 0
  let y : P := X 1
  let z : P := X 2
  have cert : (x ^ 2 + y ^ 2 + z ^ 2) * p33 =
      invariantPart x y z + cyclicPart x y z + cyclicPart y z x + cyclicPart z x y := by
    apply MvPolynomial.funext
    intro v
    simp only [x, y, z, p33, invariantPart, cyclicPart, weightedSq, map_add, map_mul, map_pow,
      map_sub, map_ofNat, eval_C, eval_X]
    ring
  have hinv (a b c : P) : IsSumSq (invariantPart a b c) := by
    unfold invariantPart
    dsimp only
    repeat' apply IsSumSq.add
    all_goals
      apply weightedSq_isSumSq
      norm_num
  have hcyc (a b c : P) : IsSumSq (cyclicPart a b c) := by
    unfold cyclicPart
    dsimp only
    repeat' apply IsSumSq.add
    all_goals
      apply weightedSq_isSumSq
      norm_num
  change IsSumSq ((x ^ 2 + y ^ 2 + z ^ 2) * p33)
  rw [cert]
  exact (((hinv x y z).add (hcyc x y z)).add (hcyc y z x)).add (hcyc z x y)
