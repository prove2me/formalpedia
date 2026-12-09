-- Prove2me | solution 1 for RecoverabilityGeometryV2.ising4_chain_markov_marginalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:50:32.401273+00:00
-- url     : https://prove2.me/submissions/8b082905-c203-4884-8fe3-6dee0f052d68

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (wSame wDiff : Int) (s0 s1 s2 s3 : Bool) :
    ising4Weight wSame wDiff s0 s1 s2 s3 * ising4MargB wSame wDiff s1 =
    ising4MargAB wSame wDiff s0 s1 * ising4MargBC wSame wDiff s1 s2 s3 := by
  have hfac : ∀ (a b c d : Int), (a * b) * (c * d) = (a * d) * (c * b) := by
    intro a b c d
    calc (a * b) * (c * d) = a * (b * (c * d)) := by rw [Int.mul_assoc]
      _ = a * ((c * d) * b) := by rw [Int.mul_comm b (c * d)]
      _ = a * ((d * c) * b) := by rw [Int.mul_comm c d]
      _ = a * (d * (c * b)) := by rw [Int.mul_assoc d c b]
      _ = (a * d) * (c * b) := by rw [← Int.mul_assoc]
  have hAB : ∀ x : Bool, ising4MargAB wSame wDiff x s1 =
      isingBond wSame wDiff x s1 *
        (isingBond wSame wDiff s1 false * isingBond wSame wDiff false false +
         isingBond wSame wDiff s1 false * isingBond wSame wDiff false true +
         isingBond wSame wDiff s1 true * isingBond wSame wDiff true false +
         isingBond wSame wDiff s1 true * isingBond wSame wDiff true true) := by
    intro x
    simp only [ising4MargAB, ising4Weight, Int.mul_assoc, Int.mul_add]
  have hBC : ising4MargBC wSame wDiff s1 s2 s3 =
      (isingBond wSame wDiff false s1 + isingBond wSame wDiff true s1) *
        (isingBond wSame wDiff s1 s2 * isingBond wSame wDiff s2 s3) := by
    simp only [ising4MargBC, ising4Weight, Int.mul_assoc, Int.add_mul]
  have hB : ising4MargB wSame wDiff s1 =
      (isingBond wSame wDiff false s1 + isingBond wSame wDiff true s1) *
        (isingBond wSame wDiff s1 false * isingBond wSame wDiff false false +
         isingBond wSame wDiff s1 false * isingBond wSame wDiff false true +
         isingBond wSame wDiff s1 true * isingBond wSame wDiff true false +
         isingBond wSame wDiff s1 true * isingBond wSame wDiff true true) := by
    simp only [ising4MargB, hAB, Int.add_mul]
  rw [hAB s0, hBC, hB]
  unfold ising4Weight
  rw [Int.mul_assoc (isingBond wSame wDiff s0 s1)]
  exact hfac _ _ _ _
