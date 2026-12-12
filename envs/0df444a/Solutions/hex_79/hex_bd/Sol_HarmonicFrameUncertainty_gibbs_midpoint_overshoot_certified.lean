-- Prove2me | solution 1 for HarmonicFrameUncertainty.gibbs_midpoint_overshoot_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:47:46.524193+00:00
-- url     : https://prove2.me/submissions/f137c3d1-f015-4b7b-9ebc-0b6fb28560f3

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (N : Nat) (hN : 2 ≤ N) :
    let D : Int := 100000
    let pU : Int := 314160
    let siL : Int := 185193
    (12732 * pU < 40000 * D) ∧
    (11104 * (36 * (N : Int) * (N : Int) * pU * D * D) <
      10000 * (2 * siL * (36 * (N : Int) * (N : Int) * D * D) - pU * pU * pU)) := by
  dsimp only
  constructor
  · decide
  · have hlin : ∀ K : Int, 4 ≤ K →
        11104 * (36 * K * 314160 * 100000 * 100000) <
          10000 * (2 * 185193 * (36 * K * 100000 * 100000) - 314160 * 314160 * 314160) := by
      intro K hK; omega
    have hN2 : (4 : Int) ≤ (N : Int) * (N : Int) := by
      have hNi : (2 : Int) ≤ (N : Int) := by omega
      exact Int.mul_le_mul hNi hNi (by omega) (by omega)
    rw [Int.mul_assoc 36 (N : Int) (N : Int)]
    exact hlin ((N : Int) * (N : Int)) hN2
