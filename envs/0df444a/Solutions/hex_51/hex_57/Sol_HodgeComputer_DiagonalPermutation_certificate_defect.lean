-- Prove2me | solution 1 for HodgeComputer.DiagonalPermutation.certificate_defect
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T15:51:13.020961+00:00
-- url     : https://prove2.me/submissions/b39419ff-88cc-46d0-a5b9-fb3f048026f6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Theorems.hex_32.hex_96.Thm_HodgeComputer_DiagonalPermutation_normalChart_degree_ten_witness
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false
noncomputable section

open HodgeComputer HodgeComputer.DiagonalPermutation MvPolynomial

theorem solution :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      defect F A (NormalChart.denominator F S) 1 (NormalChart.numerator F A S W) = F ^ 2 * Q := by
  obtain ⟨S, W, Q, hSne, hShom10, hFS, hWhom11, hcert⟩ :=
    HodgeComputer.DiagonalPermutation.normalChart_degree_ten_witness
  -- A nonzero homogeneous polynomial of degree ten has total degree ten.
  have hdeg : S.totalDegree = 10 := hShom10.totalDegree hSne
  refine ⟨S, W, Q, hSne, ?_, hFS, ?_, hcert⟩
  · rw [hdeg]
    exact hShom10
  · intro j
    rw [hdeg]
    simpa using hWhom11 j
