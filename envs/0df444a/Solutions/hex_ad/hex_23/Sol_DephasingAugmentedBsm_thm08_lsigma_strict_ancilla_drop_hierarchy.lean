-- Prove2me | solution 1 for DephasingAugmentedBsm.thm08_lsigma_strict_ancilla_drop_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:05:58.168533+00:00
-- url     : https://prove2.me/submissions/eeec64c2-b081-4da9-af0b-19fe70830884

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (L D SigN : Int)
    (_hD : 0 < D) (hL0 : 0 < L) (_hL1 : L < D) (hSig_lb : D ^ 2 + L * D < SigN * L) :
    -- (1) 1/Sigma < lam/(1 + lam)  <=>  D*(D + L) < L * SigN
    D * (D + L) < L * SigN ∧
    -- (2) lam/(1 + lam) < lam  <=>  L*D < L*(D + L)
    L * D < L * (D + L) ∧
    -- (3) Exact Cauchy-Schwarz bound for remainder sum: 1/(1-lam) > 1  <=>  D > D - L
    D - L < D := by
  have h1 : D * (D + L) = D ^ 2 + L * D := by grind
  have hcomm : L * SigN = SigN * L := by grind
  have hL2 : 0 < L * L := int_mul_pos hL0 hL0
  have h2 : L * (D + L) - L * D = L * L := by grind
  refine ⟨by omega, by omega, by omega⟩
