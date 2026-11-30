-- Prove2me | solution 2 for HodgeComputer.PolarizedK3Remainder.normalChart_degree_ten_e2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T08:53:11.848557+00:00
-- url     : https://prove2.me/submissions/bc38e022-016b-4b91-b6ba-1725121775ea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Theorems.hex_26.hex_84.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0X3_pow_five_legal
import Theorems.hex_e4.hex_7d.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0X3_pow_five_e2

set_option autoImplicit false
noncomputable section

open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

/-- Alternate specialization of degree-ten E2: even denominator (X0 X3)^5. -/
theorem solution :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous 10 ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous 11) ∧
      NormalChart.residue F A S W = F * Q := by
  let S : AmbientPoly n :=
    ((X (R := ℂ) (0 : Fin 6)) * (X (R := ℂ) (3 : Fin 6))) ^ (5 : ℕ)
  have hlegal := HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_legal
  obtain ⟨W, Q, hWhom, hres⟩ :=
    HodgeComputer.PolarizedK3Remainder.normalChart_X0X3_pow_five_e2
  exact ⟨S, W, Q, hlegal.1, hlegal.2.1, hlegal.2.2, hWhom, hres⟩
