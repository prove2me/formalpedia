-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_system
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-24T22:52:07.857306+00:00
-- url     : https://prove2.me/submissions/88b2bf36-68e2-400c-92d7-a4b7877114fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter
import Definitions.hex_53.hex_b8.Def_HodgeComputerCycleQ2DenomX2Cubed
import Theorems.hex_9d.hex_19.Thm_HodgeComputer_CycleQ2_normalChart_denomX2Cubed_carrier_homogeneous
import Theorems.hex_f1.hex_47.Thm_HodgeComputer_CycleQ2_normalChart_denomX2Cubed_carrier_character_lift

set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem solution :
    ∃ (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (∀ j, (W j).IsHomogeneous (3 + 7)) ∧
      Q.IsHomogeneous (2 * 3 + 4) ∧
      IsCharacter 1 (Q : AmbientPoly 5) ∧
      (∀ j, IsCharacter (numeratorCharacter j) (W j : AmbientPoly 5)) ∧
      divergenceCarrier denomX2Cubed W = (F : AmbientPoly n) ^ 2 * Q := by
  obtain ⟨W, Q, hW, hQ, heq⟩ :=
    HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_homogeneous
  exact HodgeComputer.CycleQ2.normalChart_denomX2Cubed_carrier_character_lift W Q hW hQ heq
