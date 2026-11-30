-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.fourth_power_standard_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:23.442484+00:00
-- url     : https://prove2.me/submissions/c92bf2eb-cf4c-4dbb-8bd0-9a573b3f583a

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution (L : PeriodPair) (n : Type) [Fintype n] : pow4 (stdLat L n) = stdLat L (Fin 4 × n) := by
  ext z
  rw [mem_stdLat]
  constructor
  · intro hz w
    exact (mem_stdLat L n _).1 (hz w.1) w.2
  · intro hz a
    exact (mem_stdLat L n _).2 fun i => hz (a, i)
end Formalism.L2.Th1.H.Inh
