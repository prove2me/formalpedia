-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.seven_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:36.956485+00:00
-- url     : https://prove2.me/submissions/13f52c4a-9010-47b1-9c67-47218a7b7a7d

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_b6.hex_b0.Thm_Formalism_L2_Th1_H_Inh_fourth_power_standard_lattice
import Theorems.hex_18.hex_37.Thm_Formalism_L2_Th1_H_Inh_smulU_ne
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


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
variable (n : Type) [Fintype n] [DecidableEq n]
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution [Nonempty n] :
    imgLat (gU n : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 (stdLat L7 n)) ≠ stdLat L7 (Fin 4 × n) := by
  rw [fourth_power_standard_lattice]
  exact smulU_ne (Fin 4 × n)
end Formalism.L2.Th1.H.Inh
