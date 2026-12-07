-- Prove2me | solution 2 for GlobalTheory.LogDR.mem_locRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:32.35313+00:00
-- url     : https://prove2.me/submissions/cb3ccf52-6b20-4164-b162-d51e94b2cb90

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.LogDR
variable {X : Scheme.{0}} [IsIntegral X]
theorem solution {y : X} {f : X.functionField} : f ∈ locRing y ↔ RegAt y f := by 
  exact Iff.rfl
