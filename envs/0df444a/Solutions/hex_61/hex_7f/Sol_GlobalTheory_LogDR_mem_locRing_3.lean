-- Prove2me | solution 3 for GlobalTheory.LogDR.mem_locRing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:52:40.614476+00:00
-- url     : https://prove2.me/submissions/09b4b5f6-4501-4d84-86d3-71868710fa15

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold locRing; try unfold RegAt; first | tauto | simp_all | grind | aesop)
