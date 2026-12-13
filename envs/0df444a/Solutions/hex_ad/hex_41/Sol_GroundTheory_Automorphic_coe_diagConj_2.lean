-- Prove2me | solution 2 for GroundTheory.Automorphic.coe_diagConj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:04:36.874501+00:00
-- url     : https://prove2.me/submissions/68174bef-cba8-4187-a024-0a2a12eb5aa4

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
theorem solution (a : diagPosSubgroup n 𝕜) (u : upperUnipotentSubgroup n 𝕜) :
    ((diagConj a u : upperUnipotentSubgroup n 𝕜) : GL n 𝕜) = (a : GL n 𝕜) * u * (a : GL n 𝕜)⁻¹ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
