-- Prove2me | solution 2 for GroundTheory.LocalField.integerToCompleted_comp_integerInclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:42:29.129342+00:00
-- url     : https://prove2.me/submissions/87dabdcc-3fa2-4563-80b2-577bc32dc6b5

import Mathlib
import Definitions.hex_b6.hex_a0.Def_GroundTheory_LocalFields_MaximalUnramifiedIntegers
import Definitions.hex_ba.hex_72.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_UnitMulPowAdic
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open IsLocalRing ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
local notation "𝔼" => maximalUnramifiedExtension K Ω
local notation "𝔹" => CompletedUnramifiedIntegers K Ω
variable {K Ω}
theorem solution {L L' : IntermediateField K Ω} (h : L ≤ L')
    (h' : L' ≤ 𝔼) :
    (integerToCompleted K Ω h').comp (integerInclusion h) = integerToCompleted K Ω (h.trans h') := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
