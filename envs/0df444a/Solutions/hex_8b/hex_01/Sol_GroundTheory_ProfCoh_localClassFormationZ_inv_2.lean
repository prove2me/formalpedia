-- Prove2me | solution 2 for GroundTheory.ProfCoh.localClassFormationZ_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:15:07.208481+00:00
-- url     : https://prove2.me/submissions/e97aef3b-a429-4f7d-8a04-f779d715d7f8

import Mathlib
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
theorem solution (U : OpenSubgroup Gal(Ω/K)) (x : H2Open (galUnitsZ K Ω) U) :
    (localClassFormationZ K Ω).inv U x = localInv K Ω U
      ((cohomologyULiftIntAddEquiv (Rep.res (U : Subgroup Gal(Ω/K)).subtype (galUnits.{0} K Ω)) 2).symm x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
