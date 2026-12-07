-- Prove2me | solution 2 for GroundTheory.ProfCoh.unramifiedInv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:38.225999+00:00
-- url     : https://prove2.me/submissions/d50b774f-195a-47c3-87a9-6244007f6439

import Mathlib
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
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
open CategoryTheory Limits GroundTheory.LocalField ValuativeRel
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsUnramified K L]
theorem solution (x : groupCohomology (galUnitsZ K L) 2) :
    unramifiedInv K L x = QZ.toAddCircle.symm (GroundTheory.GroupCoh.h2IntAddEquiv Gal(L/K)
      ((h2Valuation K L).hom x)
      (Additive.ofMul (frob K L))) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
