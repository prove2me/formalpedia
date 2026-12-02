-- Prove2me | solution 1 for GlobalTheory.T.AdaptedBasisExistsAlt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:37:58.361729+00:00
-- url     : https://prove2.me/submissions/e5cb7e84-7e24-4935-a9bb-04c341e8099f

import Mathlib
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_1b.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExistsStatement
import Theorems.hex_97.hex_5f.Thm_GlobalTheory_CompanionTheory_BmuAdapt_adaptExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Bmu
set_option maxHeartbeats 1000000
theorem solution : AdaptExists := by
  first
  | exact GlobalTheory.CompanionTheory.BmuAdapt.adaptExists
  | (intros; exact GlobalTheory.CompanionTheory.BmuAdapt.adaptExists)
  | (apply GlobalTheory.CompanionTheory.BmuAdapt.adaptExists <;> first | assumption | infer_instance)
