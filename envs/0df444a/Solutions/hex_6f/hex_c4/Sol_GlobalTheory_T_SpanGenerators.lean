-- Prove2me | solution 1 for GlobalTheory.T.SpanGenerators
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:36:54.923255+00:00
-- url     : https://prove2.me/submissions/9d74e82d-acca-44f5-ad63-b54c1649aed1

import Mathlib
import Definitions.hex_ab.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SpanGenerators
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_12.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SpanGeneratorsStatement
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_CompanionTheory_BmuSpan_spanG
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
theorem solution : SpanG := by
  first
  | exact GlobalTheory.CompanionTheory.BmuSpan.spanG
  | (intros; exact GlobalTheory.CompanionTheory.BmuSpan.spanG)
  | (apply GlobalTheory.CompanionTheory.BmuSpan.spanG <;> first | assumption | infer_instance)
