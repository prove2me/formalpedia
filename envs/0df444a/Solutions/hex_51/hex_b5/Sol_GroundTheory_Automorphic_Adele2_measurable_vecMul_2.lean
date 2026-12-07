-- Prove2me | solution 2 for GroundTheory.Automorphic.Adele2.measurable_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:07.055521+00:00
-- url     : https://prove2.me/submissions/99d451d6-8a62-4862-8f20-f0b46d68ffc1

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
theorem solution (g : GL (Fin 2) 𝔸[K]) :
    Measurable fun x : Fin 2 → 𝔸[K] => x ᵥ* (g : Matrix (Fin 2) (Fin 2) 𝔸[K]) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
