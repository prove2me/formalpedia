-- Prove2me | solution 2 for Formalism.EigenvalueLevelCeiling.map_id_restrict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:48:21.142841+00:00
-- url     : https://prove2.me/submissions/e4dfbc75-da07-46b9-a556-6e9ca9497359

import Definitions.hex_37.hex_c1.Def_Formalism_MirabolicMackeyTheory_LocalConditionsWeighted
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_45.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_GlobalBoundRefinements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues
variable (K : Type) [Field K] [NumberField K] [StarRing K]
theorem solution (A : Submodule (𝓞 K) K) :
    A.map ((LinearMap.id : K →ₗ[K] K).restrictScalars (𝓞 K)) = A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
