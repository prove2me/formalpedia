-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:33.338956+00:00
-- url     : https://prove2.me/submissions/a8da20b2-6a30-4e00-8c9b-ede0fc1fc155

import Mathlib
import Definitions.hex_d1.hex_29.Def_GroundTheory_GlobalFields_TateThesis_Conductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain Function
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {H : Type*} [Group H] [TopologicalSpace H]
theorem solution (x : (FiniteAdeleRing (𝓞 K) K)ˣ) : toInfinite K (ofFinite x) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
