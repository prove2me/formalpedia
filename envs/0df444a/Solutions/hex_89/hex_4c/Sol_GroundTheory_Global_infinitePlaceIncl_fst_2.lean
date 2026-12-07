-- Prove2me | solution 2 for GroundTheory.Global.infinitePlaceIncl_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:58.019596+00:00
-- url     : https://prove2.me/submissions/69c32032-e29e-4f0b-81a5-635778cbc890

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open Classical
theorem solution (w : InfinitePlace K) (z : w.Completion) (u : InfinitePlace K) :
    (infinitePlaceIncl w z).1 u = Pi.single (M := fun u : InfinitePlace K => u.Completion) w z u := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
