-- Prove2me | solution 2 for GroundTheory.Global.HeckeCharacter.infiniteComponent_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:31.783086+00:00
-- url     : https://prove2.me/submissions/41431c56-f171-4aea-9d3f-9dcd0e7d375a

import Mathlib
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
open GroundTheory.Global.HeckeCharacter
open IdeleGroup
variable (χ : HeckeCharacter K)
theorem solution (w : InfinitePlace K) (a : (w.Completion)ˣ) :
    χ.infiniteComponent w a = χ.toIdele (infiniteEmbedding w a) := by 
  rfl
