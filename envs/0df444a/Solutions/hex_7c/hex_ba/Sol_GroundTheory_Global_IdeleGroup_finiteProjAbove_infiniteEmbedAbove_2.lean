-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.finiteProjAbove_infiniteEmbedAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:34:38.742712+00:00
-- url     : https://prove2.me/submissions/f8be047b-742b-41ce-a41d-69909556f77b

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
omit [NumberField K]
theorem solution (v' : HeightOneSpectrum (𝓞 K))
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    finiteProjAbove v' (infiniteEmbedAbove v y) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
