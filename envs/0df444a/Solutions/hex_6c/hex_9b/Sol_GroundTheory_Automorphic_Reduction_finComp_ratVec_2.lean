-- Prove2me | solution 2 for GroundTheory.Automorphic.Reduction.finComp_ratVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:48.535278+00:00
-- url     : https://prove2.me/submissions/d46b25ae-be09-419c-aed0-0e0e89477e7b

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (v : HeightOneSpectrum (𝓞 K)) (x : Fin n → K) (i : Fin n) :
    finComp v (ratVec x) i = (x i : v.adicCompletion K) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
