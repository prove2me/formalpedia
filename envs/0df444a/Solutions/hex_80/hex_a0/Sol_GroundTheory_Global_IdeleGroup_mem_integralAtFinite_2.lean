-- Prove2me | solution 2 for GroundTheory.Global.IdeleGroup.mem_integralAtFinite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:01.616459+00:00
-- url     : https://prove2.me/submissions/b4ae1555-c927-420e-b43f-2dc0cd14bed1

import Mathlib
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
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
open NumberField IsDedekindDomain Topology
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.IdeleGroup
theorem solution {a : 𝔸[K]} :
    a ∈ integralAtFinite K ↔ ∀ v : HeightOneSpectrum (𝓞 K), a.2 v ∈ v.adicCompletionIntegers K := by 
  exact Iff.rfl
