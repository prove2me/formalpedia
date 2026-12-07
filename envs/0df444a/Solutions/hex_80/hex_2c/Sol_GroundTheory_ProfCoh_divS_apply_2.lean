-- Prove2me | solution 2 for GroundTheory.ProfCoh.divS_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:24:31.632506+00:00
-- url     : https://prove2.me/submissions/3cf3747d-4a9e-460d-9ef0-bd07dc4461ad

import Mathlib
import Definitions.hex_de.hex_c5.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SPicDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {F : Type*} [Field F] [NumberField F]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
theorem solution (x : Additive Fˣ) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    divS S x v = ordAt v.1 (Additive.toMul x) := by 
  rfl
