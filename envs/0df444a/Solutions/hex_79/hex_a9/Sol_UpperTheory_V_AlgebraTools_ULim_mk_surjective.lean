-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.ULim.mk_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:09.487181+00:00
-- url     : https://prove2.me/submissions/a1c9e54f-22d4-4b8f-b2fb-921e1adf0b9f

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {ι R : Type} [CommRing R] (F : Filter ι) (I : ℕ → Ideal R)
  (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
namespace UpperTheory.V.AlgebraTools
namespace ULim
theorem _root_.solution : Function.Surjective (ULim.mk F I M) := Submodule.mkQ_surjective _
end ULim
end UpperTheory.V.AlgebraTools
