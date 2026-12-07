-- Prove2me | solution 2 for GlobalTheory.AdeleZ.adeleAlgHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:04.524514+00:00
-- url     : https://prove2.me/submissions/030ade9a-e5b0-40a6-b050-66250a025486

import Mathlib
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleZ
open Rat.HeightOneSpectrum GlobalTheory.NormLevelCompare
attribute [local instance] GlobalTheory.AdeleZ._p2m_local_instance_6ac84f3d66_12
variable (e : ∀ w : HeightOneSpectrum ℤ, (primeCorr w).adicCompletion ℚ ≃A[ℚ] w.adicCompletion ℚ)
  (he : ∀ w x, e w x ∈ w.adicCompletionIntegers ℚ ↔ x ∈ (primeCorr w).adicCompletionIntegers ℚ)
theorem solution : ⇑(adeleAlgHom e he) = ⇑(adeleMap e he) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
