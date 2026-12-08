-- Prove2me | solution 2 for GlobalTheory.JetTest.jetMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:50:20.057266+00:00
-- url     : https://prove2.me/submissions/45e4c18c-366d-4e0f-9764-676fd4a6cc12

import Mathlib
import Definitions.hex_eb.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_SubConstMemOrig
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JetTest
open MvPolynomial Formalism.L2.Pj
variable {R : Type} [CommRing R] {ι : Type} {m : ℕ}
theorem solution {κ : Type} (φ : ι → MvPolynomial κ R) (hφ : ∀ i, φ i ∈ orig R κ) (p : MvPolynomial ι R) :
    (jetMap (m := m) φ hφ) (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (aeval φ p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
