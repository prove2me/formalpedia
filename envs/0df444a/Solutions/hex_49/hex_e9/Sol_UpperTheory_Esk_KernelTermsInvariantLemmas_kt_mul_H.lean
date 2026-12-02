-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.kt_mul_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:07.697979+00:00
-- url     : https://prove2.me/submissions/6b9dbdd6-ba72-4e0f-acb6-291ca44289e0

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_8b.hex_8d.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_Te_mul_H

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (k : I → ℕ) (a : ι → Gf) (hG : D.Good a) (γ : GL (Fin 2) F) (z : X I) (x : Gf) (h : D.H) :
    D.kt k a γ z (x * h) = D.kt k a γ z x := by
  unfold Dat.kt
  rw [Te_mul_H D a hG γ x h]
end UpperTheory.Esk.KernelTermsInvariantLemmas
