-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.ee_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:17:41.655449+00:00
-- url     : https://prove2.me/submissions/56e06820-5ba2-4c8b-a044-bf7386815458

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof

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
theorem _root_.solution (u : Gf) (h : D.H) : D.ee (u * h) = D.ee u * D.χ h := by
  unfold Dat.ee
  by_cases hu : u ∈ D.H
  · have hhu : u * (h : Gf) ∈ D.H := D.H.mul_mem hu h.2
    rw [dif_pos hhu, dif_pos hu]
    have e : (⟨u * (h : Gf), hhu⟩ : D.H) = ⟨u, hu⟩ * h := rfl
    rw [e, map_mul, Units.val_mul]
  · have hhu : u * (h : Gf) ∉ D.H := fun hm => hu (by simpa using D.H.mul_mem hm (D.H.inv_mem h.2))
    rw [dif_neg hhu, dif_neg hu, zero_mul]
end UpperTheory.Esk.KernelTermsInvariantLemmas
