-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.ee_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:24:10.517817+00:00
-- url     : https://prove2.me/submissions/af8560c5-48ab-411a-9f28-8d0c7fe012da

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
theorem _root_.solution (h : D.H) (u : Gf) : D.ee (h * u) = D.χ h * D.ee u := by
  unfold Dat.ee
  by_cases hu : u ∈ D.H
  · have hhu : (h : Gf) * u ∈ D.H := D.H.mul_mem h.2 hu
    rw [dif_pos hhu, dif_pos hu]
    have e : (⟨(h : Gf) * u, hhu⟩ : D.H) = h * ⟨u, hu⟩ := rfl
    rw [e, map_mul, Units.val_mul]
  · have hhu : (h : Gf) * u ∉ D.H := fun hm => hu (by simpa using D.H.mul_mem (D.H.inv_mem h.2) hm)
    rw [dif_neg hhu, dif_neg hu, mul_zero]
end UpperTheory.Esk.KernelTermsInvariantLemmas
