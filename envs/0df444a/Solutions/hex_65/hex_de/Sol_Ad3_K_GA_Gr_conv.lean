-- Prove2me | solution 1 for Ad3.K.GA.Gr.conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:26.411491+00:00
-- url     : https://prove2.me/submissions/af6513ec-36c8-41f2-8aff-e237314527f2

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_39.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthLoc
import Mathlib
import Definitions.hex_ac.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_growthAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.Gr
open Ad3.GA.Gr
variable {K : Type} [Field K] [NumberField K]
set_option linter.unusedSectionVars false
namespace Ad3.K.GA.Gr
theorem _root_.solution {X d β0 β1 β2 na nb nab H c : ℝ} (hβ1 : 0 < β1) (hβ2 : 0 < β2)
    (ha : na * β1 = β0) (hb : nb * β2 = β1) (hab : nab * β2 = β0)
    (h1 : X * β2 ≤ c ^ 5 * H ^ 6 * β1) (h2 : d * β1 ≤ c ^ 7 * H ^ 6 * X ^ 2 * β0)
    (h3 : d * β2 ≤ c ^ 3 * H ^ 2 * X * β0) :
    X ≤ c ^ 5 * H ^ 6 * nb ∧ d ≤ c ^ 7 * H ^ 6 * X ^ 2 * na ∧ d ≤ c ^ 3 * H ^ 2 * X * nab := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hβ2
    rw [mul_assoc, hb]; exact h1
  · refine le_of_mul_le_mul_right ?_ hβ1
    rw [mul_assoc, ha]; exact h2
  · refine le_of_mul_le_mul_right ?_ hβ2
    rw [mul_assoc, hab]; exact h3
end Ad3.K.GA.Gr
