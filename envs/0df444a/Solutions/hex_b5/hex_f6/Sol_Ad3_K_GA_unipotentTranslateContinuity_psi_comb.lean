-- Prove2me | solution 1 for Ad3.K.GA.unipotentTranslateContinuity.psi_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:45.627594+00:00
-- url     : https://prove2.me/submissions/31316553-ea2d-410f-846a-cd750aa2b944

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Theorems.hex_a7.hex_48.Thm_Ad3_K_GA_unipotentTranslateContinuity_psi_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.unipotentTranslateContinuity
variable {K : Type} [Field K] [NumberField K]
local notation "𝔞" => algebraMap K 𝔸[K]
namespace Ad3.K.GA.unipotentTranslateContinuity
theorem _root_.solution {A B C D : 𝔸[K]} (e : A + B = C + D) (w : ℂ) :
    (adelicChar K A : ℂ) * w * (adelicChar K B : ℂ) =
      (adelicChar K C : ℂ) * (w * (adelicChar K D : ℂ)) := by
  calc (adelicChar K A : ℂ) * w * (adelicChar K B : ℂ) = w * (adelicChar K (A + B) : ℂ) := by
        rw [psi_add]; ring
    _ = w * (adelicChar K (C + D) : ℂ) := by rw [e]
    _ = _ := by rw [psi_add]; ring
end Ad3.K.GA.unipotentTranslateContinuity
