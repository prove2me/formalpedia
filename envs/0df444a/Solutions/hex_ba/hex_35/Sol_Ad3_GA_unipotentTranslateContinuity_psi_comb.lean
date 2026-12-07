-- Prove2me | solution 1 for Ad3.GA.unipotentTranslateContinuity.psi_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:33.485794+00:00
-- url     : https://prove2.me/submissions/088fdb4f-f156-4421-ae94-66a40822effe

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Theorems.hex_04.hex_0c.Thm_Ad3_GA_unipotentTranslateContinuity_psi_add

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
open Ad3 Ad3.GA Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]
namespace Ad3.GA.unipotentTranslateContinuity
theorem _root_.solution {A B C D : 𝔸[ℚ]} (e : A + B = C + D) (w : ℂ) :
    (adelicChar ℚ A : ℂ) * w * (adelicChar ℚ B : ℂ) =
      (adelicChar ℚ C : ℂ) * (w * (adelicChar ℚ D : ℂ)) := by
  calc (adelicChar ℚ A : ℂ) * w * (adelicChar ℚ B : ℂ) = w * (adelicChar ℚ (A + B) : ℂ) := by
        rw [psi_add]; ring
    _ = w * (adelicChar ℚ (C + D) : ℂ) := by rw [e]
    _ = _ := by rw [psi_add]; ring
end Ad3.GA.unipotentTranslateContinuity
