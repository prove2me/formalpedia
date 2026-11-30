-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreFlat_ef4a10e06c5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:07.194415+00:00
-- url     : https://prove2.me/submissions/33c1aeed-8fcc-4ed0-a6f8-c8ab26e56789

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_be.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_aeval_of_hom_e21b3a360e5c
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {f : MRing (segreIdx ι) R} {M : Unit ⊕ K → ℕ}
    (hf : IsWeightedHomogeneous (blockWeight (segreIdx ι)) f M) :
    IsWeightedHomogeneous (blockWeight ι) (segreFlat ι R f) (segreDegMap M) := by
  refine isWeightedHomogeneous_aeval_of_hom segreDegMap _ (fun v => ?_) hf
  rcases v with ⟨_ | k, c⟩
  · have : segreDegMap (blockWeight (segreIdx ι) ⟨Sum.inl (), c⟩) = ∑ k, blockWeight ι ⟨k, c k⟩ := by
      funext k'
      simp [segreDegMap, blockWeight, Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact IsWeightedHomogeneous.prod _ _ _ fun k _ => isWeightedHomogeneous_X _ _ _
  · have : segreDegMap (blockWeight (segreIdx ι) ⟨Sum.inr k, c⟩) = blockWeight ι ⟨k, c⟩ := by
      funext k'
      simp [segreDegMap, blockWeight, Pi.single_apply]
    rw [this]
    exact isWeightedHomogeneous_X _ _ _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
