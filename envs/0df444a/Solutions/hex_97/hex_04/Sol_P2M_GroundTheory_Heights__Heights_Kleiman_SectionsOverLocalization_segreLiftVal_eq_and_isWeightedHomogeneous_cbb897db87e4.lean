-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_and_isWeightedHomogeneous_cbb897db87e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:46:31.494002+00:00
-- url     : https://prove2.me/submissions/fab03265-69e4-4a90-8672-ad219605bafc

import Mathlib
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_ca.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime blockWeight)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) (v : Σ d, segreIdx ι d) :
    segreLiftVal ι F W v = Polynomial.C (Ideal.Quotient.mk W (segreSubstVal v)) *
        Polynomial.X ^ (blockWeight (segreIdx ι) v (Sum.inl ())) ∧
      IsWeightedHomogeneous (blockWeight ι) (segreSubstVal (F := F) v)
        (segreDeg (blockWeight (segreIdx ι) v)) := by
  obtain ⟨d, i⟩ := v
  rcases d with u | k
  · cases u
    refine ⟨by simp [segreLiftVal, segreSubstVal, blockWeight]; ring, ?_⟩
    have hp := IsWeightedHomogeneous.prod (w := blockWeight ι) Finset.univ
      (fun k => (X ⟨k, i k⟩ : MRing ι F)) (fun k => blockWeight ι ⟨k, i k⟩)
      (fun k _ => isWeightedHomogeneous_X _ _ _)
    have hd : segreDeg (blockWeight (segreIdx ι) ⟨Sum.inl (), i⟩) =
        ∑ k, blockWeight ι ⟨k, i k⟩ := by
      funext k
      simp [segreDeg, blockWeight, Finset.sum_apply, Pi.single_apply]
    rw [hd]
    exact hp
  · refine ⟨by simp [segreLiftVal, segreSubstVal, blockWeight], ?_⟩
    have hd : segreDeg (blockWeight (segreIdx ι) ⟨Sum.inr k, i⟩) = blockWeight ι ⟨k, i⟩ := by
      funext k'
      by_cases h : k' = k
      · subst h; simp [segreDeg, blockWeight]
      · simp [segreDeg, blockWeight, h]
    rw [hd]
    exact isWeightedHomogeneous_X _ _ _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
