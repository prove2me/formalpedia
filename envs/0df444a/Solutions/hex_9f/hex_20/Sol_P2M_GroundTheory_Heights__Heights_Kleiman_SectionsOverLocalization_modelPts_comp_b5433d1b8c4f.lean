-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_comp_b5433d1b8c4f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:22.48528+00:00
-- url     : https://prove2.me/submissions/f1924a35-0460-4687-8690-55be1cd6fb80

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
import Theorems.hex_70.hex_93.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_map_1543eff089a1
import Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartEquiv_coe_440f422d18c8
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
variable {S : Type*} [CommRing S] {L L' : Type*} [Field L] [Field L'] [Algebra S L] [Algebra S L']
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {K : Type} {ι : K → Type} (φ : L ≃ₐ[S] L') (v : (Σ k, ι k) → L) :
    modelPts S (fun q => φ (v q)) = Subring.map (φ : L →+* L') '' modelPts S v := by
  ext z
  constructor
  · rintro ⟨c, hc, P, hP, rfl⟩
    have hc' : ∀ k, v ⟨k, c k⟩ ≠ 0 := fun k h => hc k (by simp [h])
    refine ⟨_, ⟨c, hc', P.comap (chartEquiv φ v c : chartRingOver S v c →+* _), inferInstance, rfl⟩, ?_⟩
    exact locIn_map φ _ _ (chartEquiv φ v c) (chartEquiv_coe φ v c) _ P (fun a => Iff.rfl)
  · rintro ⟨_, ⟨c, hc, p, hp, rfl⟩, rfl⟩
    have hc' : ∀ k, φ (v ⟨k, c k⟩) ≠ 0 := fun k => by simpa using hc k
    refine ⟨c, hc', p.comap ((chartEquiv φ v c).symm : _ →+* chartRingOver S v c), inferInstance, ?_⟩
    exact locIn_map φ _ _ (chartEquiv φ v c) (chartEquiv_coe φ v c) p _
      (fun a => by rw [Ideal.mem_comap, RingHom.coe_coe, AlgEquiv.symm_apply_apply])
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
