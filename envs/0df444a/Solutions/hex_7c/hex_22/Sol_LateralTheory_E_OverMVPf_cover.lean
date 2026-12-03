-- Prove2me | solution 1 for LateralTheory.E.OverMVPf.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:01.695951+00:00
-- url     : https://prove2.me/submissions/b745be11-a7f9-4c63-9362-d6f8b7efd2f7

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.OverMVPf
theorem _root_.solution (p : X ⟶ S) (V W : S.Opens) :
    Set.range (resO p (le_sup_left : V ≤ V ⊔ W)) ∪ Set.range (resO p (le_sup_right : W ≤ V ⊔ W)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  have hy : p (pullback.fst p (V ⊔ W).ι y) ∈ ((V ⊔ W : S.Opens) : Set S) := by
    have := range_sub (V ⊔ W) (pullback.snd p (V ⊔ W).ι) ⟨y, rfl⟩
    rwa [← pullback.condition, Scheme.Hom.comp_apply] at this
  have inj := (pullback.fst p (V ⊔ W).ι).isOpenEmbedding.injective
  rcases hy with hV | hW
  · obtain ⟨s, hs⟩ : p (pullback.fst p (V ⊔ W).ι y) ∈ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := V.ι) _ s hs.symm
    left; refine ⟨z, inj ?_⟩
    rw [← Scheme.Hom.comp_apply, resO_fst, hz]
  · obtain ⟨s, hs⟩ : p (pullback.fst p (V ⊔ W).ι y) ∈ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := W.ι) _ s hs.symm
    right; refine ⟨z, inj ?_⟩
    rw [← Scheme.Hom.comp_apply, resO_fst, hz]
end LateralTheory.E.OverMVPf
