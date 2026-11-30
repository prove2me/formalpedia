-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.FibreOfEtale_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:55.348125+00:00
-- url     : https://prove2.me/submissions/f7311656-230f-4b9f-8a07-f92d38d6d588

import Definitions.hex_4e.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_FibrePf
import Definitions.hex_63.hex_40.Def_Development_EtaleCohomology_EtaleTrace_FibreOfEtalePf
import Theorems.hex_23.hex_58.Thm_LateralTheory_EtaleTrace_Cov_isPullback_equalizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution : FibreOfEtale := by
  intro k _ X P p r π hπ V hE t ht
  have hr : Set.range t.1.base ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact ht x
  set t' := IsOpenImmersion.lift V.ι t.1 hr
  have ht' : t' ≫ V.ι = t.1 := IsOpenImmersion.lift_fac _ _ _
  have s := (congrArg (IsPullback (equalizer.ι π (p ≫ t.1)) (equalizer.ι π (p ≫ t.1) ≫ p) π) ht').mpr
    (isPullback_equalizer p r π hπ t)
  have h := IsPullback.of_right' s (isPullback_morphismRestrict π V).flip
  exact MorphismProperty.of_isPullback h hE
end LateralTheory.EtaleTrace.Cov
