-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.offExcMV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:58.52401+00:00
-- url     : https://prove2.me/submissions/9ce06c15-3131-445b-8754-0fce4d95aa96

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : OffExcMV := by
  intro a1 ex q X U V
  let U0 : (U ⊔ V).toScheme.Opens := (U ⊔ V).ι ⁻¹ᵁ U
  let C : TopologicalSpace.Closeds (U ⊔ V).toScheme := ⟨(U0 : Set _)ᶜ, U0.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let f := X.homOfLE (le_sup_right : V ≤ U ⊔ V)
  have hr : Set.range I.subschemeι = (U0 : Set _)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hsub : Set.range I.subschemeι ⊆ Set.range f := by
    rw [hr, ← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
    intro x hx
    have hw : ((U ⊔ V).ι x) ∈ U ⊔ V := x.2
    rcases (TopologicalSpace.Opens.mem_sup.mp hw) with h1 | h2
    · exact absurd h1 hx
    · exact h2
  have h : V.ι ⁻¹ᵁ U = f ⁻¹ᵁ U0 := by
    apply TopologicalSpace.Opens.ext
    ext x
    change V.ι x ∈ U ↔ (U ⊔ V).ι (f x) ∈ U
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  have hU : (U0 : Set _) = (Set.range I.subschemeι)ᶜ := by rw [hr, compl_compl]
  exact ex a1 q f (IsOpenImmersion.lift f I.subschemeι hsub) I.subschemeι
    (IsOpenImmersion.isPullback_lift_id I.subschemeι f hsub) (V.ι ⁻¹ᵁ U) U0 hU h
end LateralTheory.CohomologicalPurity
