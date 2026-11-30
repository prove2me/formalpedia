-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_PExt_ext__span_8c120837b14c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:27.504086+00:00
-- url     : https://prove2.me/submissions/5e8b64ce-6295-4642-9d5b-ba602e50ae2b

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_aa.hex_0f.Thm_Formalism_WachCohomologyFacts_PExt_span_inl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply

set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)
variable {W}
namespace Formalism.WachCohomologyFacts.PExt
theorem _root_.solution (y : ZMod n → V) (i : ZMod n) :
    Submodule.span AA (Set.range (extMap (W.φ i) E.φ (y (i + 1)))) = ⊤ := by
  set S := Submodule.span AA (Set.range (extMap (W.φ i) E.φ (y (i + 1))))
  have hsub : (fun w => ((w, (0 : AA)) : V × AA)) '' Set.range (W.φ i) ⊆
      Set.range (extMap (W.φ i) E.φ (y (i + 1))) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨(w, 0), by simp⟩
  have h1 : ∀ v : V, ((v, 0) : V × AA) ∈ S := fun v =>
    Submodule.span_mono hsub (span_inl (W.φ_span i) v)
  have h2 : ((y (i + 1), 1) : V × AA) ∈ S := Submodule.subset_span ⟨(0, 1), by simp⟩
  rw [eq_top_iff]
  rintro ⟨v, a⟩ -
  have := add_mem (h1 (v - a • y (i + 1))) (S.smul_mem a h2)
  simpa using this
end Formalism.WachCohomologyFacts.PExt
