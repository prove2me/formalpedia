-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.PExt.span_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:14.498513+00:00
-- url     : https://prove2.me/submissions/6d22f2b4-7605-4776-9bc1-b1462919d8dc

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
namespace Formalism.WachCohomologyFacts.PExt
theorem _root_.solution {s : Set V} (hs : Submodule.span AA s = ⊤) (v : V) :
    ((v, (0 : AA)) : V × AA) ∈ Submodule.span AA ((fun w => ((w, (0 : AA)) : V × AA)) '' s) := by
  have e : (fun w => ((w, (0 : AA)) : V × AA)) '' s = (LinearMap.inl AA V AA) '' s := rfl
  rw [e, Submodule.span_image, hs]
  exact ⟨v, Submodule.mem_top, rfl⟩
end Formalism.WachCohomologyFacts.PExt
