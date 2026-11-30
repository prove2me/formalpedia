-- Prove2me | solution 1 for PI.LocHerm.Glue.locGlue_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:02:00.540997+00:00
-- url     : https://prove2.me/submissions/0f73bb7c-8038-4ca8-8684-cca4c7b80ed4

import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
set_option linter.deprecated false
namespace PI.LocHerm.Glue
theorem _root_.solution (hP : Pair) : PI.LocHerm.LocGlue := by
  unfold PI.LocHerm.LocGlue PI.LocHerm.AllLoc
  intro F _ _ _ E _ _ _ _ M hM V _ _ H abelian₂ hLam U hU
  refine ⟨fun u hu => hP M hM V H abelian₂ hLam U (H.perp U) hU ?_ u hu,
    fun u hu => hP M hM V H abelian₂ hLam (H.perp U) U hU.symm ?_ u hu⟩
  · intro a ha b hb
    have hb' : ∀ x ∈ U, H.h b x = 0 := hb
    have h1 : H.h b a = 0 := hb' a ha
    exact ⟨by rw [H.h_herm b a, h1, map_zero], h1⟩
  · intro a ha b hb
    have ha' : ∀ x ∈ U, H.h a x = 0 := ha
    have h1 : H.h a b = 0 := ha' b hb
    exact ⟨h1, by rw [H.h_herm a b, h1, map_zero]⟩
end PI.LocHerm.Glue
