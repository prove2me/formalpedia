-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ch_funMod_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:12.021212+00:00
-- url     : https://prove2.me/submissions/f7d28141-252d-4f82-8303-1274e45b8838

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (Hv Hv' : G.P.Tup → Submodule G.O G.P.Xsp) (c : G.O)
    (h : ∀ L, G.P.IsLatTup L → ∀ x ∈ Hv L, c • x ∈ Hv' L) (F : G.Fn) (hF : F ∈ G.funMod Hv) :
    c • F ∈ G.funMod Hv' := by
  unfold GAtP.funMod at hF ⊢
  rw [Submodule.mem_pi] at hF ⊢
  intro i hi
  have h0 := hF i hi
  unfold Level.funMod at h0 ⊢
  rw [Submodule.mem_inf, Submodule.mem_inf] at h0 ⊢
  obtain ⟨⟨hA, hB⟩, hC⟩ := h0
  refine ⟨⟨?_, Submodule.smul_mem _ c hB⟩, Submodule.smul_mem _ c hC⟩
  have hA' := fun L hL => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hA L) hL
  refine (Submodule.mem_iInf _).2 fun L => (Submodule.mem_iInf _).2 fun hL => ?_
  exact h L hL _ (hA' L hL)
end Formalism.MainNotions.G.LatticeSystems
