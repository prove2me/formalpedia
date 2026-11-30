-- Prove2me | solution 1 for Formalism.L2.Pj.spanIn_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:38:11.119139+00:00
-- url     : https://prove2.me/submissions/768dd326-73e0-428a-b141-eb7d6bc10d04

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {K : Type} [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    [∀ j, Algebra (𝓞 K) (R j)] [∀ j, IsScalarTower (𝓞 K) K (R j)] (C : ∀ j, WeightFamilies.Wt D j → Submodule K (R j))
    (j : ℕ) (w : WeightFamilies.Wt D j) {s : Set (R j)} {f : R j} (hf : f ∈ s) (hc : f ∈ cutR C j w) (h0 : f ≠ 0) :
    spanIn C j w s ≠ ⊥ := by
  intro hb
  apply h0
  have hmem : (⟨f, hc⟩ : cutR C j w) ∈ spanIn C j w s := by
    unfold spanIn
    exact Submodule.subset_span hf
  rw [hb] at hmem
  exact congrArg Subtype.val ((Submodule.mem_bot _).1 hmem)
end Formalism.L2.Pj
