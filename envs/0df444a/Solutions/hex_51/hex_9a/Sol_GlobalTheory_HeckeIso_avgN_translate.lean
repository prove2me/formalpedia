-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avgN_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:31.078196+00:00
-- url     : https://prove2.me/submissions/2d0431fd-8701-41a9-a4eb-6f98e1115e8c

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_ea.hex_41.Thm_GlobalTheory_HeckeIso_avgN_apply
import Theorems.hex_71.hex_fb.Thm_GlobalTheory_HeckeIso_out_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.HeckeIso
theorem _root_.solution (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] [N.Normal] {x : V}
    (hx : ∀ s ∈ N, ρ s x = x) (k : G) : avgN ρ N (ρ k x) = avgN ρ N x := by
  have key : ∀ q : G ⧸ N, ρ q.out (ρ k x) = ρ ((q * (k : G ⧸ N)).out) x := by
    intro q
    have e0 : q * (k : G ⧸ N) = ((q.out * k : G) : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [e0, out_apply ρ N hx, map_mul, Module.End.mul_apply]
  simp only [avgN_apply, key]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight (k : G ⧸ N)) (fun q : G ⧸ N => ρ q.out x)
end GlobalTheory.HeckeIso
