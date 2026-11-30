-- Prove2me | solution 1 for GlobalTheory.HeckeIso.IsAvg.avg_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:32.290496+00:00
-- url     : https://prove2.me/submissions/4d071519-687e-47f7-86b5-9db04743697f

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph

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
variable {ρ : G →* Module.End ℂ V} {K : Subgroup G} {P : Module.End ℂ V}
namespace GlobalTheory.HeckeIso
namespace IsAvg
theorem _root_.solution (h : IsAvg ρ K P) {K' : Subgroup G} {P' : Module.End ℂ V} (h' : IsAvg ρ K' P')
    (hle : K' ≤ K) (x : V) : P (P' x) = P x := by
  have h0 : P' (P x) = P x := h'.self _ fun k hk => h.fix x k (hle hk)
  obtain ⟨ι, _, k, c, hk, e1, e2⟩ := h'.pair x (P x)
  rw [e1, map_smul, map_sum]
  rw [h0] at e2
  simp only [h.tr _ _ (hle (hk _))]
  simp only [h.fix _ _ (hle (hk _))] at e2
  exact e2.symm
end IsAvg
end GlobalTheory.HeckeIso
