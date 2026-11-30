-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avgN_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:48.332421+00:00
-- url     : https://prove2.me/submissions/65ea4104-c0f2-423e-87be-8609f7a64d0e

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_ea.hex_41.Thm_GlobalTheory_HeckeIso_avgN_apply
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_HeckeIso_avgN_fixed
import Theorems.hex_39.hex_35.Thm_GlobalTheory_HeckeIso_avgN_of_fixed
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_HeckeIso_avgN_translate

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
theorem _root_.solution (ρ : G →* Module.End ℂ V) (N N' : Subgroup G) [Fintype (G ⧸ N)] [Fintype (G ⧸ N')] [N'.Normal]
    {x : V} (hx : ∀ s ∈ N, ρ s x = x) (hx' : ∀ s ∈ N', ρ s x = x) : avgN ρ N x = avgN ρ N' x := by
  have hc : (Fintype.card (G ⧸ N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← avgN_of_fixed ρ N' (avgN_fixed ρ N hx), avgN_apply ρ N, map_smul, map_sum]
  simp only [avgN_translate ρ N' hx', Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GlobalTheory.HeckeIso
