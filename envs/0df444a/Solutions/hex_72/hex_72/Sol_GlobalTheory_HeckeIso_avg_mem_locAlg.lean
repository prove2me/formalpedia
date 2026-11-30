-- Prove2me | solution 1 for GlobalTheory.HeckeIso.avg_mem_locAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:07:48.307806+00:00
-- url     : https://prove2.me/submissions/35f42b79-40ad-4a9b-adaf-188f89dfd371

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_ca.hex_7e.Thm_GlobalTheory_HeckeIso_IsAvg_pair_mem
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul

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
variable {ρ : G →* Module.End ℂ V}
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B K : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) (hK : K ≤ A)
    {P : Module.End ℂ V} (hP : IsAvg ρ K P) : P ∈ locAlg ρ A B :=
  ⟨fun y hy s => hP.comm (ρ y) (fun k hk x => by rw [← rho_mul, ← hc k (hK hk) y hy, rho_mul]) s,
    fun X hX z hz => hP.pair_mem X (fun k hk => hX k (hK hk)) hz⟩
end GlobalTheory.HeckeIso
