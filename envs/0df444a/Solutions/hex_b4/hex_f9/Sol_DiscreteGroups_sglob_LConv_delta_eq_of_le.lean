-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.delta_eq_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:45:03.35901+00:00
-- url     : https://prove2.me/submissions/cbc3a970-a639-49d1-a60a-e94b32630ae9

import Mathlib
import Definitions.hex_37.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepI
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Definitions.hex_0d.hex_28.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepF
import Theorems.hex_56.hex_fe.Thm_DiscreteGroups_sglob_LConv_delta_eq_zero
import Theorems.hex_8e.hex_ec.Thm_DiscreteGroups_sglob_LConv_delta_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution {K K' : Subgroup (GL (Fin m) k)} (hK : Good ψ K) (hK' : Good ψ K') (hle : K' ≤ K)
    (g : GL (Fin m) k) (hg : (delta ψ K' : GL (Fin m) k → ℂ) g ≠ 0) :
    (delta ψ K : GL (Fin m) k → ℂ) g = (delta ψ K' : GL (Fin m) k → ℂ) g := by
  obtain ⟨u, hu, κ, hκ, rfl⟩ : ∃ u ∈ unipB k (Fin m), ∃ κ ∈ K', g = u * κ := by
    by_contra h
    exact hg (delta_eq_zero h)
  rw [delta_mul hK hu (hle hκ), delta_mul hK' hu hκ]
end DiscreteGroups.sglob.LConv
