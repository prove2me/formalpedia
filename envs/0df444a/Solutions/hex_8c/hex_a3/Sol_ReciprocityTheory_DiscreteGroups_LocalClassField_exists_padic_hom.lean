-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_padic_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:28:37.216324+00:00
-- url     : https://prove2.me/submissions/a7844d93-a5e9-491f-bc35-16d26666823d

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_05.hex_41.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportA
import Theorems.hex_f8.hex_88.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_continuous_padic_hom
import Theorems.hex_2c.hex_62.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_padic_hom_mem_integers_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function Filter Topology
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp : valuation K (p : K) < 1) :
    ∃ f : ℚ_[p] →+* K, Continuous f ∧ ∀ x, f x ∈ 𝒪[K] ↔ ‖x‖ ≤ 1 := by
  obtain ⟨f, hf⟩ := exists_continuous_padic_hom (K := K) p hp
  exact ⟨f, hf, padic_hom_mem_integers_iff f hf⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
