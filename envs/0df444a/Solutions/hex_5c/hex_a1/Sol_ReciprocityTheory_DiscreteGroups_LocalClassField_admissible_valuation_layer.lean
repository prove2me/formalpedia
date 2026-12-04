-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.admissible_valuation_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:38:16.148918+00:00
-- url     : https://prove2.me/submissions/c1c1a0d7-6bff-427c-8929-8c809f1bca84

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_dd.hex_26.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_ker_vLayer
import Theorems.hex_6e.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_layerUIncl_injective
import Theorems.hex_48.hex_6f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayer_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (he : 0 < eK p L) (h : K ≤ L)
    [(subG p K L).Normal] : admitted (layerUIncl p K L) (vLayer p K L) where
  i_id := rfl
  p_id := rfl
  emb := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    (layerUIncl_injective p) fun _ _ => isOpen_discrete _).isEmbedding
  exact := fun y => by
    have h0 := ker_vLayer p he h
    rw [← LinearMap.mem_ker, h0]
    rfl
  sec := ⟨Function.surjInv (vLayer_surjective p he h), continuous_of_discreteTopology, Function.surjInv_eq _⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
