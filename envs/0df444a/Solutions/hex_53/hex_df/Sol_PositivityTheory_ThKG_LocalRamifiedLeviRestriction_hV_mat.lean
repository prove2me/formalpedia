-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.hV_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:44.442204+00:00
-- url     : https://prove2.me/submissions/ce9b4a92-f3c5-4c2d-b6cb-d374a4f9c7d6

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Theorems.hex_4d.hex_f9.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_open
import Theorems.hex_da.hex_5a.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_compact
import Theorems.hex_14.hex_70.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution : ∀ W ∈ 𝓝 (0 : Matrix m n k), ∃ H : AddSubgroup (Matrix m n k), IsOpen (H : Set (Matrix m n k)) ∧
    IsCompact (H : Set (Matrix m n k)) ∧ (H : Set (Matrix m n k)) ⊆ W := fun _ hW =>
  let ⟨c, hc, h⟩ := mb_small hW
  ⟨mb m n c, mb_open hc, mb_compact c, h⟩
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
