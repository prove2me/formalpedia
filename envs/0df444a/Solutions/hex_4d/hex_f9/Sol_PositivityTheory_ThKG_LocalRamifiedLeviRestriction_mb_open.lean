-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:07.047772+00:00
-- url     : https://prove2.me/submissions/25029434-f01b-4cfb-82c2-61c10e213d2f

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Theorems.hex_76.hex_e7.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cont_unc
import Theorems.hex_8d.hex_22.Thm_PositivityTheory_KCo_bx_open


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
theorem _root_.solution {c : k} (hc : c ≠ 0) : IsOpen (mb m n c : Set (Matrix m n k)) := by
  have := (bx_open (S := m × n) hc).preimage (cont_unc (k := k))
  convert this using 1
  ext S
  exact ⟨fun h x => h x.1 x.2, fun h i j => h (i, j)⟩
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
