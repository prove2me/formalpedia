-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.bd_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:02.937897+00:00
-- url     : https://prove2.me/submissions/7a961d01-cdf4-4190-ac87-fba201f21b97

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_0b.hex_be.Thm_PositivityTheory_Rg_Ming_NfX_E_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {a b j : ℕ} : Bd (1 : ValueGroupWithZero k) (E k a b j) := fun i l => by
  rw [E_apply]; split_ifs <;> simp
end PositivityTheory.Rg.Ming.NfX
