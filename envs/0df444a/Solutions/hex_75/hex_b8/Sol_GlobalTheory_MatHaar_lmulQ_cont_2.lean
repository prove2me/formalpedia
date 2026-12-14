-- Prove2me | solution 2 for GlobalTheory.MatHaar.lmulQ_cont
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:19.016282+00:00
-- url     : https://prove2.me/submissions/1a582868-5fcc-4d40-9dc5-452cb11a29b6

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaar
open PI Topology
variable {m : ℕ}
theorem solution (a : Mx m) : Continuous (lmulQ a : MtM m → MtM m) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
