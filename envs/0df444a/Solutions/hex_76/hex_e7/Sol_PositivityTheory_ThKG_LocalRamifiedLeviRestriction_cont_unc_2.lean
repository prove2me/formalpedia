-- Prove2me | solution 2 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cont_unc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:06.006888+00:00
-- url     : https://prove2.me/submissions/ca908383-9894-4194-a4db-179673096cbc

import Mathlib
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
theorem solution : Continuous fun (S : Matrix m n k) (x : m × n) => S x.1 x.2 := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
