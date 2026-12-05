-- Prove2me | solution 1 for PositivityTheory.PfEss.exists_unitary_central_twist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:42:17.212433+00:00
-- url     : https://prove2.me/submissions/3f6af0ca-d4ad-4957-87fe-83b5cbf3ae43

import Mathlib
import Definitions.hex_07.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TempProdUsedOf
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_db.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentOfTwistedSquareIntegrable
import Definitions.hex_31.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_ExistsUnitaryCentralTwist
import Definitions.hex_70.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_Development
import Theorems.hex_61.hex_5d.Thm_PositivityTheory_PfEss_H2_exists_unitary_central_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.PfEss
theorem solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (y : IrrGL k), ∃ (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ),
      ∀ (t : kˣ) (c : ℂ), Zl.ScalarBy (y.tw χ hχ) t c → ‖c‖ = 1 := by
  exact PositivityTheory.PfEss.H2.exists_unitary_central_twist hA
