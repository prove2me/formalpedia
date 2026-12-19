-- Prove2me | solution 2 for PositivityTheory.PfEss.segment_gives_square_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:13:55.529354+00:00
-- url     : https://prove2.me/submissions/e7dc31e5-5b79-4648-9e44-c68143be6ad9

import Mathlib
import Definitions.hex_07.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TempProdUsedOf
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_db.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentOfTwistedSquareIntegrable
import Definitions.hex_31.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_ExistsUnitaryCentralTwist
import Definitions.hex_70.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_Development
import Theorems.hex_7a.hex_63.Thm_PositivityTheory_PfEss_exists_unitary_central_twist
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_77.hex_46.Thm_PositivityTheory_PfEss_H13_square_integrable_of_segment_twist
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
namespace PositivityTheory.PfEss
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hF : GlobalTheory.Published.StandardFunctorsFiniteLength) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], Zc.LSegJacquet k → ∀ (δ : IrrGL k), (∃ Δ : Segment k, IsLSeg Δ δ.rep) →
      ∃ (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ), IsSqIntCoeff (δ.tw χ hχ).rep := by
  exact PositivityTheory.PfEss.H13.square_integrable_of_segment_twist (exists_unitary_central_twist hA) hA hF
end PositivityTheory.PfEss
