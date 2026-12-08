-- Prove2me | solution 1 for PositivityTheory.jumpWindows.InverseDerivativeContinuity.chart_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:13:01.293502+00:00
-- url     : https://prove2.me/submissions/03bbde92-5c7d-406b-b154-3cf76fb44976

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.InverseDerivativeContinuity
theorem _root_.solution (f : GA E a → ℂ) (g : GA E a) : chart f g (oneL E a) = f g := by
  have e := chart_val f g 1
  rw [map_one, mul_one] at e
  exact e
end PositivityTheory.jumpWindows.InverseDerivativeContinuity
