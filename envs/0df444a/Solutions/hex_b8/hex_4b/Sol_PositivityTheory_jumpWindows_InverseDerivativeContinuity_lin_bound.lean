-- Prove2me | solution 1 for PositivityTheory.jumpWindows.InverseDerivativeContinuity.lin_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:14:01.235287+00:00
-- url     : https://prove2.me/submissions/dbb5ed19-2484-49aa-9ebe-fcb3fc8a5fec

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
namespace PositivityTheory.jumpWindows.InverseDerivativeContinuity
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →ₗ[ℝ] W) : ∃ K, 0 ≤ K ∧ ∀ x, ‖L x‖ ≤ K * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, fun x => (LinearMap.toContinuousLinearMap L).le_opNorm x⟩
end PositivityTheory.jumpWindows.InverseDerivativeContinuity
