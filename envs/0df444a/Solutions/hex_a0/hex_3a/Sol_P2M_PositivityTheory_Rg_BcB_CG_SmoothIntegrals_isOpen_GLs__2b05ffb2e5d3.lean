-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_isOpen_GLs__2b05ffb2e5d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:36:31.171896+00:00
-- url     : https://prove2.me/submissions/2cf4166c-51b6-47c9-9238-2e651e293486

import Definitions.hex_f1.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothA
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Definitions.hex_da.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnInvReal
import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Metric Set
open GlobalTheory.CuspRep
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
omit [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.BcB.CG.SmoothIntegrals
theorem _root_.solution : IsOpen (GLs n) :=
  isOpen_ne.preimage (Continuous.matrix_det continuous_id)
end PositivityTheory.Rg.BcB.CG.SmoothIntegrals
