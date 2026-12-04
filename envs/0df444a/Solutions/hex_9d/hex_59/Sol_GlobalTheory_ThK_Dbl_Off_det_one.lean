-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.det_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:37:44.418869+00:00
-- url     : https://prove2.me/submissions/11e14ebe-c41e-45d9-b53e-6c139557360a

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
namespace GlobalTheory.ThK.Dbl.Off
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} {N Q : Matrix (Fin n) (Fin n) R} (h : Q * N = N) (h' : N * Q = 0) :
    (1 + N).det = 1 := by rw [← h, det_one_add_mul_comm, h', add_zero, Matrix.det_one]
end GlobalTheory.ThK.Dbl.Off
