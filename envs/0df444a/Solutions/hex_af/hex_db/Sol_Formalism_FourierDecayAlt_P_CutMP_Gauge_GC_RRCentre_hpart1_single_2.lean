-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre.hpart1_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:07.512109+00:00
-- url     : https://prove2.me/submissions/bcc4241e-337f-4397-af88-ea7cc4dceafb

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_1e.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRCentre
import Theorems.hex_57.hex_70.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_hpk_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre
theorem _root_.solution (p : Fin (2 * r + k + 1)) (hp : r ≤ p.val ∧ p.val ≤ r + k) :
    hpart1 (Hpk k r) (Matrix.single p p (1 : ℂ)) = 0 := by
  unfold hpart1
  rw [hpk_single p hp, sub_self, smul_zero]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre
