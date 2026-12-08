-- Prove2me | solution 3 for Formalism.MainNotions.S.Gauge.of_thetaExp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:15:18.520909+00:00
-- url     : https://prove2.me/submissions/6f482d6e-38e7-4115-be4f-49ae6026ccbe

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (t : EuclideanSpace ℝ (Fin (dimL ε))) :
    Matrix.of (thetaExp ε t) = NormedSpace.exp (linT ε t) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.of; try unfold thetaExp; try unfold NormedSpace.exp; first | rfl | omega | ring | norm_num | simp_all | grind)
