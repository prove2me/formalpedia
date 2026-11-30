-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.contDiff_thetaExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:09:03.549975+00:00
-- url     : https://prove2.me/submissions/3bf22be5-6990-4458-96f9-41bc1831f34c

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_cd.hex_02.Thm_Formalism_MainNotions_S_Gauge_contDiff_expM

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
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : ContDiff ℝ ⊤ (thetaExp ε) := by
  rw [contDiff_pi]; intro i
  rw [contDiff_pi]; intro j
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have h1 : ContDiff ℝ ⊤ (fun t => NormedSpace.exp (linT ε t)) := contDiff_expM.comp (linT ε).contDiff
  have h2 : ContDiff ℝ ⊤ (fun t => L (NormedSpace.exp (linT ε t))) := L.contDiff.comp h1
  exact h2
end Formalism.MainNotions.S.Gauge
