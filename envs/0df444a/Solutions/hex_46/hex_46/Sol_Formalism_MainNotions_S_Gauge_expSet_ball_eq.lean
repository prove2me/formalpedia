-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.expSet_ball_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:39:03.128096+00:00
-- url     : https://prove2.me/submissions/81cdf3da-f45e-4679-a641-af98e9e26c44

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp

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
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (ρ : ℝ) :
    {g : Formalism.REAL.UJ ε | (uMat g : MP n) ∈ thetaExp ε '' Metric.ball 0 ρ} = expSet ε (Metric.ball (0 : gLie ε) ρ) := by
  ext g
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨(obG ε).repr.symm t, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map, ← dist_zero_right]; exact ht
    · have e2 : NormedSpace.exp (linT ε t) = uMat g := by rw [← of_thetaExp, e]; rfl
      rw [← e2, linT_apply]
  · rintro ⟨x, hx, e⟩
    refine ⟨(obG ε).repr x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map, ← dist_zero_right]; exact hx
    · rw [thetaExp, linT_apply, LinearIsometryEquiv.symm_apply_apply, ← e]; rfl
end Formalism.MainNotions.S.Gauge
