-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.injOn_thetaExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:38.249568+00:00
-- url     : https://prove2.me/submissions/60dd1742-f118-467e-b16b-96708ce1ec66

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_4d.hex_7e.Thm_Formalism_MainNotions_S_Gauge_linT_injective
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp
import Theorems.hex_74.hex_da.Thm_Formalism_MainNotions_S_Gauge_exists_injOn_expM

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
theorem _root_.solution (ε : Fin n → Bool) : ∃ ρ₀ > 0, Set.InjOn (thetaExp ε) (Metric.ball 0 ρ₀) := by
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_expM (n := n)
  obtain ⟨ρ₀, hρ₀, hcont⟩ := Metric.continuousAt_iff.1 (linT ε).continuous.continuousAt δ hδ
  refine ⟨ρ₀, hρ₀, fun s hs t ht e => ?_⟩
  have hs' : linT ε s ∈ Metric.ball (0 : Matrix (Fin n) (Fin n) ℂ) δ := by
    have := hcont (show dist s 0 < ρ₀ from hs); rwa [map_zero] at this
  have ht' : linT ε t ∈ Metric.ball (0 : Matrix (Fin n) (Fin n) ℂ) δ := by
    have := hcont (show dist t 0 < ρ₀ from ht); rwa [map_zero] at this
  have e' : NormedSpace.exp (linT ε s) = NormedSpace.exp (linT ε t) := by
    rw [← of_thetaExp, ← of_thetaExp, e]
  exact linT_injective ε (hinj _ hs' _ ht' e')
end Formalism.MainNotions.S.Gauge
