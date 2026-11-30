-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_cpV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:52:41.048892+00:00
-- url     : https://prove2.me/submissions/14f3e787-b670-4579-9011-c011dfe677bf

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n → ℂ) :
    (ff ε k).toLinearMap * cpV v = cpV (adPhys ε k v) * (ff ε k).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, cpV, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, ff,
    ExteriorAlgebra.map_apply_ι]
end ReciprocityTheory.ChartRestriction.DS.TRGap
