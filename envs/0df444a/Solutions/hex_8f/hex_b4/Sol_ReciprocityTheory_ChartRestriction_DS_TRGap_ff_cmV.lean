-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_cmV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:09.915423+00:00
-- url     : https://prove2.me/submissions/b94ac61b-ede4-47be-8c6e-3461e3099eaf

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_map_contractLeft
import Theorems.hex_7f.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dualV_adPhys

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
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (v : Fin n × Fin n → ℂ) :
    (ff ε k).toLinearMap * cmV v = cmV (adPhys ε k v) * (ff ε k).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, cmV, AlgHom.toLinearMap_apply, ff]
  rw [dualV_adPhys hk v, map_contractLeft]
end ReciprocityTheory.ChartRestriction.DS.TRGap
