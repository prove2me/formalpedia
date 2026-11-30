-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.dualV_adPhys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:28:17.754823+00:00
-- url     : https://prove2.me/submissions/b1ffb512-abe9-4ee5-a856-3e66896adcc6

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_97.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_unitary
import Theorems.hex_2b.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dualV_eq_dot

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
    dualV v = dualV (adPhys ε k v) ∘ₗ adPhys ε k := by
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, dualV_eq_dot, dualV_eq_dot]
  simp only [adPhys, Matrix.mulVecLin_apply]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, adMat_unitary hk, Matrix.vecMul_one]
end ReciprocityTheory.ChartRestriction.DS.TRGap
