-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.toMatrix_cmV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:21:28.243459+00:00
-- url     : https://prove2.me/submissions/a103af2b-157b-421a-8f20-2c5061f01a6b

import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Theorems.hex_bc.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_eq_sum
import Theorems.hex_20.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cmV_eq_sum
import Theorems.hex_bf.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_fockMatrix_conjTranspose_eq_transpose
import Theorems.hex_31.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_lf_toMatrix_cm
import Theorems.hex_2b.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_lf_toMatrix_cp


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
theorem _root_.solution (v : Fin n × Fin n → ℂ) :
    LinearMap.toMatrix (fockBasis n) (fockBasis n) (cmV v) =
      (LinearMap.toMatrix (fockBasis n) (fockBasis n) (cpV v))ᴴ := by
  rw [cmV_eq_sum, cpV_eq_sum, map_sum, map_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, Matrix.conjTranspose_smul, lf_toMatrix_cm, lf_toMatrix_cp, fockMatrix_conjTranspose_eq_transpose]
end ReciprocityTheory.ChartRestriction.DS.TRGap
