-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gN_le_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:16.030878+00:00
-- url     : https://prove2.me/submissions/753ea269-802d-496b-9a0c-5a35c8ed6a44

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Theorems.hex_6a.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_mem
import Theorems.hex_ec.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_inv
import Theorems.hex_a9.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_inv_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution {g : Mat k r} (hg : g ∈ GV k r) : gN g ≤ KH k r * gN g⁻¹ := by
  unfold KH
  have h := gN_inv_le (gv_inv_mem hg)
  rwa [gv_inv_inv hg] at h
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
