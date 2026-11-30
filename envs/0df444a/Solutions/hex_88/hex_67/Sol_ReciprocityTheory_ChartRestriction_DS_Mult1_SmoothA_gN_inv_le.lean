-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.gN_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:10.772312+00:00
-- url     : https://prove2.me/submissions/28be57a7-ba21-44ed-aa71-f6dd4e73ae6c

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Theorems.hex_32.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_mul_le
import Theorems.hex_84.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_nonneg
import Theorems.hex_58.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gN_conjT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {g : Mat k r} (hg : g ∈ GV k r) : gN g⁻¹ ≤ gN (Hpk k r) ^ 2 * gN g := by
  rw [gv_inv_eq hg]
  calc gN (Hpk k r * gᴴ * Hpk k r) ≤ gN (Hpk k r * gᴴ) * gN (Hpk k r) := gN_mul_le _ _
    _ ≤ gN (Hpk k r) * gN gᴴ * gN (Hpk k r) :=
        mul_le_mul_of_nonneg_right (gN_mul_le _ _) (gN_nonneg _)
    _ = gN (Hpk k r) ^ 2 * gN g := by rw [gN_conjT]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
