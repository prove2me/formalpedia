-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MFix.orbit_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:55:37.737685+00:00
-- url     : https://prove2.me/submissions/f967d475-5968-4f99-8809-4ff911572cf9

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_93.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConv
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Theorems.hex_91.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MFix_a_nonneg
import Theorems.hex_3e.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul
import Theorems.hex_77.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_mc_sig_left
import Theorems.hex_db.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Fold_pow_mul_le
import Theorems.hex_bc.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_gN_nonneg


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
theorem _root_.solution (hGL : GNLower) (X : SigData k r) (ha : aM k r ≤ X.a) {x : Mat k r} (hx : x ∈ GV k r) :
    X.σ x X.w ∈ VflA X X.a := by
  refine ⟨|X.Cw| * gN x⁻¹ ^ X.a, fun g hg => ?_⟩
  rw [mc_sig_left X X.w X.w hg hx]
  have h1 := X.dec (g * x) (gv_mul hg hx)
  have h2 := pow_mul_le hGL hg hx (a_nonneg X ha)
  have h3 : 0 ≤ gN (g * x) ^ (-X.a) := Real.rpow_nonneg (bc_gN_nonneg _) _
  calc ‖mc X X.w X.w (g * x)‖ ≤ X.Cw * gN (g * x) ^ (-X.a) := h1
    _ ≤ |X.Cw| * gN (g * x) ^ (-X.a) := mul_le_mul_of_nonneg_right (le_abs_self _) h3
    _ ≤ |X.Cw| * (gN x⁻¹ ^ X.a * gN g ^ (-X.a)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |X.Cw| * gN x⁻¹ ^ X.a * gN g ^ (-X.a) := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
