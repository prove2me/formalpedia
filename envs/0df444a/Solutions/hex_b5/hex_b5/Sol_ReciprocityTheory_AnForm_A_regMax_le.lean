-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.regMax_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:40:37.404897+00:00
-- url     : https://prove2.me/submissions/5b9f0c17-feca-4974-a204-a62b7136cb11

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_44.hex_c2.Thm_ReciprocityTheory_AnForm_A_mul_coord_bounds
import Theorems.hex_c6.hex_e0.Thm_ReciprocityTheory_AnForm_A_regMax_eq_kK
import Theorems.hex_16.hex_95.Thm_ReciprocityTheory_AnForm_A_continuous_tmax_shift
import Theorems.hex_5b.hex_fc.Thm_ReciprocityTheory_AnForm_A_integral_kK_mono
import Theorems.hex_40.hex_3a.Thm_ReciprocityTheory_AnForm_A_integral_const_kK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology
open scoped ContDiff Interval
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution {η : ℝ} (hη : 0 ≤ η) (t : ι → ℝ) : regMax η t ≤ tmax t + η / 2 := by
  rw [regMax_eq_kK]
  calc ∫ h, tmax (fun j => t j + η * h j) * kK h ≤ ∫ h, (tmax t + η / 2) * kK h :=
        integral_kK_mono (F := fun h => tmax (fun j => t j + η * h j)) (G := fun _ => tmax t + η / 2)
          (continuous_tmax_shift η t) continuous_const fun h hh =>
          tmax_le fun j => by
            show t j + η * h j ≤ tmax t + η / 2
            linarith [(mul_coord_bounds hη hh j).2, le_tmax t j]
    _ = tmax t + η / 2 := integral_const_kK _
end ReciprocityTheory.AnForm.A
