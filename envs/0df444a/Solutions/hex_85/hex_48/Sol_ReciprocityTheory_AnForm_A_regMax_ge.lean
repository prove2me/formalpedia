-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.regMax_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T12:40:32.609084+00:00
-- url     : https://prove2.me/submissions/af418e5a-d568-4da6-9973-f5e0ca3f5c7d

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_4c.hex_6b.Thm_ReciprocityTheory_AnForm_A_exists_tmax
import Theorems.hex_3b.hex_2c.Thm_ReciprocityTheory_AnForm_A_integral_affine_kK
import Theorems.hex_c6.hex_e0.Thm_ReciprocityTheory_AnForm_A_regMax_eq_kK
import Theorems.hex_16.hex_95.Thm_ReciprocityTheory_AnForm_A_continuous_tmax_shift
import Theorems.hex_5b.hex_fc.Thm_ReciprocityTheory_AnForm_A_integral_kK_mono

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
theorem _root_.solution (η : ℝ) (t : ι → ℝ) : tmax t ≤ regMax η t := by
  obtain ⟨i, hi⟩ := exists_tmax t
  rw [regMax_eq_kK]
  calc tmax t = t i := hi
    _ = ∫ h, (t i + η * h i) * kK h := (integral_affine_kK (t i) η i).symm
    _ ≤ ∫ h, tmax (fun j => t j + η * h j) * kK h :=
        integral_kK_mono (F := fun h => t i + η * h i) (G := fun h => tmax (fun j => t j + η * h j))
          (continuous_const.add (continuous_const.mul (continuous_apply i)))
          (continuous_tmax_shift η t) fun h _ => le_tmax (fun j => t j + η * h j) i
end ReciprocityTheory.AnForm.A
