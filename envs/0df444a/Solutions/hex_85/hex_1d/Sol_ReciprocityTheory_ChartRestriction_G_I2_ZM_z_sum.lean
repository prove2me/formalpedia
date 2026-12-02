-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.z_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:31.294439+00:00
-- url     : https://prove2.me/submissions/58ee1747-d9c2-45e2-baf3-7c6596365112

import Definitions.hex_2a.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IKDiscrete
import Definitions.hex_3e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZmGAddI
import Theorems.hex_ab.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) (k : Fin (dK K))
    {κ : Type} (F : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    z K k (∑ j ∈ F, f j) = ∑ j ∈ F, z K k (f j) := by
  classical
  refine Finset.induction_on F ?_ ?_
  · simp [z, Hf]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, z_add, ih]
end ReciprocityTheory.ChartRestriction.G.I2.ZM
