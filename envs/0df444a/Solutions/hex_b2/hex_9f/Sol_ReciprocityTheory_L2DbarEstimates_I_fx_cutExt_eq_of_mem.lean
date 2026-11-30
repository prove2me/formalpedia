-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_cutExt_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:50:16.22114+00:00
-- url     : https://prove2.me/submissions/3fb12d99-528c-4af4-ae4c-538debfbcf96

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_cf.hex_16.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_gt_eq_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (c : M → ℂ) (W : M → Set M) (m : ℝ) (χ : ℝ → ℝ)
    (hχ : IsCutoff χ) (ε : ℝ) (hε : 0 < ε)
    (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) (p : M) (hp : p ∈ zeroSet n g)
    (x : M) (hx : x ∈ W p) (hev : ev n g ph r x ≤ ε ^ 2 / 2) :
    cutExt n z g ph r c W χ ε x = c p * jac n z g x := by
  unfold cutExt
  have h12 : ev n g ph r x / ε ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [hχ.2.1 _ h12, Complex.ofReal_one, one_mul, fx_gt_eq_of_mem n z g ph r c W m hS hL p hp x hx]
end ReciprocityTheory.L2DbarEstimates.I
