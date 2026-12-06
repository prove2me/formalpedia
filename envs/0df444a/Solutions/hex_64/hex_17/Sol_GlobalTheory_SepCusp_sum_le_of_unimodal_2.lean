-- Prove2me | solution 2 for GlobalTheory.SepCusp.sum_le_of_unimodal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:29.600959+00:00
-- url     : https://prove2.me/submissions/ccbaa44c-59ea-416f-9926-9f625711c2a1

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_8e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.GramDeterminantReal ReciprocityTheory.ChartRestriction.G.FD.PositiveMinorUnits
  ReciprocityTheory.ChartRestriction.G.FD.MajorantFamilyNorms ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FactorialDivisibilityBounds
noncomputable section
open GlobalTheory GlobalTheory.SepCusp
namespace GlobalTheory.SepCusp
theorem _root_.solution (a L : ℕ → ℝ) (p r : ℕ) (hp : p ≤ r) (M : ℝ) (h0 : L 0 = 0) (hr : L r = 0)
    (hup : ∀ k < p, L k ≤ L (k + 1)) (hdown : ∀ k, p ≤ k → k < r → L (k + 1) ≤ L k)
    (ha : ∀ k < p, a k ≤ M) (hb : ∀ k, p ≤ k → k < r → M + 1 / 2 ≤ a k) :
    ∑ k ∈ Finset.range r, a k * (L (k + 1) - L k) ≤ -(1 / 2) * L p := by
  rw [← Finset.sum_range_add_sum_Ico _ hp]
  have h1 : ∑ k ∈ Finset.range p, a k * (L (k + 1) - L k) ≤
      ∑ k ∈ Finset.range p, M * (L (k + 1) - L k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (ha k (Finset.mem_range.mp hk))
      (sub_nonneg.mpr (hup k (Finset.mem_range.mp hk)))
  have h2 : ∑ k ∈ Finset.Ico p r, a k * (L (k + 1) - L k) ≤
      ∑ k ∈ Finset.Ico p r, (M + 1 / 2) * (L (k + 1) - L k) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonpos_right
      (hb k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
      (sub_nonpos.mpr (hdown k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2))
  rw [← Finset.mul_sum, Finset.sum_range_sub, h0] at h1
  rw [← Finset.mul_sum, Finset.sum_Ico_sub L hp, hr] at h2
  linarith
end GlobalTheory.SepCusp
