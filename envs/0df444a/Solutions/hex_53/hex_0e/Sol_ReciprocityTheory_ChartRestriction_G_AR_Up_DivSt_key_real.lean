-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt.key_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:14.964089+00:00
-- url     : https://prove2.me/submissions/e5df1d0d-8c6d-4478-8e78-48e1a371ac01

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_c0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_JetsPf
import Definitions.hex_46.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionOfSubCoefficients
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_57.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStartPf
import Theorems.hex_3c.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_sq_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt
theorem _root_.solution {pd pf pl e W A K c : ℝ} {T : ℕ} (hpd0 : 0 ≤ pd) (hpl0 : 0 ≤ pl) (he : 0 ≤ e)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hA : A = Real.sqrt K * Real.sqrt W) (hpd : pd ≤ pf + pl)
    (hl : pl ≤ c * A ^ T) (hWe : W ^ T * e ≤ 1) :
    pd ^ 2 * e ≤ 2 * (pf ^ 2 * e) + 2 * c ^ 2 * K ^ T := by
  have hAT : (A ^ T) ^ 2 = K ^ T * W ^ T := by
    rw [← pow_mul, mul_comm T 2, pow_mul, hA, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hW, mul_pow]
  have h1 : pd ^ 2 ≤ 2 * pf ^ 2 + 2 * pl ^ 2 := (pow_le_pow_left₀ hpd0 hpd 2).trans (sq_add_le pf pl)
  have h2 : pl ^ 2 ≤ c ^ 2 * (K ^ T * W ^ T) := by
    rw [← hAT]
    calc pl ^ 2 ≤ (c * A ^ T) ^ 2 := pow_le_pow_left₀ hpl0 hl 2
      _ = c ^ 2 * (A ^ T) ^ 2 := by ring
  have h3 : pl ^ 2 * e ≤ c ^ 2 * K ^ T := by
    calc pl ^ 2 * e ≤ c ^ 2 * (K ^ T * W ^ T) * e := mul_le_mul_of_nonneg_right h2 he
      _ = c ^ 2 * K ^ T * (W ^ T * e) := by ring
      _ ≤ c ^ 2 * K ^ T * 1 := mul_le_mul_of_nonneg_left hWe (by positivity)
      _ = _ := mul_one _
  calc pd ^ 2 * e ≤ (2 * pf ^ 2 + 2 * pl ^ 2) * e := mul_le_mul_of_nonneg_right h1 he
    _ = 2 * (pf ^ 2 * e) + 2 * (pl ^ 2 * e) := by ring
    _ ≤ 2 * (pf ^ 2 * e) + 2 * (c ^ 2 * K ^ T) := by gcongr
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt
