-- Prove2me | solution 1 for GlobalTheory.DetDepthBasis.derivAt0_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:46:52.983784+00:00
-- url     : https://prove2.me/submissions/50845620-9275-47e9-9a23-3754ea22b00a

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartIndependentClosedField
import Definitions.hex_c9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvaria
import Theorems.hex_d8.hex_db.Thm_GlobalTheory_DetDepthBasis_derivAt0_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DetDepthBasis
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
noncomputable section
variable {C : Type} [Field C]
namespace GlobalTheory.DetDepthBasis
theorem _root_.solution {σ : Type} (k : C) (P : MvPolynomial σ C) (h : MvPowerSeries σ C) :
    derivAt0 (MvPolynomial.C k * P) h = k * derivAt0 P h := by
  rw [derivAt0_eq_sum _ h P.support (by rw [← MvPolynomial.smul_eq_C_mul]; exact MvPolynomial.support_smul),
    derivAt0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_C_mul]
  ring
end GlobalTheory.DetDepthBasis
