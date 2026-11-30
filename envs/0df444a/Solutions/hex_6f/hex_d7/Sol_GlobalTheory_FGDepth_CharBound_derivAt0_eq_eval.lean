-- Prove2me | solution 1 for GlobalTheory.FGDepth.CharBound.derivAt0_eq_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:05:11.212592+00:00
-- url     : https://prove2.me/submissions/2c576bc5-dc35-43ae-b35d-07efedbd8eb3

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]
variable [CharZero C]
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution {σ : Type} (P : MvPolynomial σ C) (g : MvPowerSeries σ C) (w : σ → C)
    (hg : ∀ α, coeff α g = α.prod fun s n => w s ^ n / (n.factorial : C)) :
    derivAt0 P g = MvPolynomial.eval w P := by
  rw [MvPolynomial.eval_eq, derivAt0]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hg, mfact, mul_assoc, ← Finsupp.prod_mul]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  have : (((α s).factorial : ℕ) : C) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
end GlobalTheory.FGDepth.CharBound
