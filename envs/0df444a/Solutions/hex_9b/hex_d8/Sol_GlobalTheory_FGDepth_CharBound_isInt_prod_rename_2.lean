-- Prove2me | solution 2 for GlobalTheory.FGDepth.CharBound.isInt_prod_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:10.778919+00:00
-- url     : https://prove2.me/submissions/63068718-d175-4232-a7d7-6ce6dca1f4b6

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_e6.hex_a2.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_mul__928d570806b8
import Theorems.hex_d3.hex_8a.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_one__2a37037ac0ef
import Theorems.hex_f4.hex_b0.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_X__f794c25d80c6
import Theorems.hex_36.hex_0c.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_subst__2be9ea043e7e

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
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) (i d : ℕ)
    (χ : Fin i → MvPowerSeries (Fin d) C) (h : ∀ b, MvIsInt v (χ b)) :
    MvIsInt v (∏ b, subst (fun e : Fin d =>
      (X (⟨b, e⟩ : Σ _ : Fin i, Fin d) : MvPowerSeries (Σ _ : Fin i, Fin d) C)) (χ b)) :=
  Finset.prod_induction _ (MvIsInt v) (fun _ _ => mvIsInt_mul') mvIsInt_one'
    fun b _ => mvIsInt_subst' (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
      (fun _ => mvIsInt_X' _) (h b)
end GlobalTheory.FGDepth.CharBound
