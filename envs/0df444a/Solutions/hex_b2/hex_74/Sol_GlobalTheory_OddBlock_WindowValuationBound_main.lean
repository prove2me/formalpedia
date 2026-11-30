-- Prove2me | solution 1 for GlobalTheory.OddBlock.WindowValuationBound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:25.54151+00:00
-- url     : https://prove2.me/submissions/6c4956e1-0222-4ee0-a953-d23b4ad2de38

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_7d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreBoundsFactorialMultiIndexCapelliStatement
import Definitions.hex_86.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DetFrobeniusSubPowSupportStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightNonnegExpOfWeightGeInvPrimeSubOneStatement
import Definitions.hex_60.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_BiadditiveInSingleVariables
import Definitions.hex_ba.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorialWeightedPairingDetPowProportionalStatement
import Definitions.hex_a7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DeterminantPairingQuotientValuationLowerBoundStatement
import Definitions.hex_f5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdIccMulFactorial
import Definitions.hex_0d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LegendreAndCapelli
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RadiiValuationDifferences
import Definitions.hex_ce.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NewtonBoundPosAndNewtonStep
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockValueOnRowsEqStatement
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SumEqOfIsHomogeneous
import Theorems.hex_01.hex_78.Thm_GlobalTheory_OddBlock_ExpShift_main
import Theorems.hex_34.hex_58.Thm_GlobalTheory_OddBlock_ExpBinomial_main
import Theorems.hex_ab.hex_cf.Thm_GlobalTheory_OddBlock_BinomialValue_main
import Theorems.hex_e3.hex_b1.Thm_GlobalTheory_OddBlock_WindowValuationBound_capNat_ne_zero
import Theorems.hex_b8.hex_99.Thm_GlobalTheory_OddBlock_WindowValuationBound_value_zero_rows
import Theorems.hex_e1.hex_d1.Thm_GlobalTheory_OddBlock_WindowValuationBound_val_pow_real
import Theorems.hex_8f.hex_8b.Thm_GlobalTheory_OddBlock_WindowValuationBound_val_neg_inv_real
import Theorems.hex_f0.hex_c1.Thm_GlobalTheory_OddBlock_WindowValuationBound_one_le_window
import Theorems.hex_e0.hex_7a.Thm_GlobalTheory_CayleyCapelli_main
import Theorems.hex_84.hex_e2.Thm_GlobalTheory_DetPairingBound_main
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_DetPowPairing_main
import Theorems.hex_b2.hex_26.Thm_GlobalTheory_DiagBlock_main
import Theorems.hex_65.hex_a8.Thm_GlobalTheory_LegendreFacts_capelli_bound
import Theorems.hex_1d.hex_ab.Thm_GlobalTheory_UnitCase_main
import Theorems.hex_c4.hex_02.Thm_GlobalTheory_newtonBound_pos_and_newtonStep
import Theorems.hex_c3.hex_53.Thm_GlobalTheory_radii_valuation_differences
import Theorems.hex_de.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PowerSeriesCoeffGaps_natCast_eq_factorization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.OddBlock GlobalTheory.OddBlock.WindowValuationBound
open Formalism.IncomingBounds (capNat LamP detL detR jetAt0 mvExp mfact hP expE PVar gam)
namespace GlobalTheory.OddBlock.WindowValuationBound
theorem _root_.solution : ThmP := by
  intro C _ _ v l hl h5 hv i hi n n0 hn hn0 h1 hM1 hM2
  refine ⟨fun h0 Y0 => ?_, fun h0 y => ?_⟩
  swap
  · subst h0
    exact value_zero_rows C l i h1 y
  have hi1 : 1 ≤ i := hi.pos
  obtain ⟨a, ha0, hLam, hbd⟩ := GlobalTheory.OddBlock.BinomialValue.main C v l hl h5 hv i hi n0 h1 hM1 hM2
  obtain ⟨hE, -, hI2, -⟩ := GlobalTheory.radii_valuation_differences
  have hS := one_le_window l i n0 hl.two_le h0
  obtain ⟨y, hy1, hy2, hy3⟩ := GlobalTheory.newtonBound_pos_and_newtonStep.2 C v (S0 l i n0) a hS ha0 (fun s hs => by
    have hpos := GlobalTheory.newtonBound_pos_and_newtonStep.1 l h5 i n0 s hi1 h0 hs
    exact lt_of_lt_of_le (WithTop.coe_pos.2 hpos) (hbd s (hS.trans hs))) Y0
  refine ⟨y, hy1, hy2, ?_⟩
  have hv' : v (l : C) = ((1 : ℝ) : WithTop ℝ) := hv
  have hcap : v (capNat n0 (l ^ i * y) : C) =
      ((padicValNat l (capNat n0 (l ^ i * y)) : ℝ) : WithTop ℝ) := by
    rw [ReciprocityTheory.ChartRestriction.G.Sh.PowerSeriesCoeffGaps.natCast_eq_factorization v hl hv (capNat_ne_zero _ _),
      Nat.factorization_def _ hl]
  rw [hLam y, v.map_mul, v.map_mul,
    val_pow_real v (val_neg_inv_real v (val_pow_real v hv' (expE l i))) (n0 * y), hcap,
    ← WithTop.coe_add]
  refine le_trans (add_le_add le_rfl hy3) ?_
  rw [add_zero, WithTop.coe_le_coe]
  obtain ⟨f1, f2⟩ := GlobalTheory.LegendreFacts.capelli_bound l hl n0 n (l ^ i * y) hn hn0
  have e1 := (hE l i hl.two_le hi).2
  have e2 := (hI2 l i hl.two_le hi1).1
  unfold bdP
  rw [← e2, ← e1]
  have e3 : (n0 : ℝ) * ((l ^ i * y : ℕ) : ℝ) / ((l : ℝ) - 1) =
      (n0 : ℝ) * y * ((l : ℝ) ^ i / ((l : ℝ) - 1)) := by
    push_cast
    ring
  rw [e3] at f1 f2
  push_cast
  nlinarith
end GlobalTheory.OddBlock.WindowValuationBound
