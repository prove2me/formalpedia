-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.coeff_mul_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:19:37.42368+00:00
-- url     : https://prove2.me/submissions/69cf2621-524d-4377-9ef9-9584833aebc0

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_ff.hex_96.Thm_GlobalTheory_RowLaw_GoodPair_eq_ee
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_RowLaw_GoodPair_weight_wv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {τ : Type} {V : VF C}
namespace GlobalTheory.RowLaw.GoodPair
theorem _root_.solution {F G : MvPowerSeries (Fin 2) C} {a b a' b' : ℕ} (hF : F ∈ ordGe C (wv 0) a)
    (hF' : F ∈ ordGe C (wv 1) b) (hG : G ∈ ordGe C (wv 0) a') (hG' : G ∈ ordGe C (wv 1) b') :
    coeff (ee (a + a') (b + b')) (F * G) = coeff (ee a b) F * coeff (ee a' b') G := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (ee a b, ee a' b')]
  · rintro ⟨e, e'⟩ he hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have h0 := congrArg (fun x => x 0) he
    have h1 := congrArg (fun x => x 1) he
    simp only [Finsupp.add_apply, ee_zero, ee_one] at h0 h1
    by_contra hc
    obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.1 hc
    have g1 : ¬ e 0 < a := fun h => hc1 (hF e (by rwa [weight_wv]))
    have g2 : ¬ e 1 < b := fun h => hc1 (hF' e (by rwa [weight_wv]))
    have g3 : ¬ e' 0 < a' := fun h => hc2 (hG e' (by rwa [weight_wv]))
    have g4 : ¬ e' 1 < b' := fun h => hc2 (hG' e' (by rwa [weight_wv]))
    exact hne (Prod.ext (eq_ee (by simp only; omega) (by simp only; omega))
      (eq_ee (by simp only; omega) (by simp only; omega)))
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (eq_ee (by simp) (by simp))) h
end GlobalTheory.RowLaw.GoodPair
