-- Prove2me | solution 1 for GlobalTheory.RowVal.EndCalc.end_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:40:47.995579+00:00
-- url     : https://prove2.me/submissions/e0454730-eecd-4157-90b0-ab867f340c62

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_87.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAxes
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Theorems.hex_21.hex_df.Thm_GlobalTheory_RowVal_EndCalc_constantCoeff_expMulLog
import Theorems.hex_a0.hex_63.Thm_GlobalTheory_RowVal_EndCalc_expMulLog_expMulLog
import Theorems.hex_62.hex_70.Thm_GlobalTheory_RowVal_EndCalc_formalAdd_endP
import Theorems.hex_6a.hex_b5.Thm_GlobalTheory_RowVal_EndCalc_expMulLog_zero
import Theorems.hex_84.hex_51.Thm_GlobalTheory_RowVal_EndCalc_hAt_zero_right
import Theorems.hex_f8.hex_45.Thm_GlobalTheory_RowVal_EndCalc_hAt_zero_left
import Theorems.hex_60.hex_14.Thm_GlobalTheory_RowVal_EndCalc_formalAdd_integral
import Theorems.hex_a1.hex_9f.Thm_GlobalTheory_RowVal_EndCalc_expMulLog_integral
import Theorems.hex_31.hex_ce.Thm_GlobalTheory_RowVal_EndCalc_add_left_log
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_RowVal_EndCalc_add_right_log
import Theorems.hex_61.hex_01.Thm_GlobalTheory_RowVal_EndCalc_symm_log
import Theorems.hex_8e.hex_32.Thm_GlobalTheory_RowVal_EndCalc_adj_log
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_76.hex_62.Thm_GlobalTheory_RowVal_intS_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc
open MvPowerSeries
variable {C : Type} [Field C] {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
  {X : RawChart C d I κ}
variable [CharZero C]
namespace GlobalTheory.RowVal.EndCalc
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (d : ℕ) (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → IntEnd X V 0 ∧ (∀ A B, IntEnd X V A → IntEnd X V B → IntEnd X V (A + B)) ∧ (∀ A B, IntEnd X V A → IntEnd X V B → IntEnd X V (A * B)) ∧ (∀ A, hEnd X A 0 = 0 ∧ hEnd X 0 A = 0) ∧ (∀ A A' B, IntEnd X V A → IntEnd X V A' → IntEnd X V B → hEnd X A B + hEnd X A' B - hEnd X (A + A') B ∈ logInt V κ ∧ hEnd X B A + hEnd X B A' - hEnd X B (A + A') ∈ logInt V κ) ∧ (∀ A B, IntEnd X V A → IntEnd X V B → hEnd X B A - hEnd X A B ∈ logInt V κ) ∧ (∀ M M' A B, IsEnd X V M M' → IntEnd X V A → IntEnd X V B → hEnd X (M * A) B - hEnd X A (M' * B) ∈ logInt V κ) := by
  intro C _ _ V d I _ κ _ X H
  have hX : ∀ s : κ, constantCoeff (MvPowerSeries.X s : MvPowerSeries κ C) = 0 := fun s => constantCoeff_X s
  have hc : ∀ A s, constantCoeff (endP X A (MvPowerSeries.X : κ → MvPowerSeries κ C) s) = 0 :=
    fun A => constantCoeff_expMulLog H hX A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [expMulLog_zero H]
    exact intS_zero
  · intro A B hA hB i
    rw [← formalAdd_endP H hX]
    exact formalAdd_integral H (P := ![endP X A MvPowerSeries.X, endP X B MvPowerSeries.X])
      (fun j => by fin_cases j <;> exact hc _) (fun j => by fin_cases j; exacts [hA, hB]) i
  · intro A B hA hB i
    rw [← expMulLog_expMulLog H hX]
    exact expMulLog_integral H hA (hc B) hB i
  · intro A
    unfold hEnd
    rw [expMulLog_zero H]
    exact ⟨hAt_zero_right H (hc A), hAt_zero_left H (hc A)⟩
  · intro A A' B hA hA' hB
    unfold hEnd
    rw [← formalAdd_endP H hX]
    exact ⟨add_left_log H (P := ![endP X A MvPowerSeries.X, endP X A' MvPowerSeries.X, endP X B MvPowerSeries.X])
      (fun j => by fin_cases j <;> exact hc _) (fun j => by fin_cases j; exacts [hA, hA', hB]),
      add_right_log H (P := ![endP X B MvPowerSeries.X, endP X A MvPowerSeries.X, endP X A' MvPowerSeries.X])
      (fun j => by fin_cases j <;> exact hc _) (fun j => by fin_cases j; exacts [hB, hA, hA'])⟩
  · intro A B hA hB
    exact symm_log H (hc A) (hc B) hA hB
  · intro M M' A B hM hA hB
    unfold hEnd
    rw [← expMulLog_expMulLog H hX, ← expMulLog_expMulLog H hX]
    exact adj_log H hM (P := ![endP X A MvPowerSeries.X, endP X B MvPowerSeries.X])
      (fun j => by fin_cases j <;> exact hc _) (fun j => by fin_cases j; exacts [hA, hB])
end GlobalTheory.RowVal.EndCalc
