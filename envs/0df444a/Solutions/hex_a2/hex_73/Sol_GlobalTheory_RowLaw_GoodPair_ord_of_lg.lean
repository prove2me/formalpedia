-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.ord_of_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:46:20.222594+00:00
-- url     : https://prove2.me/submissions/4ca37e17-c9e4-439f-957f-c5cf4d7d20a1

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
import Theorems.hex_2f.hex_8c.Thm_GlobalTheory_RowLaw_GoodPair_ordGe_scale
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_28.hex_36.Thm_GlobalTheory_RowLaw_AddCurve_lg_const
import Theorems.hex_62.hex_97.Thm_GlobalTheory_RowLaw_CvEnd_lg_const
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_one_of_const
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_subst
import Theorems.hex_f8.hex_76.Thm_GlobalTheory_RowLaw_CvGroup_lg_const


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
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GoodPair
theorem _root_.solution (H : RLaw X V) {τ : Type} {w : τ → ℕ} {m : ℕ} {b : κ → MvPowerSeries τ C}
    (hb : ∀ i, constantCoeff (b i) = 0) (hw : ∀ i, subst b (X.lg i) ∈ ordGe C w m) (i : κ) : b i ∈ ordGe C w m := by
  have hB := hasSubst_of_constantCoeff_zero hb
  have e : b i = subst (fun j => subst b (X.lg j)) (X.ex i) := by
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (lg_const H)) hB, H.exlg, subst_X hB]
  rw [e]
  have := ordGe_subst (w := w) (w' := fun _ : κ => 1 * m)
    (hasSubst_of_constantCoeff_zero fun j => constantCoeff_subst_zero hb (lg_const H j))
    (fun j => by rw [one_mul]; exact hw j) (ordGe_scale (m := m) (ordGe_one_of_const (H.exc i)))
  rwa [one_mul] at this
end GlobalTheory.RowLaw.GoodPair
