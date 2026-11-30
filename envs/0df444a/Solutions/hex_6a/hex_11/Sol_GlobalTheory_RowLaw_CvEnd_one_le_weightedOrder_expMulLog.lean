-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.one_le_weightedOrder_expMulLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:14:18.497763+00:00
-- url     : https://prove2.me/submissions/73a57a2d-1dd9-4c93-b460-ae0baa396202

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_subst
import Theorems.hex_a6.hex_48.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_one_of_const
import Theorems.hex_62.hex_97.Thm_GlobalTheory_RowLaw_CvEnd_lg_const
import Theorems.hex_6e.hex_5a.Thm_GlobalTheory_RowLaw_CvEnd_lin_const
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_89.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RawChart_sum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.CvEnd
theorem _root_.solution (H : RLaw X V) (M : Matrix κ κ C) {τ : Type} {w : τ → ℕ} {b : κ → MvPowerSeries τ C}
    (hb : ∀ i, constantCoeff (b i) = 0) (hw : ∀ i, b i ∈ ordGe C w 1) (i : κ) :
    endP X M b i ∈ ordGe C w 1 :=
  ordGe_subst (w' := fun _ => 1) (hasSubst_of_constantCoeff_zero (lin_const H M hb))
    (fun _ => Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _
      (ordGe_subst (w' := fun _ => 1) (hasSubst_of_constantCoeff_zero hb) hw (ordGe_one_of_const (lg_const H y))))
    (ordGe_one_of_const (H.exc i))
end GlobalTheory.RowLaw.CvEnd
