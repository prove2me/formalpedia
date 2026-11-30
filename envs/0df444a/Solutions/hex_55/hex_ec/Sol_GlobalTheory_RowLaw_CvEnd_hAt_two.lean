-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.hAt_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:40:42.599134+00:00
-- url     : https://prove2.me/submissions/6420c28d-0308-4bde-8cd8-7738a2ff0bf2

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_subst
import Theorems.hex_5c.hex_28.Thm_GlobalTheory_RowLaw_CvEnd_taylor
import Theorems.hex_f0.hex_dc.Thm_GlobalTheory_RowLaw_CvEnd_h_ord
import Theorems.hex_2f.hex_7f.Thm_GlobalTheory_RowLaw_CvEnd_hasSubst_pair
import Theorems.hex_ae.hex_74.Thm_GlobalTheory_RowLaw_CvEnd_pair_ord
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
theorem _root_.solution (H : RLaw X V) {τ : Type} {w : τ → ℕ} {a b : κ → MvPowerSeries τ C}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (hw : ∀ i, b i ∈ ordGe C w 1) :
    hAt X a b - ∑ j, b j * subst a (dz j X.h) ∈ ordGe C w 2 := by
  have hP := hasSubst_pair ha hb
  have := ordGe_subst hP (pair_ord a hw) (taylor (h_ord H))
  rw [subst_sub hP, ← coe_substAlgHom hP, map_sum] at this
  convert this using 2
  · rw [coe_substAlgHom hP]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, coe_substAlgHom hP, subst_X hP, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hP]
    congr 1
    congr 1
    funext x
    rw [Function.comp_apply, subst_X hP]
    rfl
end GlobalTheory.RowLaw.CvEnd
