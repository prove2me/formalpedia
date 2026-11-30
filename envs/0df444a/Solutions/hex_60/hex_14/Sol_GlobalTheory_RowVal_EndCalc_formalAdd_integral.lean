-- Prove2me | solution 1 for GlobalTheory.RowVal.EndCalc.formalAdd_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:13:45.622131+00:00
-- url     : https://prove2.me/submissions/5bf52538-0fb6-4ed5-aabc-0d2b2db49187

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
import Theorems.hex_f3.hex_bc.Thm_GlobalTheory_RowVal_EndCalc_subst_addP
import Theorems.hex_d1.hex_90.Thm_GlobalTheory_RowVal_EndCalc_gp_cc
import Theorems.hex_f5.hex_39.Thm_GlobalTheory_RowVal_EndCalc_subst_gp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst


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
namespace GlobalTheory.RowVal.EndCalc
theorem _root_.solution (H : RLaw X V) {τ : Type} {P : Fin 2 → κ → MvPowerSeries τ C}
    (hP : ∀ j s, constantCoeff (P j s) = 0) (hI : ∀ j s, IntS V (P j s)) (i : κ) :
    IntS V (addP X (P 0) (P 1) i) := by
  have h := intS_subst (a := fun p : Fin 2 × κ => P p.1 p.2) (fun p => hP p.1 p.2) (fun p => hI p.1 p.2) (H.addInt i)
  rwa [subst_addP H (gp_cc 0) (gp_cc 1) (fun p => hP p.1 p.2), subst_gp hP, subst_gp hP] at h
end GlobalTheory.RowVal.EndCalc
