-- Prove2me | solution 1 for GlobalTheory.RowVal.cc_hRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:28:35.534564+00:00
-- url     : https://prove2.me/submissions/aaa9c792-e1d2-4cc1-b93b-6b4ab6b341da

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinatesStatement
import Definitions.hex_55.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0Statement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdSubstDisjointVariablesStatement
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdmissibleRowsValueEqRowGaugeStatement
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfActionLinearPartStatement
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEndStatement
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegralStatement
import Definitions.hex_55.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsOrthogonalAdjointProjectorsPlacePairsStatement
import Definitions.hex_f9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairDataStatement
import Definitions.hex_b1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SubstOneVariableUncurryEqSubst
import Theorems.hex_b9.hex_a5.Thm_GlobalTheory_RowVal_cc_ex
import Theorems.hex_7a.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_RawChart_van_expPt
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_c5.hex_11.Thm_GlobalTheory_ActLimit_TendsS_const
import Theorems.hex_31.hex_14.Thm_GlobalTheory_RowLawSquare_cc_h
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_RowVal_cc_subst
import Theorems.hex_b1.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_cc_h
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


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
open GlobalTheory GlobalTheory.RowVal
open MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd) {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)] (p : ∀ o, PairData Y d (I o))
omit [NeZero d]
namespace GlobalTheory.RowVal
theorem _root_.solution (o : Orb) : constantCoeff (Y.raw (p o)).hRow = 0 := by
  unfold RawChart.hRow
  rw [constantCoeff_smul, cc_subst (fun s : Fin 2 × Fin dd => ((Y.raw (p o)).van_expPt (cc_ex Y) s.1 s.2).const)]
  show _ • constantCoeff Y.h = 0
  rw [ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab.cc_h Y.gauge, smul_zero]
end GlobalTheory.RowVal
