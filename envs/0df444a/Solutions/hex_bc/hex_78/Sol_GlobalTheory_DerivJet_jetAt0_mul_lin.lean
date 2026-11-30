-- Prove2me | solution 1 for GlobalTheory.DerivJet.jetAt0_mul_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:25:03.232071+00:00
-- url     : https://prove2.me/submissions/fb78c9ef-e6b7-4909-b67a-2bdeea0d0772

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_MinorShiftJet_jetAt0_C_mul
import Theorems.hex_07.hex_59.Thm_GlobalTheory_MinorShiftJet_jetAt0_mul_X
import Theorems.hex_25.hex_44.Thm_GlobalTheory_MinorShiftJet_jetAt0_sum_left
import Theorems.hex_19.hex_bd.Thm_GlobalTheory_MinorShiftJet_jetAt0_sum_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.DerivJet
variable {C : Type} [Field C] {W : Type} [Fintype W]
namespace GlobalTheory.DerivJet
theorem _root_.solution (c : W → C) (Q : MvPolynomial W C) (G : MvPowerSeries W C) :
    jetAt0 (Q * ∑ w, MvPolynomial.C (c w) * MvPolynomial.X w) G =
      jetAt0 Q (∑ w, c w • MvPowerSeries.pderiv C w G) := by
  rw [Finset.mul_sum, GlobalTheory.MinorShiftJet.jetAt0_sum_left, GlobalTheory.MinorShiftJet.jetAt0_sum_smul_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_left_comm, GlobalTheory.MinorShiftJet.jetAt0_C_mul, GlobalTheory.MinorShiftJet.jetAt0_mul_X]
end GlobalTheory.DerivJet
