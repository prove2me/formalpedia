-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PairPointEvaluation.mulL_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:41:30.553121+00:00
-- url     : https://prove2.me/submissions/53666797-a7ac-41b8-a4c2-4131396cec8b

import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
import Theorems.hex_bc.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_constant_zero_pair_points
import Theorems.hex_2a.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_hom_at
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_0b.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_ev_zero_pt
import Theorems.hex_7d.hex_09.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_germEval_oneStandardPoint_self
import Theorems.hex_49.hex_54.Thm_Formalism_L2_FormalSeriesBounds_OActLog_ev_zero_pt
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_ac.hex_76.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_zero
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PairPointEvaluation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.PairPointEvaluation
theorem _root_.solution (G : FGLaw C dd) {e : Pt C 1 dd} (he0 : ∀ j, constantCoeff (e j) = 0)
    (hhom : comp1 e (addOf G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
      addOf G.F (comp1 e (pt C (n := 2) dd 0)) (comp1 e (pt C (n := 2) dd 1))) (n : ℕ) :
    comp1 (mulL G.F n) e = comp1 e (mulL G.F n) := by
  induction n with
  | zero =>
    funext i
    show ev ![e] (0 : PS C 1 dd) = ev ![(0 : Pt C 1 dd)] (e i)
    rw [MulLFrob.ev_zero_pt, he0 i, map_zero, ev_zero (z0_1 e he0)]
  | succ n ih =>
    have hm0 := FirstUnitSeriesIntegrality.multiplication_constantCoeff_zero G n
    have h1 : comp1 (mulL G.F (n + 1)) e = addOf G.F (comp1 (mulL G.F n) e) e := by
      funext i
      show ev ![e] (ev ![mulL G.F n, pt C dd 0] (G.F i)) = ev ![comp1 (mulL G.F n) e, e] (G.F i)
      rw [ev_ev (constant_zero_pair_points hm0 (z0_pt 0)) (z0_1 e he0)]
      congr 1
      funext k j
      fin_cases k
      · rfl
      · exact ev_X (z0_1 e he0) 0 j
    have h2 : comp1 e (mulL G.F (n + 1)) = addOf G.F (comp1 e (mulL G.F n)) e := by
      show comp1 e (addOf G.F (mulL G.F n) (pt C dd 0)) = _
      rw [hom_at G he0 hhom hm0 (z0_pt 0)]
      congr 1
      funext i
      exact MulLFrob.germEval_oneStandardPoint_self (e i)
    rw [h1, h2, ih]
end Formalism.L2.FormalSeriesBounds.PairPointEvaluation
