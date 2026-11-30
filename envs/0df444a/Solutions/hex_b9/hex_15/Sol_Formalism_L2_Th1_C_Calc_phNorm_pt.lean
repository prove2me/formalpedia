-- Prove2me | solution 1 for Formalism.L2.Th1.C.Calc.phNorm_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T01:22:20.910048+00:00
-- url     : https://prove2.me/submissions/639e9814-df37-4f4b-b57d-8c933822720d

import Definitions.hex_4d.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IsotropicVanish
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_f1.hex_f5.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ArithmeticFrobeniusAction
import Mathlib
import Definitions.hex_79.hex_62.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HyperbolicPlaneSplit
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_1c.hex_87.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FinsuppZmodOneEqSingle
import Definitions.hex_3e.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BimultiplicativeDivisibleTorsion
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_2b.hex_ee.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_UnitaryInverseIdentity
import Theorems.hex_e4.hex_39.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_mulBy
import Theorems.hex_30.hex_25.Thm_Formalism_L2_Th1_C_Pts_fmul_eq_subst_mulBy
import Theorems.hex_7f.hex_4d.Thm_Formalism_L2_Th1_C_Pts_hasSubst
import Theorems.hex_1e.hex_3f.Thm_Formalism_L2_Th1_C_Pts_subst_subst
import Theorems.hex_02.hex_63.Thm_Formalism_L2_Th1_C_lGSubst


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Formalism.L2.Th1.C.Calc
open Pts
variable {K : Type} [Field K] [CharZero K] {R : Subring K} {σ : Type}
namespace Formalism.L2.Th1.C.Calc
theorem _root_.solution {l linv ph : PowerSeries K} (h : IsLogPair l linv) {a b : K}
    (hN : PhNormAt R l linv ph a b) {x : MvPowerSeries σ K} (hx : IsPt R x) :
    Cong R (PowerSeries.subst (fmul l linv a x) ph) ((a * b) • PowerSeries.subst x ph) := by
  have := lGSubst K R _ hN σ x hx
  rw [PowerSeries.subst_sub (hasSubst hx.1), PowerSeries.subst_smul (hasSubst hx.1),
    subst_subst (constantCoeff_mulBy h a) hx.1, ← fmul_eq_subst_mulBy h a hx.1] at this
  exact this
end Formalism.L2.Th1.C.Calc
