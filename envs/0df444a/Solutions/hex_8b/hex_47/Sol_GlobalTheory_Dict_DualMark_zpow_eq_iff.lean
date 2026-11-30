-- Prove2me | solution 1 for GlobalTheory.Dict.DualMark.zpow_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:54:03.039899+00:00
-- url     : https://prove2.me/submissions/6fad3fe8-68e1-48df-b8e2-2de9459e2014

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
namespace GlobalTheory.Dict.DualMark
theorem _root_.solution {m k : ℕ} (hm : m ≠ 0) (a b : ℤ) :
    cexp (2 * Real.pi * I * (k / m)) ^ a = cexp (-(2 * Real.pi * I * (((m : ℚ)⁻¹ * b : ℚ) : ℂ))) ↔
      (m : ℤ) ∣ k * a + b := by
  have hp := Complex.isPrimitiveRoot_exp m hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [← hp.zpow_eq_one_iff_dvd, ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.exp_neg,
    ← mul_eq_one_iff_eq_inv₀ (Complex.exp_ne_zero _), ← Complex.exp_add]
  congr! 2
  push_cast
  field_simp
end GlobalTheory.Dict.DualMark
