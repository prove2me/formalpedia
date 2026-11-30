-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.thetaChar_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:31:14.117583+00:00
-- url     : https://prove2.me/submissions/c7267d94-a1e6-47cf-b648-7021d94c6d14

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HalfTranslate
theorem _root_.solution (a b z : Fin g → ℂ) (k l : Fin g → ℤ) :
    thetaChar τ (a + fun i => (k i : ℂ)) (b + fun i => (l i : ℂ)) z =
      cexp (2 * Real.pi * I * (a ⬝ᵥ fun i => (l i : ℂ))) * thetaChar τ a b z := by
  unfold thetaChar
  rw [← tsum_mul_left, ← (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ => cexp (2 * Real.pi * I * (a ⬝ᵥ fun i => (l i : ℂ))) * _)]
  refine tsum_congr fun n => ?_
  have e : ((fun i => ((n i : ℤ) : ℂ)) + (a + fun i => (k i : ℂ))) = (fun i => (((Equiv.addRight k n) i : ℤ) : ℂ)) + a := by
    funext i
    simp only [Pi.add_apply, Equiv.coe_addRight, Int.cast_add]
    ring
  rw [e, ← Complex.exp_add]
  generalize Equiv.addRight k n = n'
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n' ⬝ᵥ l, ?_⟩
  have e2 : ((n' ⬝ᵥ l : ℤ) : ℂ) = (fun i => (n' i : ℂ)) ⬝ᵥ fun i => (l i : ℂ) := by
    simp [dotProduct]
  rw [e2]
  simp only [dotProduct_add, add_dotProduct]
  ring
end GlobalTheory.HalfTranslate
