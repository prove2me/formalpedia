-- Prove2me | solution 1 for GlobalTheory.WeightZeroValue.poly_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:47.536913+00:00
-- url     : https://prove2.me/submissions/0e09f886-cd87-4599-a0f9-b7216e494125

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPoint
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_NonDominant_poly_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.WeightZeroValue
open GlobalTheory.Frames GlobalTheory.NonDominant Polynomial
namespace GlobalTheory.WeightZeroValue
theorem _root_.solution (P Q : ℂ[X]) (h : ∀ c : ℂ, c ≠ 0 → P.eval c = Q.eval c⁻¹) (s : ℂ) : P.eval s = P.eval 0 := by
  have h0 : P - C (Q.coeff 0) = 0 := by
    refine poly_eq_zero _ Q.divX 1 one_pos 1 fun c hc => ?_
    have e := congrArg (eval c⁻¹) (Polynomial.X_mul_divX_add Q)
    rw [eval_add, eval_mul, eval_X, eval_C] at e
    rw [eval_sub, eval_C, h c hc, ← e]
    field_simp
    ring
  rw [sub_eq_zero.1 h0, eval_C, eval_C]
end GlobalTheory.WeightZeroValue
