-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.frame_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:37:30.062914+00:00
-- url     : https://prove2.me/submissions/5615e79a-cacc-4ff4-b828-797c8f8f68ee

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
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_11.hex_47.Thm_GlobalTheory_ThetaTangent_dense_ne_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open FrameValue
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.HalfTranslate
theorem _root_.solution {s : L.Sec} {θ e : (Fin g → ℂ) → ℂ} (hθ : Differentiable ℂ θ) (h0 : θ ≠ 0) (he : Continuous e)
    (hs : u.IsFn s θ) {l : Fin g → ℂ} (hl : l ∈ u.Λ) (h : ∀ z, θ (z + l) = e z * θ z) (i : L.ι) (z : Fin g → ℂ)
    (hz : ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i) : u.fr i z = e z * u.fr i (z + l) := by
  have hper : ∀ z, u.ex (z + l) = u.ex z := fun z => CubeValues.ex_add_period u z l hl
  have ho := (u.hol (L.U i) 0).1
  have hc := (u.fr_hol i).continuousOn
  refine Set.EqOn.of_subset_closure (s := {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i} ∩ {z | θ z ≠ 0})
    (t := {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i}) (f := u.fr i) (g := fun z => e z * u.fr i (z + l)) ?_ hc ?_
    Set.inter_subset_left ((ThetaTangent.dense_ne_zero hθ h0).open_subset_closure_inter ho) hz
  · rintro w ⟨hw, hw0⟩
    have h1 := hs i w hw
    have h2 := hs i (w + l) (by rw [hper]; exact hw)
    rw [hper, h1, h] at h2
    apply mul_left_cancel₀ hw0
    rw [h2]
    ring
  · exact he.continuousOn.mul (hc.comp (continuous_add_const l).continuousOn
      (fun w hw => by rw [Set.mem_setOf_eq, hper]; exact hw))
end GlobalTheory.HalfTranslate
