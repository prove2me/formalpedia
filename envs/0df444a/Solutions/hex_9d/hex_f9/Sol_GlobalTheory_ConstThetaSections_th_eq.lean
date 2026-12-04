-- Prove2me | solution 1 for GlobalTheory.ConstThetaSections.th_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:59:54.974201+00:00
-- url     : https://prove2.me/submissions/c98c6cd7-2943-4055-b423-8b39569187c8

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_ConstThetaSections_val_eq_stU
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_FrameValue_genVal_cube_of_face
import Theorems.hex_02.hex_77.Thm_GlobalTheory_FrameValue_isLift_cube
import Theorems.hex_cc.hex_90.Thm_GlobalTheory_FrameValue_prod_thK
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_FrameValue_sum_three
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
open FrameValue TwistedTheta ConstFam SymmetricSemicharacter CubeValues ReciprocityTheory.ChartRestriction.G.DVR
variable {D : Out.DegPre ℂ} {g : ℕ} {u : HolUnif D.P.A D.P.L g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.ConstThetaSections
theorem _root_.solution (h : u.IsAH Hm χ) (a b c : Fin g → ℂ) :
    th D (T := 𝟙_ (Over (Sp ℂ))) pt (chartAt D.P.isLB) (u.ex a) (u.ex b) (u.ex c) =
      stU (frU u D.P.isLB (a + b + c) * (frU u D.P.isLB (a + b))⁻¹ * (frU u D.P.isLB (a + c))⁻¹ *
        (frU u D.P.isLB (b + c))⁻¹ * frU u D.P.isLB a * frU u D.P.isLB b * frU u D.P.isLB c * (frU u D.P.isLB 0)⁻¹) := by
  refine (val_eq_stU D.P.isLB D.cub.t (isLift_cube u ![a, b, c]) (c := 1)
    (genVal_cube_of_face D.P.isLB h D.cub.t D.cub.isGen (D.cub.face 0) ![a, b, c])).trans (congrArg stU ?_)
  refine (_root_.one_mul _).trans ((prod_thK fun I => frU u D.P.isLB (∑ k ∈ I, ![a, b, c] k)).trans ?_)
  simp only [sum_three, Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val]
end GlobalTheory.ConstThetaSections
