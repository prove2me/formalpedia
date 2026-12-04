-- Prove2me | solution 1 for GlobalTheory.ConstThetaSections.val_eq_stU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:49:46.572229+00:00
-- url     : https://prove2.me/submissions/15965a7e-686e-417e-890b-7c06a14707da

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_26.hex_50.Thm_GlobalTheory_FrameValue_frameProd_ne_zero
import Theorems.hex_5b.hex_88.Thm_GlobalTheory_FrameValue_le_wchart_chartAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
namespace GlobalTheory.ConstThetaSections
theorem _root_.solution {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} {u : HolUnif A L g} (hL : L.IsLB)
    {Y : Scheme.{0}} {K : Type} [Fintype K] {φ : K → (Y ⟶ A.left)} {ε : K → ℤ} (t : LB.Gen (LB.LinComb L φ ε))
    {y : Sp ℂ ⟶ Y} {z : K → Fin g → ℂ} (hz : IsLift u φ y z) {c : ℂˣ} (hc : genVal u hL t y z = c) :
    val t y pt (chartAt hL) = stU (c * ∏ k, frU u hL (z k) ^ ε k) := by
  have h := le_wchart_chartAt hL φ y
  refine Units.ext (((gs_unit y pt _ (h trivial) _).symm.trans (gs_eq_toStalk _ _ h _)).trans
    (congrArg toStalk ?_))
  refine ((div_eq_iff (frameProd_ne_zero hz ε h)).1 hc).trans ?_
  have := map_prod (Units.coeHom ℂ) (fun k => frU u hL (z k) ^ ε k) Finset.univ
  simp only [map_zpow, Units.coeHom_apply] at this
  rw [Units.val_mul, this]
  simp only [frameProd, hz _]
  rfl
end GlobalTheory.ConstThetaSections
