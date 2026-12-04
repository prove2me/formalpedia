-- Prove2me | solution 1 for GlobalTheory.ThetaOfArc.Same.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:44:49.992254+00:00
-- url     : https://prove2.me/submissions/c27923d6-c6fd-4d3d-bdde-fda441988a1d

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
import Theorems.hex_1e.hex_d6.Thm_GlobalTheory_ThetaOfArc_sectionOfLineBundleOne_iff_germs_eq
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ThetaOfArc
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit IsLocalRing
variable {X : Scheme.{0}} {L : LB X}
variable {L' : LB X}
namespace GlobalTheory.ThetaOfArc
namespace Same
theorem _root_.solution (h : L = L') {σ : H0 L 1} {θ₁ θ₂ : L'.Sec} (h₁ : Same σ θ₁) (h₂ : Same σ θ₂) : θ₁ = θ₂ := by
  subst h
  obtain ⟨_, a₁, ⟨⟩⟩ := h₁
  obtain ⟨_, a₂, ⟨⟩⟩ := h₂
  have e : θ₁.f = θ₂.f := funext fun k => fn_ext fun y hy =>
    (sectionOfLineBundleOne_iff_germs_eq.1 a₁ y k hy).symm.trans (sectionOfLineBundleOne_iff_germs_eq.1 a₂ y k hy)
  cases θ₁
  cases θ₂
  cases e
  rfl
end Same
end GlobalTheory.ThetaOfArc
