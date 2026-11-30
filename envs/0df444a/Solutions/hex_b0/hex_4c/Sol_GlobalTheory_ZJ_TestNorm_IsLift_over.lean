-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.IsLift.over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:51.092224+00:00
-- url     : https://prove2.me/submissions/d6bad569-98d7-4eed-8add-b90fa2965860

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {C : Core} {T : C.Theta} {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y)
variable {τ} {c c' : Sp (OO p) ⟶ τ.H.left} {q q' : Sp (PadicAlgCl p) ⟶ pullback τ.H.hom (Out.jK τ.V)}
namespace GlobalTheory.ZJ.TestNorm
namespace IsLift
theorem _root_.solution (h : IsLift τ c q) : (c ≫ τ.f) ≫ C.GG.hom = y := by
  rw [Category.assoc, τ.f_over, ← Category.assoc, h.1, τ.fac]
end IsLift
end GlobalTheory.ZJ.TestNorm
