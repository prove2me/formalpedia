-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:12:28.130679+00:00
-- url     : https://prove2.me/submissions/ad886e60-5dc2-47f9-aa53-1252eeee701b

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
import Theorems.hex_82.hex_b2.Thm_GlobalTheory_ZJ_TestNorm_exists_frac
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_84.hex_13.Thm_GlobalTheory_InvExt_isOpenImmersion_a
import Theorems.hex_38.hex_ae.Thm_GlobalTheory_ZJ_Core_isOpenImmersion_a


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
variable (τ)
namespace GlobalTheory.ZJ.TestNorm
theorem _root_.solution {b : Sp (OO p) ⟶ C.G.toScheme} {x : Sp (PadicAlgCl p) ⟶ C.A.left} (hb : b ≫ C.GG.hom = y)
    (hx : gPt p ≫ b = x ≫ C.a) : ∃ c q, IsLift τ c q ∧ c ≫ τ.f = b ∧ q ≫ τ.φ = x := by
  have := C.isOpenImmersion_a
  obtain ⟨c, h₁, h₂⟩ := τ.lift b hb
  obtain ⟨r, hr⟩ := exists_frac τ
  have h : IsLift τ c (pullback.lift (gPt p ≫ c) r (by rw [Category.assoc, h₁, hr])) :=
    ⟨h₁, pullback.lift_fst _ _ _⟩
  exact ⟨c, _, h, h₂, (cancel_mono C.a).1 (by rw [h.gen, h₂, hx])⟩
end GlobalTheory.ZJ.TestNorm
