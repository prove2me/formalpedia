-- Prove2me | solution 1 for GlobalTheory.UnifPreCompare.Carries.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:21.370599+00:00
-- url     : https://prove2.me/submissions/da511ba1-7858-48cd-89c8-65b891974643

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_SeparatedSymmetricModel
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_73.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LiftThreeOverMapComp
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifPreCompare
variable {X₁ X₂ Y Y₁ Y₂ T : Scheme.{0}} {L : LB X₁} {M : LB X₂} {a : Y ⟶ X₁} {b : Y ⟶ X₂}
  {K : Type} [Fintype K]
variable {w : LB.Iso (L.pull a) (M.pull b)} {ψ : K → (T ⟶ Y)} {ε : K → ℤ}
  {φ₁ : K → (Y₁ ⟶ X₁)} {s : LB.Gen (LB.LinComb L φ₁ ε)} {f₁ : T ⟶ Y₁}
  {φ₂ : K → (Y₂ ⟶ X₂)} {t : LB.Gen (LB.LinComb M φ₂ ε)} {f₂ : T ⟶ Y₂}
namespace GlobalTheory.UnifPreCompare
namespace Carries
theorem _root_.solution (H : Carries w ψ ε s f₁ t f₂) {T' : Scheme.{0}} (h : T' ⟶ T) {ψ' : K → (T' ⟶ Y)}
    {g₁ : T' ⟶ Y₁} {g₂ : T' ⟶ Y₂} (e : ∀ k, ψ' k = h ≫ ψ k) (e₁ : g₁ = h ≫ f₁) (e₂ : g₂ = h ≫ f₂) :
    Carries w ψ' ε s g₁ t g₂ := by
  obtain rfl : ψ' = fun k => h ≫ ψ k := funext e
  subst e₁ e₂
  intro Z r z p q hp hq
  simpa only [Category.assoc] using H Z (r ≫ h) z p q hp hq
end Carries
end GlobalTheory.UnifPreCompare
