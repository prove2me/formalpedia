-- Prove2me | solution 1 for GlobalTheory.ProjModelDim.IsHolFamily.der_constFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:34:31.75237+00:00
-- url     : https://prove2.me/submissions/b0aef7fc-5216-4c34-b5a8-b1808f8430c0

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_57.hex_90.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
namespace GlobalTheory.ProjModelDim
section Deriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}
private theorem valAt'_constFn_of_section {Y : Scheme.{0}} (x : Sp ℂ ⟶ Y) (p : Y ⟶ Sp ℂ) (U : Y.Opens) (a : ℂ)
    (hx : ⊤ ≤ x ⁻¹ᵁ U) (hp : x ≫ p = 𝟙 _) : valAt' x U (constFn p U a) = a := by
  unfold valAt'
  rw [dif_pos hx]
  unfold valAt constFn
  have key : p.appLE ⊤ U (fun _ _ => trivial) ≫ x.appLE U ⊤ hx = (x ≫ p).appLE ⊤ ⊤ (by simp) := by
    exact Scheme.Hom.appLE_comp_appLE x p _ _ _ _ _
  have e := congrArg (fun φ => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
    (φ.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a))) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  rw [e]
  have gen : ∀ (q : Sp ℂ ⟶ Sp ℂ) (hq : q = 𝟙 _) (e' : ⊤ ≤ q ⁻¹ᵁ ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom ((q.appLE ⊤ ⊤ e').hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a)) = a := by
    rintro q rfl e'
    have hid : Scheme.Hom.appLE (𝟙 (Sp ℂ)) ⊤ ⊤ e' = 𝟙 _ := by
      simp [Scheme.Hom.appLE]
      exact (Sp ℂ).presheaf.map_id _
    rw [hid]
    simp
  exact gen _ hp _
end Deriv
end GlobalTheory.ProjModelDim
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ProjModelDim
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}
namespace GlobalTheory.ProjModelDim
namespace IsHolFamily
theorem _root_.solution (h : IsHolFamily ex) {U : X.Opens} {z : E} (hz : ⊤ ≤ ex z ⁻¹ᵁ U) (ξ : E)
    (p : X ⟶ Sp ℂ) (hp : ∀ w, ex w ≫ p = 𝟙 _) (a : ℂ) : h.der hz ξ (constFn p U a) = 0 := by
  rw [h.der_apply]
  have hev : (fun w => valAt' (ex w) U (constFn p U a)) =ᶠ[𝓝 z] fun _ => a := by
    filter_upwards [h.eventually hz] with w hw
    exact valAt'_constFn_of_section (ex w) p U a hw (hp w)
  rw [hev.fderiv_eq]
  simp
end IsHolFamily
end GlobalTheory.ProjModelDim
