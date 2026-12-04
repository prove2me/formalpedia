-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.IsPushGen.exists_mem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:53.430003+00:00
-- url     : https://prove2.me/submissions/2e49e62c-160a-4c3e-95fa-4c5dcbfd8f98

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_ThetaUnit_mem_basicOpen_iff_gs
import Theorems.hex_1a.hex_22.Thm_GlobalTheory_ThetaUnit_res_mem_secOn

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.ThetaUnit
namespace IsPushGen
theorem _root_.solution {G : Over X} {L : LB G.left} (hP : PushInvertible G L) {V : X.Opens}
    {θ : ∀ i, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.U i)} (h : IsPushGen G L V θ) {x : X} (hx : x ∈ V) :
    ∃ (g : G.left) (i : L.ι), G.hom g = x ∧ g ∈ G.left.basicOpen (θ i) := by
  obtain ⟨V₀, hV₀, θ₀, hθ₀, -, nz⟩ := hP x
  obtain ⟨g, i, rfl, hb⟩ := nz x hV₀
  obtain ⟨a, ha, -⟩ := h.2 (V ⊓ V₀) inf_le_left _ (res_mem_secOn (G.hom.preimage_mono inf_le_right) hθ₀)
  have h₀ : g ∈ G.hom ⁻¹ᵁ V₀ ⊓ L.U i := G.left.basicOpen_le _ hb
  have hm : (𝟙 G.left : _ ⟶ _) g ∈ G.hom ⁻¹ᵁ (V ⊓ V₀) ⊓ L.U i := ⟨⟨hx, hV₀⟩, h₀.2⟩
  have e := congrArg (gs (𝟙 _) g _) (ha i)
  rw [gs_res _ g _ hm, gs_mul _ g _ hm, gs_res _ g _ hm] at e
  exact ⟨g, i, rfl, (mem_basicOpen_iff_gs _ (show g ∈ G.hom ⁻¹ᵁ V ⊓ L.U i from ⟨hx, h₀.2⟩)).2
    (isUnit_of_mul_isUnit_right (e ▸ (mem_basicOpen_iff_gs _ h₀).1 hb))⟩
end IsPushGen
end GlobalTheory.ThetaUnit
