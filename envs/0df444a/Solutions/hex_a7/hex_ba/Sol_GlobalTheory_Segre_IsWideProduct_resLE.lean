-- Prove2me | solution 1 for GlobalTheory.Segre.IsWideProduct.resLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:13:01.630965+00:00
-- url     : https://prove2.me/submissions/eabf2333-078a-42c3-8c85-a16cdea8b4af

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {B Y : Scheme.{0}} {j : ℕ} {D : Fin j → Scheme.{0}} {s : Y ⟶ B}
    {d : ∀ i, D i ⟶ B} {pr : ∀ i, Y ⟶ D i}
namespace GlobalTheory.Segre
namespace IsWideProduct
theorem _root_.solution (h : IsWideProduct s d pr) (V : B.Opens) (W : ∀ i, (D i).Opens)
    (W' : Y.Opens) (hW : ∀ i, W i ≤ d i ⁻¹ᵁ V) (h₁ : W' ≤ s ⁻¹ᵁ V) (h₂ : ∀ i, W' ≤ pr i ⁻¹ᵁ W i)
    (h₃ : ∀ y : Y, s y ∈ V → (∀ i, pr i y ∈ W i) → y ∈ W') :
    IsWideProduct (s.resLE V W' h₁) (fun i => (d i).resLE V (W i) (hW i))
      (fun i => (pr i).resLE (W i) W' (h₂ i)) := by
  refine ⟨fun i => ?_, fun Z z f hf => ?_⟩
  · rw [← cancel_mono V.ι]; simp [h.1 i]
  obtain ⟨g, ⟨hg₁, hg₂⟩, hu⟩ := h.2 Z (z ≫ V.ι) (fun i => f i ≫ (W i).ι) (fun i => by
    rw [← hf i]; simp)
  have hr : Set.range g ⊆ Set.range W'.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine h₃ _ ?_ fun i => ?_
    · exact (congrArg (fun q => q y ∈ V) hg₁).mpr (z y).2
    · exact (congrArg (fun q => q y ∈ W i) (hg₂ i)).mpr (f i y).2
  refine ⟨IsOpenImmersion.lift W'.ι g hr, ⟨?_, fun i => ?_⟩, fun g' hg' => ?_⟩
  · rw [← cancel_mono V.ι]; simp [hg₁]
  · rw [← cancel_mono (W i).ι]; simp [hg₂]
  · rw [← cancel_mono W'.ι, IsOpenImmersion.lift_fac]
    refine hu _ ⟨?_, fun i => ?_⟩
    · rw [← hg'.1]; simp
    · rw [← hg'.2 i]; simp
end IsWideProduct
end GlobalTheory.Segre
