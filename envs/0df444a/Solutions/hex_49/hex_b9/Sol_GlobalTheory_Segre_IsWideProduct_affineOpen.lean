-- Prove2me | solution 1 for GlobalTheory.Segre.IsWideProduct.affineOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:50:07.04689+00:00
-- url     : https://prove2.me/submissions/55c49377-6668-416e-a562-51c6ac9a3d93

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
    (h₃ : ∀ y : Y, s y ∈ V → (∀ i, pr i y ∈ W i) → y ∈ W') (hV : IsAffineOpen V)
    (hA : ∀ i, IsAffineOpen (W i)) :
    IsAffineOpen W' ∧ ∀ A : Subring Γ(Y, W'), (∀ a, (s.appLE V W' h₁).hom a ∈ A) →
      (∀ i a, ((pr i).appLE (W i) W' (h₂ i)).hom a ∈ A) → A = ⊤ := by
  have : IsAffine V := hV
  obtain ⟨k₁, k₂⟩ := (h.resLE V W W' hW h₁ h₂ h₃).affine hA
  refine ⟨k₁, fun A hs hp => ?_⟩
  have key : ∀ {X : Scheme.{0}} (f : Y ⟶ X) (O : X.Opens) (e : W' ≤ f ⁻¹ᵁ O) a,
      W'.topIso.hom.hom ((f.resLE O W' e).appTop.hom a) = (f.appLE O W' e).hom (O.topIso.hom.hom a) := by
    intro X f O e a
    have := congrArg (fun q => q.hom a) (arrowResLEAppIso f O W' e).hom.w
    exact this.symm
  have := k₂ (A.comap W'.topIso.hom.hom) (fun a => by rw [Subring.mem_comap, key]; exact hs _)
    (fun i a => by rw [Subring.mem_comap, key]; exact hp _ _)
  rw [eq_top_iff]
  intro a _
  have h4 : W'.topIso.inv.hom a ∈ A.comap W'.topIso.hom.hom := by rw [this]; trivial
  rw [Subring.mem_comap] at h4
  rwa [show W'.topIso.hom.hom (W'.topIso.inv.hom a) = a from Iso.inv_hom_id_apply W'.topIso a] at h4
end IsWideProduct
end GlobalTheory.Segre
