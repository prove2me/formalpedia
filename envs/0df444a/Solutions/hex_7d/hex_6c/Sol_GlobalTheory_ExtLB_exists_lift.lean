-- Prove2me | solution 1 for GlobalTheory.ExtLB.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:05:07.169499+00:00
-- url     : https://prove2.me/submissions/70820bbc-c4b5-4a70-8860-99cc7dae559b

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.ExtLB
theorem _root_.solution (g : A →+* B) (hg : Function.Injective g) (x : Sp B ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ x ⁻¹ᵁ U) (hr : ∀ a, ∃ r, g r = ev x U h a) : ∃ χ : Sp A ⟶ X, spMap g ≫ χ = x := by
  let e : A ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun a b hab => hg (congrArg Subtype.val hab), g.rangeRestrict_surjective⟩
  let ρ : Γ(X, U) →+* A := e.symm.toRingHom.comp ((ev x U h).codRestrict g.range hr)
  have hρ : g.comp ρ = ev x U h := RingHom.ext fun a =>
    congrArg Subtype.val (e.apply_symm_apply ((ev x U h).codRestrict g.range hr a))
  refine ⟨Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec, ?_⟩
  have e₁ := IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e₁
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ, ev, CommRingCat.ofHom_hom, Spec.map_comp,
    Category.assoc, e₁, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
end GlobalTheory.ExtLB
