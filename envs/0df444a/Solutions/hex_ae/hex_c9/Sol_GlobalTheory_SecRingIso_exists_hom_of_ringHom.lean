-- Prove2me | solution 1 for GlobalTheory.SecRingIso.exists_hom_of_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:37.838096+00:00
-- url     : https://prove2.me/submissions/6bf40e10-d218-4ad6-9e8c-cd29563c652d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_fc.hex_bd.Thm_GlobalTheory_SecRingIso_gs_comp_fromSpec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SecRingIso
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (W : X'.Opens) (ρ : Γ(X, U) →+* Γ(X', W)) :
    ∃ φ : W.toScheme ⟶ X, (∀ z, φ z ∈ U) ∧ ∀ (f : Γ(X, U)) z, gs φ z U f = gs W.ι z W (ρ f) := by
  refine ⟨(W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ hU.fromSpec,
    fun z => hU.range_fromSpec.le ⟨_, rfl⟩, fun f z => (gs_comp_fromSpec hU _ z f).trans ?_⟩
  have e : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)).appTop =
      CommRingCat.ofHom ρ ≫ W.topIso.inv := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  refine (congrArg (gs (𝟙 _) z ⊤) (congrArg (fun q => q.hom f) e)).trans ?_
  have e₂ := gs_appLE W.ι W ⊤ (fun x _ => x.2) (𝟙 _) z trivial (ρ f)
  rw [Category.id_comp] at e₂
  refine Eq.trans ?_ e₂
  exact congrArg (gs (𝟙 _) z ⊤) (congrArg (fun q => q.hom (ρ f)) (W.ι_appLE W ⊤ (fun x _ => x.2))).symm
end GlobalTheory.SecRingIso
