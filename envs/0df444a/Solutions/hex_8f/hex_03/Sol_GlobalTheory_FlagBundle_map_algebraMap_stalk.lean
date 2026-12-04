-- Prove2me | solution 1 for GlobalTheory.FlagBundle.map_algebraMap_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:15:21.883532+00:00
-- url     : https://prove2.me/submissions/1079237f-586d-42ab-acd1-73dea3b1c73e

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_56.hex_97.Thm_GlobalTheory_ZH_RatModel_IsHom_valF_app
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
variable (Y : GlobalTheory.ProjVar.Var F)
variable {Y}
namespace GlobalTheory.FlagBundle
theorem _root_.solution {B : GlobalTheory.ProjVar.Var F} {φ : B.Fn →ₐ[F] Y.Fn} {f : Y.X ⟶ B.X}
    (h : (ratOf B).IsHom (ratOf Y) φ f) (y : Y.X) (a : B.X.presheaf.stalk (f y)) :
    φ (algebraMap _ B.X.functionField a) = algebraMap _ Y.X.functionField ((f.stalkMap y).hom a) := by
  obtain ⟨U, hy, a, rfl⟩ := B.X.presheaf.germ_exist a
  rw [algebraMap_germ hy, ← valF_fromSpecStalk (gen_mem hy) a, Scheme.Hom.germ_stalkMap_apply,
    algebraMap_germ (U := f ⁻¹ᵁ U) hy, ← valF_fromSpecStalk (gen_mem (U := f ⁻¹ᵁ U) hy)]
  exact (h.valF_app ⟨_, hy⟩ a).symm
end GlobalTheory.FlagBundle
