-- Prove2me | solution 1 for GlobalTheory.FlagBundle.val_ratOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:14:44.176566+00:00
-- url     : https://prove2.me/submissions/22fb2677-7c0f-4a43-a132-27aa4515931a

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem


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
theorem _root_.solution {y : Y.X} {K : Type} [Field K] (ψ : Y.X.presheaf.stalk y →+* K) (a : Y.X.presheaf.stalk y) :
    (ratOf Y).val (spMap ψ ≫ Y.X.fromSpecStalk y) (algebraMap _ Y.X.functionField a) = ψ a := by
  obtain ⟨U, hy, a, rfl⟩ := Y.X.presheaf.germ_exist a
  rw [algebraMap_germ hy, ← valF_fromSpecStalk (gen_mem hy) a, ← valR_spMap_fromSpecStalk ψ hy a]
  refine RatModel.val_valF (M := ratOf Y) ?_ a
  rintro _ ⟨w, rfl⟩
  have : Y.X.fromSpecStalk y (spMap ψ w) ∈ Set.range (Y.X.fromSpecStalk y) := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at this
  exact Specializes.mem_open this U.isOpen hy
end GlobalTheory.FlagBundle
