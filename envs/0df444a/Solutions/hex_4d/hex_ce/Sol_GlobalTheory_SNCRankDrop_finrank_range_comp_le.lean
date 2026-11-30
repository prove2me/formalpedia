-- Prove2me | solution 1 for GlobalTheory.SNCRankDrop.finrank_range_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:34.774979+00:00
-- url     : https://prove2.me/submissions/18cd1a6c-ec38-4fe6-832c-fadba25b6f48

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCRankDrop
open Filter Topology
namespace GlobalTheory.SNCRankDrop
theorem _root_.solution {E E' F G : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup F]
    [AddCommGroup G] [Module ℂ E] [Module ℂ E'] [Module ℂ F] [Module ℂ G] [Module.Finite ℂ F]
    (T : F →ₗ[ℂ] G) (D : E' →ₗ[ℂ] F) (I : E →ₗ[ℂ] E') (K : Submodule ℂ E')
    (hK : ∀ x, I x ∈ K) :
    Module.finrank ℂ (LinearMap.range (T ∘ₗ D ∘ₗ I)) ≤
      Module.finrank ℂ (LinearMap.range (D ∘ₗ K.subtype)) := by
  rw [LinearMap.range_comp (D ∘ₗ I) T]
  refine (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨I x, hK x⟩, rfl⟩
end GlobalTheory.SNCRankDrop
