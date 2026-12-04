-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.DualFibre.exists_affine_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:37.072125+00:00
-- url     : https://prove2.me/submissions/fabff53c-1b79-46ce-97f1-56313e00b5c2

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinates
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique
import Theorems.hex_72.hex_20.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_exists_complex_point
import Theorems.hex_73.hex_91.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_comp_tr
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DualFibre
variable {A : Over (Sp ℂ)} [GrpObj A]
namespace GlobalTheory.CompanionTheory.Ggeo.DualFibre
theorem _root_.solution [PreirreducibleSpace A.left] [LocallyOfFiniteType A.hom]
    (hcomm : ∀ x y : 𝟙_ (Over (Sp ℂ)) ⟶ A, x * y = y * x) (a : 𝟙_ (Over (Sp ℂ)) ⟶ A) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ ⊤ ≤ (1 : 𝟙_ (Over (Sp ℂ)) ⟶ A).left ⁻¹ᵁ U ∧ ⊤ ≤ a.left ⁻¹ᵁ U := by
  obtain ⟨_, ⟨W, hW, rfl⟩, h0, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((1 : 𝟙_ (Over (Sp ℂ)) ⟶ A).left (default : PrimeSpectrum ℂ))) isOpen_univ
  have h1 : ⊤ ≤ (1 : 𝟙_ (Over (Sp ℂ)) ⟶ A).left ⁻¹ᵁ W := (GlobalTheory.top_le_preimage_iff_mem _ _).2 h0
  have h2 : ⊤ ≤ (a⁻¹).left ⁻¹ᵁ ((tr a).left ⁻¹ᵁ W) := by
    rw [← GlobalTheory.top_le_preimage_comp, ← Over.comp_left, comp_tr, mul_inv_cancel]
    exact h1
  obtain ⟨b, hb⟩ := exists_complex_point A (W ⊓ (tr a).left ⁻¹ᵁ W)
    (nonempty_preirreducible_inter W.isOpen ((tr a).left ⁻¹ᵁ W).isOpen ⟨_, h0⟩
      ⟨_, h2 (Set.mem_univ (default : PrimeSpectrum ℂ))⟩)
  obtain ⟨hb1, hb2⟩ := (GlobalTheory.top_le_preimage_inf _ _ _).1 hb
  refine ⟨(tr b).left ⁻¹ᵁ W, hW.preimage_of_isIso _, ?_, ?_⟩
  · rw [← GlobalTheory.top_le_preimage_comp, ← Over.comp_left, comp_tr, _root_.mul_one]
    exact hb1
  · rw [← GlobalTheory.top_le_preimage_comp, ← Over.comp_left, comp_tr, hcomm, ← comp_tr, Over.comp_left,
      GlobalTheory.top_le_preimage_comp]
    exact hb2
end GlobalTheory.CompanionTheory.Ggeo.DualFibre
