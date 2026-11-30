-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.exists_isHilbertSum_isIrreducible_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:37:22.88995+00:00
-- url     : https://prove2.me/submissions/1f973acd-52e7-4833-9ed5-13c2d0e44564

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_7e.hex_d8.Def_GroundTheory_AutomorphicForms_DiscreteDecomposition
import Theorems.hex_a4.hex_4f.Thm_GroundTheory_Automorphic_RightCosetSpace_isCompactOperator_integrated
import Theorems.hex_af.hex_47.Thm_GroundTheory_Automorphic_UnitaryRep_exists_isHilbertSum_isIrreducible
import Theorems.hex_e2.hex_4c.Thm_GroundTheory_Automorphic_UnitaryRep_finite_setOf_isEquivalent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution :
    ∃ s : Set (Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))),
      ∃ _ : ∀ V : s, CompleteSpace (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))),
      ∃ hinv : ∀ V : s, (rightRegularRep Γ μ).IsInvariant V,
      IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))))
        (fun V => (V : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ μ))).subtypeₗᵢ) ∧
      (∀ V : s, ((rightRegularRep Γ μ).restrict V (hinv V)).IsIrreducible) ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (σ : UnitaryRep G K), σ.IsIrreducible →
          {V : s | ((rightRegularRep Γ μ).restrict V (hinv V)).IsEquivalent σ}.Finite := by
  have hcpt := isCompactOperator_integrated Γ μ
  obtain ⟨s, hcomp, hinv, hsum, hirr⟩ := UnitaryRep.exists_isHilbertSum_isIrreducible hcpt
  exact ⟨s, hcomp, hinv, hsum, hirr, fun σ hσ =>
    UnitaryRep.finite_setOf_isEquivalent hcpt hinv hsum.OrthogonalFamily hσ⟩
end GroundTheory.Automorphic.RightCosetSpace
