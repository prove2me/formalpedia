-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.isRelevant_graphIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:45.504134+00:00
-- url     : https://prove2.me/submissions/fa4964a2-fb12-4ea3-bda7-7b1e496b6541

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_cd.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_imageZ_graphIdeal
import Theorems.hex_a1.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphMap_X_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsRelevant P) [P.IsPrime]
    {g : (Σ k, ι₂ k) → MRing ι} (hne : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) :
    IsRelevant (graphIdeal P g) := by
  rintro (k | k)
  · obtain ⟨i, hi⟩ := hP k
    refine ⟨i, fun h => hi ?_⟩
    have h' : (X ⟨k, i⟩ : MRing ι) ∈ imageZ inlV (graphIdeal P g) := by
      rw [imageZ, Ideal.mem_comap]
      change rename inlV (X ⟨k, i⟩) ∈ graphIdeal P g
      rw [rename_X]
      exact h
    rwa [imageZ_graphIdeal] at h'
  · obtain ⟨j, hj⟩ := hne k
    refine ⟨j, fun h => hj ?_⟩
    rw [graphIdeal, RingHom.mem_ker, graphMap_X_inr, mul_eq_zero, map_eq_zero_iff C (C_injective _ _),
      Ideal.Quotient.eq_zero_iff_mem] at h
    exact h.resolve_right (X_ne_zero k)
end GlobalTheory.CompanionTheory.Ar.Giv
