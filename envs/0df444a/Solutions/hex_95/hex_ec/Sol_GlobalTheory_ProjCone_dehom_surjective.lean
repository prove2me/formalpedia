-- Prove2me | solution 1 for GlobalTheory.ProjCone.dehom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:15:45.15764+00:00
-- url     : https://prove2.me/submissions/1a3a8793-68d8-4e3f-88c5-d6e2ac846e57

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_71.hex_2e.Thm_GlobalTheory_ProjCone_mk_pow_eq_mul_invCoord
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_ProjCone_val_dehom_of_isHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.ProjCone
variable {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) [GradedAlgebra (quotGrading I)]
namespace GlobalTheory.ProjCone
theorem _root_.solution (c : σ) : Function.Surjective (dehom I c) := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (quotGrading I) (coord_mem I c) z
  obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp ha
  have hhom : h.IsHomogeneous n := by
    simpa [smul_eq_mul, mul_one] using (mem_homogeneousSubmodule _ h).mp hh
  refine ⟨h, HomogeneousLocalization.val_injective _ ?_⟩
  rw [val_dehom_of_isHomogeneous I c hhom, HomogeneousLocalization.Away.val_mk, mk_pow_eq_mul_invCoord]
  rfl
end GlobalTheory.ProjCone
