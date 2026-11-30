-- Prove2me | solution 1 for GlobalTheory.ProjCone.mk_pow_eq_mul_invCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:01:33.146414+00:00
-- url     : https://prove2.me/submissions/3cd42648-d59a-43bf-80fa-0c1ad780fbf6

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective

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
omit [GradedAlgebra (quotGrading I)]
namespace GlobalTheory.ProjCone
theorem _root_.solution (c : σ) (a : MvPolynomial σ ℂ ⧸ I) (n : ℕ)
    (h : coord I c ^ n ∈ Submonoid.powers (coord I c)) :
    (Localization.mk a ⟨coord I c ^ n, h⟩ : Localization.Away (coord I c)) =
      Localization.mk a 1 * invCoord I c ^ n := by
  rw [Localization.mk_pow, Localization.mk_mul]
  congr 1
  · simp
  · ext; simp
end GlobalTheory.ProjCone
