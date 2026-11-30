-- Prove2me | solution 1 for GlobalTheory.ProjCone.val_dehom_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:36:29.045466+00:00
-- url     : https://prove2.me/submissions/6a72416d-d7b4-40b3-b515-3ef9b776d091

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_ProjCone_val_dehom
import Theorems.hex_a2.hex_6d.Thm_P2M_ReciprocityTheory_AnForm_R_eval__mk_one_83d5260a9710
import Theorems.hex_57.hex_86.Thm_P2M_ReciprocityTheory_AnForm_R_eval__mul_const_of_isHomogeneous_b3d59a203a6a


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
theorem _root_.solution (c : σ) {f : MvPolynomial σ ℂ} {n : ℕ} (hf : f.IsHomogeneous n) :
    (dehom I c f).val = Localization.mk (Ideal.Quotient.mk I f) 1 * invCoord I c ^ n := by
  rw [val_dehom, eval₂_mul_const_of_isHomogeneous _ _ _ hf]
  congr 1
  rw [eval₂_mk_one I _ X f, aeval_X_left_apply]
end GlobalTheory.ProjCone
