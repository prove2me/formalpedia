-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.exists_lieModel_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:57:14.104094+00:00
-- url     : https://prove2.me/submissions/89e5d076-8b4b-4952-8c6f-788fbd05fa18

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Theorems.hex_2b.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieInh_smooth_affineSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution :
    ∃ (G : Over (Spec (CommRingCat.of ℤ))) (_ : GrpObj G) (_ : IsCommMonObj G),
      SmoothOfRelativeDimension 1 G.hom ∧ ∀ (R : Type) [CommRing R]
        (x : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ)), Nonempty (LieModel G x R) := by
  exact ⟨LieInh.gaObj _, inferInstance, inferInstance, LieInh.smooth_affineSpace _ 1, fun R _ x => ⟨LieInh.gaLie x⟩⟩
end GlobalTheory.CompanionTheory.Ar
