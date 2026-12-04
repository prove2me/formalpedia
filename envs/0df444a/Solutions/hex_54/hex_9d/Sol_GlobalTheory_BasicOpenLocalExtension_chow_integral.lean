-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.chow_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:15:05.65+00:00
-- url     : https://prove2.me/submissions/332dbe66-acb6-449b-82d6-114d7a1c7bf4

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_c0.hex_29.Thm_GlobalTheory_BasicOpenLocalExtension_exists_projective_cover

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (X : Scheme.{0})
    [IsIntegral X] (f : X ⟶ Sp R) [IsProper f],
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X) (U : X.Opens),
      IsProjOver (π ≫ f) ∧ (U : Set X).Nonempty ∧ IsIso (π ∣_ U) :=
  fun R _ _ X _ f _ ↦ exists_projective_cover R X f
end GlobalTheory.BasicOpenLocalExtension
