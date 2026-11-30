-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_line_curve_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:59.119702+00:00
-- url     : https://prove2.me/submissions/205c6e3b-41ff-452a-97c1-48b29f860023

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_2d.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_exists_line_curve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.FibLine
open ProjectiveLinePlaces Crv.Inhab
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibLine
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    ∃ ξ : Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin 1) ℤ))) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 1)) ℤ), IsCptGen ξ ∧
      ∃ Γ : FibreCurve ξ (algebraMap ℤ _ (p : ℤ)), ∀ d : ℕ, ∃ L : Lat ξ (FractionRing (MvPolynomial (Fin 1) ℤ)),
        L.IsVB 1 ⊤ ∧ (∀ n : ℤ, Γ.HasDeg L n ↔ n = d) ∧ (d ≠ 0 → ¬ NumTrivMod L (algebraMap ℤ _ (p : ℤ))) :=
  exists_line_curve ℤ (ZMod p) (p : ℤ) (by simp)
end GlobalTheory.CompanionTheory.Ar.Flat.FibLine
