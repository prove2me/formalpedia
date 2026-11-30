-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_not_degZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:27:55.13629+00:00
-- url     : https://prove2.me/submissions/0a39fbd8-0e43-4608-9413-3f8b03cc1d4c

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_90.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_line
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Lat_exists_line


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
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution : ∃ (X : Scheme.{0}) (Ω : Type) (_ : Field Ω) (σ : Ki →+* Ω) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ϖ : Ω)
    (L : Lat ξ Ω) (𝓗 : HodgeLat L (scal Ω (chi σ)) cj 1), IsCptGen ξ ∧ ¬ 𝓗.DegZero σ ϖ := by
  letI : Algebra (Polynomial Ki) Ki := (Polynomial.evalRingHom 0).toAlgebra
  obtain ⟨Ω, _, _, σ, ξ, hξ, h⟩ := exists_line (Polynomial Ki) Ki Polynomial.X (Polynomial.eval_X (x := (0 : Ki)))
  obtain ⟨L, 𝓗, h⟩ := h 1 one_ne_zero
  exact ⟨_, Ω, _, σ, ξ, _, L, 𝓗, hξ, h⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
