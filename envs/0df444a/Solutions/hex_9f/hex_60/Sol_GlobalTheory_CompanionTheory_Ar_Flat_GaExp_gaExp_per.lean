-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GaExp.gaExp_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:17:05.583138+00:00
-- url     : https://prove2.me/submissions/95f9dd7b-d61a-451b-83f5-65d3113ad10e

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_25.hex_e4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHolPtsOfFamExp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GaExp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GaExp
theorem _root_.solution {n : ℕ} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)} (hψ : IsHolPts B ψ)
    (b : Fin n → ℂ) : (gaExp hψ).per b = {0} := by
  ext z
  simp only [FamExp.per, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  change gaPt (spMap (ψ b)) (z 0) = 1 ↔ z = 0
  rw [← gaPt_zero (spMap (ψ b))]
  constructor
  · intro h
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (gaPt_bijective _).1 h
  · rintro rfl
    rfl
end GlobalTheory.CompanionTheory.Ar.Flat.GaExp
