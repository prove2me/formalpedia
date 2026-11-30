-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.dirDeriv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:03.448868+00:00
-- url     : https://prove2.me/submissions/d8bc864e-e720-4be6-8b9d-9657675317c2

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R ι : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution [Fintype ι] (ψ : R →+* ℂ) (x v : ι → ℂ) (p q : MvPolynomial ι R) :
    dirDeriv ψ x v (p * q) = eval₂ ψ x p * dirDeriv ψ x v q + eval₂ ψ x q * dirDeriv ψ x v p := by
  simp only [dirDeriv, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
