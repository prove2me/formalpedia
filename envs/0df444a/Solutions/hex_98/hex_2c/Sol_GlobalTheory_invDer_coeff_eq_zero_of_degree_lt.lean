-- Prove2me | solution 1 for GlobalTheory.invDer_coeff_eq_zero_of_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:14.216157+00:00
-- url     : https://prove2.me/submissions/6e9c5a93-787a-41d0-95fa-ad33d093d907

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLt
import Theorems.hex_08.hex_00.Thm_GlobalTheory_coeff_subst_eq_zero_of_degree_lt
import Theorems.hex_07.hex_7d.Thm_GlobalTheory_coeff_subst_restrict_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R),
      (∀ i, constantCoeff (μ i) = 0) → ∀ (u : Fin d → R) (F : MvPowerSeries (Fin d) R) (r : ℕ),
      (∀ α : Fin d →₀ ℕ, α.degree < r + 1 → coeff α F = 0) →
      ∀ α : Fin d →₀ ℕ, α.degree < r → coeff α (invDer μ u F) = 0 := by
  intro R _ d μ hμ u F r hF α hα
  unfold invDer
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  unfold atZero
  rw [(coeff_subst_restrict_sum (pderiv R (Sum.inr i) (subst μ F))).1 α, coeff_pderiv]
  have h := coeff_subst_eq_zero_of_degree_lt R (Fin d) (Fin d ⊕ Fin d) μ F (r + 1) hμ hF
    (α.mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1) (by
      rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]; omega)
  rw [h, zero_mul, smul_zero]
end GlobalTheory
