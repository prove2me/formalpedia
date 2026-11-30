-- Prove2me | solution 1 for Formalism.WindowSums.AnnihilatorQuotientResidues.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:03.904405+00:00
-- url     : https://prove2.me/submissions/f088fdb3-da78-453c-8efc-5641f5c0b3af

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
import Theorems.hex_69.hex_8d.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_mk_self
import Theorems.hex_cf.hex_a9.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_residue_map_p1_eq
import Theorems.hex_ce.hex_f0.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_C_ne_zero
import Theorems.hex_66.hex_1b.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_nzd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open PowerSeries
open Formalism.WindowSums.AnnihilatorQuotientResidues
variable {O : Type} [CommRing O]
variable [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.WindowSums.AnnihilatorQuotientResidues
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : Irreducible (ℓ : O)) (ε u : PowerSeries O) (hu : IsUnit u)
    (y r N μ : ℕ) (hr : r < ℓ) (hN : N ≤ y) (m : ℕ → ℕ) (w : ℕ → PowerSeries O)
    (j0 : ℕ) (hj0 : j0 < N) (hw0 : IsUnit (w j0)) (hm0 : m j0 = μ)
    (hmge : ∀ j < N, μ ≤ m j) (hlt : ∀ j < j0, μ < m j) :
    (∑ j ∈ Finset.range N, PowerSeries.C (ℓ : O) ^ m j * w j * PowerSeries.X ^ r * p1 ℓ ε u ^ j) ∉
      Ideal.span {p1 ℓ ε u ^ y, PowerSeries.C (ℓ : O) ^ (μ + 1)} := by
  have : (Ideal.span {(ℓ : O)}).IsPrime := (PrincipalIdealRing.isMaximal_of_irreducible hℓ).isPrime
  have hℓpos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  intro hmem
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
  set L := PowerSeries.C (ℓ : O) with hLdef
  set P := p1 ℓ ε u with hPdef
  set φ := PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(ℓ : O)})) with hφ
  set E := ∑ j ∈ Finset.range N, L ^ (m j - μ) * w j * PowerSeries.X ^ r * P ^ j with hE
  have hFE : (∑ j ∈ Finset.range N, L ^ m j * w j * PowerSeries.X ^ r * P ^ j) = L ^ μ * E := by
    rw [hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := hmge j (Finset.mem_range.mp hj)
    conv_lhs => rw [show m j = μ + (m j - μ) by omega, pow_add]
    ring
  rw [hFE] at hab
  have hdvd : L ^ μ ∣ P ^ y * a := ⟨E - b * L, by linear_combination hab⟩
  obtain ⟨a', rfl⟩ := nzd hℓ ε u hu y μ a hdvd
  have hL : L ≠ 0 := C_ne_zero hℓ
  have hE2 : E = a' * P ^ y + b * L := by
    have : L ^ μ * E = L ^ μ * (a' * P ^ y + b * L) := by rw [← hab]; ring
    exact mul_left_cancel₀ (pow_ne_zero μ hL) this
  have hφL : φ L = 0 := by rw [hφ, hLdef, PowerSeries.map_C, mk_self, map_zero]
  have key := congrArg (fun f => PowerSeries.coeff (r + ℓ * j0) (φ f)) hE2
  have hR : PowerSeries.coeff (r + ℓ * j0) (φ (a' * P ^ y + b * L)) = 0 := by
    have h1 : ℓ * (j0 + 1) ≤ ℓ * y := Nat.mul_le_mul_left ℓ (by omega)
    rw [map_add, map_mul, map_mul, map_pow, hPdef, residue_map_p1_eq, hφL, mul_zero, add_zero, mul_pow,
      ← pow_mul, ← mul_assoc, PowerSeries.coeff_mul_X_pow', if_neg]
    intro h2
    rw [Nat.mul_succ] at h1
    linarith
  have hterm : ∀ j, φ (L ^ (m j - μ) * w j * PowerSeries.X ^ r * P ^ j) =
      (φ L ^ (m j - μ) * φ (w j) * φ u ^ j) * PowerSeries.X ^ (r + ℓ * j) := by
    intro j
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hPdef, residue_map_p1_eq, PowerSeries.map_X]
    ring
  have hLft : PowerSeries.coeff (r + ℓ * j0) (φ E) ≠ 0 := by
    rw [hE, map_sum, map_sum, Finset.sum_eq_single j0]
    · rw [hterm, PowerSeries.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hm0, Nat.sub_self, pow_zero, one_mul]
      exact ((hw0.map φ).mul ((hu.map φ).pow j0)).map PowerSeries.constantCoeff |>.ne_zero
    · intro j hj hne
      rw [hterm]
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
      · have := hlt j hlt'
        rw [hφL, zero_pow (by omega), zero_mul, zero_mul, zero_mul, map_zero]
      · rw [PowerSeries.coeff_mul_X_pow', if_neg]
        intro h2
        have : ℓ * j0 < ℓ * j := Nat.mul_lt_mul_of_pos_left hgt hℓpos
        linarith
    · intro h; exact absurd (Finset.mem_range.mpr hj0) h
  exact hLft (key.trans hR)
end Formalism.WindowSums.AnnihilatorQuotientResidues
