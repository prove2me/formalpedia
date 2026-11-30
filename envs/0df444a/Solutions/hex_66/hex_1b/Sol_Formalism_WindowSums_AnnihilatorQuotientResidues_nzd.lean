-- Prove2me | solution 1 for Formalism.WindowSums.AnnihilatorQuotientResidues.nzd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:16:04.293194+00:00
-- url     : https://prove2.me/submissions/eab38cbc-e5ac-4739-8e0a-4a495b7e6feb

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
import Theorems.hex_d8.hex_46.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_map_mk_eq_zero_iff
import Theorems.hex_cf.hex_a9.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_residue_map_p1_eq
import Theorems.hex_ce.hex_f0.Thm_Formalism_WindowSums_AnnihilatorQuotientResidues_C_ne_zero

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
theorem _root_.solution {ℓ : ℕ} (hℓ : Irreducible (ℓ : O)) (ε u : PowerSeries O) (hu : IsUnit u) (y : ℕ) :
    ∀ (t : ℕ) (g : PowerSeries O), PowerSeries.C (ℓ : O) ^ t ∣ p1 ℓ ε u ^ y * g →
      PowerSeries.C (ℓ : O) ^ t ∣ g := by
  have : (Ideal.span {(ℓ : O)}).IsPrime := (PrincipalIdealRing.isMaximal_of_irreducible hℓ).isPrime
  intro t
  induction t with
  | zero => intro g _; simp
  | succ t ih =>
    intro g h
    obtain ⟨g1, rfl⟩ := ih g (dvd_trans (pow_dvd_pow _ (Nat.le_succ t)) h)
    have hL := C_ne_zero hℓ
    rw [pow_succ] at h ⊢
    have h2 : PowerSeries.C (ℓ : O) ∣ p1 ℓ ε u ^ y * g1 := by
      rw [show p1 ℓ ε u ^ y * (PowerSeries.C (ℓ : O) ^ t * g1) =
        PowerSeries.C (ℓ : O) ^ t * (p1 ℓ ε u ^ y * g1) by ring] at h
      exact (mul_dvd_mul_iff_left (pow_ne_zero t hL)).mp h
    have h3 := (map_mk_eq_zero_iff _ _).mpr h2
    rw [map_mul, map_pow, residue_map_p1_eq] at h3
    have h4 : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(ℓ : O)})) g1 = 0 := by
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exfalso
        exact pow_ne_zero _ (mul_ne_zero (hu.map _).ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)) h4
      · exact h4
    exact mul_dvd_mul_left _ ((map_mk_eq_zero_iff _ _).mp h4)
end Formalism.WindowSums.AnnihilatorQuotientResidues
