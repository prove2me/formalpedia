-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.dvd_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:46:17.092031+00:00
-- url     : https://prove2.me/submissions/bf7ec677-e48e-4892-a81a-6b498ba83f32

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Theorems.hex_3a.hex_51.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Ring_pow_dvd_of_order
import Theorems.hex_0b.hex_60.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Ring_eq_zero_of_pow_dvd
import Theorems.hex_9f.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Ring_algHom_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
private theorem algebraMap_powerSeries_self_eq_C {R : Type} [CommRing R] (a : R) :
    algebraMap R (PowerSeries R) a = PowerSeries.C a := by
  first
  | rfl
  | (rw [Algebra.algebraMap_eq_smul_one, PowerSeries.smul_eq_C_mul, mul_one])
  | simp [PowerSeries.algebraMap_apply']
private theorem aeval_map_algebraMap_eq_aeval {O : Type} [CommRing O] [Algebra O K] (y : PowerSeries K)
    (r : O[X]) : Polynomial.aeval y (r.map (algebraMap O K)) = Polynomial.aeval y r := by
  first
  | exact Polynomial.aeval_map_algebraMap K y r
  | (refine Polynomial.induction_on r (fun a => ?_) (fun p q hp hq => ?_) (fun n a _ => ?_)
     · simp [algebraMap_powerSeries_self_eq_C, PowerSeries.algebraMap_apply']
     · simp only [Polynomial.map_add, map_add, hp, hq]
     · simp [algebraMap_powerSeries_self_eq_C, PowerSeries.algebraMap_apply'])
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K)) f (N : ℕ)
    (hres : PowerSeries.map (IsLocalRing.residue O) f = PowerSeries.X ^ N)
    (Z : Finset K) (hZ : Z.card = N) (φ : K → (PowerSeries O →ₐ[O] PowerSeries K))
    (s : K → PowerSeries K) (hφX : ∀ c ∈ Z, φ c PowerSeries.X = PowerSeries.C c + s c)
    (hs0 : ∀ c ∈ Z, PowerSeries.constantCoeff (s c) = 0)
    (hs1 : ∀ c ∈ Z, PowerSeries.coeff 1 (s c) ≠ 0)
    (hf : ∀ c ∈ Z, PowerSeries.X ∣ φ c f) (b : ℕ) (g : PowerSeries O)
    (hg : ∀ c ∈ Z, PowerSeries.X ^ b ∣ φ c g) :
    ∃ h : PowerSeries O, g = f ^ b * h := by
  have hmap : PowerSeries.map (IsLocalRing.residue O) (f ^ b) = PowerSeries.X ^ (N * b) := by
    rw [map_pow, hres, ← pow_mul]
  have hne : PowerSeries.map (IsLocalRing.residue O) (f ^ b) ≠ 0 := by
    rw [hmap]; exact pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨q, r, hqr⟩ := PowerSeries.exists_isWeierstrassDivision g hne
  have hord : (PowerSeries.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)) (f ^ b)).order.toNat
      = N * b := by
    have hm : PowerSeries.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)) (f ^ b)
        = PowerSeries.X ^ (N * b) := hmap
    rw [hm, PowerSeries.order_X_pow]
    rfl
  have hdeg : r.degree < (N * b : ℕ) := by
    have := hqr.degree_lt
    rwa [hord] at this
  have hg_eq : g = f ^ b * q + (r : PowerSeries O) := hqr.eq_mul_add
  have hr : r = 0 := by
    by_contra hr0
    have hnat : r.natDegree < N * b := (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hdeg
    have hdvd : ∀ c ∈ Z, (Polynomial.X - Polynomial.C c) ^ b ∣ r.map (algebraMap O K) := by
      intro c hc
      apply pow_dvd_of_order _ c (s c) (hs0 c hc) (hs1 c hc) b
      have h1 : φ c g = (φ c f) ^ b * φ c q + Polynomial.aeval (PowerSeries.C c + s c) r := by
        rw [hg_eq, map_add, map_mul, map_pow, algHom_coe, hφX c hc]
      have h2 : (PowerSeries.X : PowerSeries K) ^ b ∣ (φ c f) ^ b * φ c q :=
        dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hf c hc) b) _
      have h4 := hg c hc
      rw [h1] at h4
      rw [aeval_map_algebraMap_eq_aeval]
      exact (dvd_add_right h2).mp h4
    have hK : r.map (algebraMap O K) = 0 := by
      refine eq_zero_of_pow_dvd _ Z b hdvd ?_
      rw [hZ]
      exact lt_of_le_of_lt Polynomial.natDegree_map_le hnat
    exact hr0 (Polynomial.map_injective _ hinj (by rw [hK, Polynomial.map_zero]))
  exact ⟨q, by rw [hg_eq, hr, Polynomial.coe_zero, add_zero]⟩
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
