-- Prove2me | solution 1 for GlobalTheory.LemY.dvd_of_frobenius_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:27:07.730159+00:00
-- url     : https://prove2.me/submissions/eb877465-e397-4cc1-b015-eaed1d775ad0

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt
import Definitions.hex_3e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistedDivisibility
import Theorems.hex_19.hex_ac.Thm_GlobalTheory_LemY_perfectRing_fractionRing
import Theorems.hex_56.hex_1b.Thm_GlobalTheory_LemY_map_frobenius_charP
import Theorems.hex_33.hex_53.Thm_GlobalTheory_LemY_map_mulVec_witt
import Theorems.hex_03.hex_28.Thm_GlobalTheory_LemY_range_of_frobenius_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY
namespace GlobalTheory.LemY
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [IsDomain S] [ValuationRing S] [CharP S p] [PerfectRing S p] (d : ℕ) (m : WittVector p S) (U : Matrix (Fin d) (Fin d) (WittVector p S)) (Z : Fin d → WittVector p S), m.coeff 0 ≠ 0 → (∀ i, m * WittVector.frobenius (Z i) = WittVector.frobenius m * (U *ᵥ Z) i) → ∀ i, m ∣ Z i := by
  intro p _ S _ _ _ _ _ d m U Z hm hZ i
  let K := FractionRing S
  haveI : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective S K) p
  haveI : PerfectRing K p := perfectRing_fractionRing p S
  have hinj : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  set j : WittVector p S →+* WittVector p K := WittVector.map (algebraMap S K) with hj
  have jinj : Function.Injective j := WittVector.map_injective _ hinj
  have hm' : (j m).coeff 0 ≠ 0 := by
    rw [hj, WittVector.map_coeff]
    exact fun h => hm (hinj (by simpa using h))
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero (j m) hm'
  let Y : Fin d → WittVector p K := fun k => ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K) * j (Z k)
  have hfj : ∀ x, WittVector.frobenius (j x) = j (WittVector.frobenius x) := fun x =>
    (map_frobenius_charP p (algebraMap S K) x).symm

  have hφu : WittVector.frobenius ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K)
      * WittVector.frobenius (u : WittVector p K) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hY : ∀ k, WittVector.frobenius (Y k) = (U.map j *ᵥ Y) k := by
    intro k
    have e := congrArg j (hZ k)
    rw [map_mul, map_mul, ← hfj, ← hfj, map_mulVec_witt p (algebraMap S K) d U Z k, ← hu] at e

    have hmv : (U.map j *ᵥ Y) k = ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K)
        * (U.map j *ᵥ fun l => j (Z l)) k := by
      simp only [Y, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hmv]
    simp only [Y, map_mul]
    calc WittVector.frobenius ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K) * WittVector.frobenius (j (Z k))
        = WittVector.frobenius ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K)
          * (((u⁻¹ : (WittVector p K)ˣ) : WittVector p K) * ((u : WittVector p K) * WittVector.frobenius (j (Z k)))) := by
          rw [← mul_assoc (((u⁻¹ : (WittVector p K)ˣ) : WittVector p K)), Units.inv_mul, one_mul]
      _ = WittVector.frobenius ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K)
          * (((u⁻¹ : (WittVector p K)ˣ) : WittVector p K) * (WittVector.frobenius (u : WittVector p K) * (U.map j *ᵥ fun l => j (Z l)) k)) := by
          rw [e]
      _ = (WittVector.frobenius ((u⁻¹ : (WittVector p K)ˣ) : WittVector p K) * WittVector.frobenius (u : WittVector p K))
          * (((u⁻¹ : (WittVector p K)ˣ) : WittVector p K) * (U.map j *ᵥ fun l => j (Z l)) k) := by ring
      _ = _ := by rw [hφu, one_mul]
  obtain ⟨w, hw⟩ := range_of_frobenius_eq p S K d U Y hY i
  refine ⟨w, jinj ?_⟩
  rw [map_mul, ← hu]
  change j w = Y i at hw
  rw [hw]
  simp only [Y, ← mul_assoc, Units.mul_inv, one_mul]
end GlobalTheory.LemY
