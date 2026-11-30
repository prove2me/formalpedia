-- Prove2me | solution 1 for NUS.key_inequality_proof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:01:12.372491+00:00
-- url     : https://prove2.me/submissions/22a9319b-5e4f-4c57-ad1a-b60413cd7d26

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_9f.hex_70.Thm_NUS_abs_det_le_prod_row_l1
import Theorems.hex_25.hex_69.Thm_NUS_exists_indep_family
import Theorems.hex_e1.hex_d0.Thm_NUS_exists_succAbove_det_ne_zero
import Theorems.hex_92.hex_20.Thm_NUS_MinimalNUS_finrank_colLat
import Theorems.hex_31.hex_05.Thm_NUS_MinimalNUS_quotient_collision_rank
import Theorems.hex_ba.hex_84.Thm_NUS_MinimalNUS_quotientCoordsQ_collision_rank
import Theorems.hex_9c.hex_9e.Thm_NUS_MinimalNUS_p_dvd_quotient_minor
import Theorems.hex_6e.hex_3f.Thm_NUS_MinimalNUS_core_rho_norm_le
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_19.hex_04.Thm_NUS_compression
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p n : ℕ) (_ : Fact p.Prime) (S : MinimalNUS p n) (_ : S.Pairing),
        64 ≤ p →
        Real.log p ≤ C * (Real.sqrt n + n / Real.log p) * Real.log n := by
  classical
  obtain ⟨C₀, hC₀, hcomp⟩ := compression
  refine ⟨(C₀ : ℝ) * ((C₀ : ℝ) + 2), by positivity, ?_⟩
  intro p n hpFact S P hp64
  obtain ⟨K, Q, hQ, hprim, hQr, hKbound, b, hb⟩ := hcomp p n hpFact S P hp64
  have hn2 := S.two_le
  have hlogp : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp64))
  have hM : (0 : ℤ) ≤ (n : ℤ) ^ C₀ := by positivity
  have hbfin : Module.finrank ℤ ((Fin n → ℤ) ⧸ Q) = K := by
    simpa using Module.finrank_eq_card_basis b
  have hambient := Q.finrank_quotient_add_finrank
  have hamb : Module.finrank ℤ (Fin n → ℤ) = n := by
    simp
  have hsumQ : K + (n - K) = n := by
    calc
      K + (n - K) = Module.finrank ℤ ((Fin n → ℤ) ⧸ Q) + Module.finrank ℤ Q := by
        rw [hbfin, hQr]
      _ = Module.finrank ℤ (Fin n → ℤ) := hambient
      _ = n := hamb
  have hKn : K ≤ n := by omega
  have hrank := S.quotient_collision_rank P Q hQ hQr b
  have hK1 : 1 ≤ K := by
    have hcol := S.finrank_colLat P
    have hmono := Submodule.finrank_mono hQ
    rw [hQr, hcol] at hmono
    omega
  have hspan := S.quotientCoordsQ_collision_rank P Q hQ hQr b
  obtain ⟨t, ht⟩ := exists_indep_family
    (fun z => quotientCoordsQ b (Submodule.Quotient.mk (S.rho P z))) (K - 1)
      (by rw [hspan])
  let A : Matrix (Fin (K - 1)) (Fin K) ℚ := Matrix.of fun i =>
    quotientCoordsQ b (Submodule.Quotient.mk (S.rho P (t i)))
  have hA : LinearIndependent ℚ (fun i => A i) := ht
  let ek : Fin ((K - 1) + 1) ≃ Fin K := finCongr (Nat.sub_add_cancel hK1)
  let le : (Fin K → ℚ) ≃ₗ[ℚ] (Fin ((K - 1) + 1) → ℚ) :=
    (LinearEquiv.piCongrLeft ℚ (fun _ : Fin K => ℚ) ek).symm
  let A' : Matrix (Fin (K - 1)) (Fin ((K - 1) + 1)) ℚ := A.submatrix id ek
  have hA' : LinearIndependent ℚ (fun i => A' i) := by
    change LinearIndependent ℚ (fun i => le (A i))
    exact hA.map' le.toLinearMap (LinearMap.ker_eq_bot.mpr le.injective)
  let c0 := Classical.choose (exists_succAbove_det_ne_zero A' hA')
  have hc0 : (A'.submatrix id c0.succAbove).det ≠ 0 :=
    Classical.choose_spec (exists_succAbove_det_ne_zero A' hA')
  let inc : Fin (K - 1) ↪ Fin K :=
    ⟨fun j => ek (c0.succAbove j), fun _ _ h => by simpa [ek] using h⟩
  let D : Matrix (Fin (K - 1)) (Fin (K - 1)) ℤ := Matrix.of fun i j =>
    b.repr (Submodule.Quotient.mk (S.rho P (t i))) (inc j)
  have hcastD : D.map (Int.castRingHom ℚ) = A'.submatrix id c0.succAbove := by
    ext i j
    simp [D, A', A, inc, ek, quotientCoordsQ]
  have hD0 : D.det ≠ 0 := by
    intro h
    apply hc0
    calc
      (A'.submatrix id c0.succAbove).det = (D.map (Int.castRingHom ℚ)).det :=
        congrArg Matrix.det hcastD.symm
      _ = (D.det : ℚ) := by simpa using (Int.cast_det (R := ℚ) D).symm
      _ = 0 := by simp [h]
  have hpD : (p : ℤ) ∣ D.det := by
    have hp := S.p_dvd_quotient_minor P Q hQ hQr b hKn hK1 t c0
    simpa [D, inc, ek] using hp
  have hpabs : p ≤ Int.natAbs D.det := by
    simpa using Int.natAbs_le_of_dvd_ne_zero hpD hD0
  have hrow : ∀ i, ∑ j, |D i j| ≤ 4 * (n : ℤ) ^ C₀ := by
    intro i
    calc
      ∑ j, |D i j| =
          ∑ j, |b.repr (Submodule.Quotient.mk (S.rho P (t i))) (inc j)| := rfl
      _ = ∑ k ∈ Finset.univ.map inc,
          |b.repr (Submodule.Quotient.mk (S.rho P (t i))) k| :=
        (Finset.sum_map Finset.univ inc fun k =>
          |b.repr (Submodule.Quotient.mk (S.rho P (t i))) k|).symm
      _ ≤ ∑ k, |b.repr (Submodule.Quotient.mk (S.rho P (t i))) k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => abs_nonneg _)
      _ ≤ 4 * (n : ℤ) ^ C₀ := S.core_rho_norm_le P Q b _ hM hb (t i)
  have hdet : |D.det| ≤ (4 * (n : ℤ) ^ C₀) ^ (K - 1) := by
    calc
      |D.det| ≤ ∏ i, ∑ j, |D i j| := abs_det_le_prod_row_l1 D
      _ ≤ ∏ _ : Fin (K - 1), (4 * (n : ℤ) ^ C₀) := by
        exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => hrow i)
      _ = (4 * (n : ℤ) ^ C₀) ^ (K - 1) := by simp
  have hpPowNat : p ≤ (4 * n ^ C₀) ^ (K - 1) := by
    have habsNat : Int.natAbs D.det ≤ (4 * n ^ C₀) ^ (K - 1) := by
      have hz : (Int.natAbs D.det : ℤ) ≤ (4 * (n : ℤ) ^ C₀) ^ (K - 1) := by
        simpa using hdet
      exact_mod_cast hz
    exact hpabs.trans habsNat
  have hbase : (0 : ℝ) < 4 * n ^ C₀ := by positivity
  have hlogPow : Real.log p ≤ ((K - 1 : ℕ) : ℝ) * Real.log (4 * n ^ C₀) := by
    calc
      Real.log p ≤ Real.log ((4 * n ^ C₀) ^ (K - 1)) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hpPowNat
      _ = ((K - 1 : ℕ) : ℝ) * Real.log (4 * n ^ C₀) := by
        rw [Real.log_pow]
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlogbase : Real.log (4 * n ^ C₀) ≤ ((C₀ : ℝ) + 2) * Real.log n := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      (by positivity : (n : ℝ) ^ C₀ ≠ 0), Real.log_pow]
    have hlog4 : Real.log 4 ≤ 2 * Real.log n := by
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2n
      calc
        Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left hh (by norm_num)
    nlinarith
  have hKreal : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  have hfactor0 : 0 ≤ ((C₀ : ℝ) + 2) * Real.log n := by positivity
  calc
    Real.log p ≤ ((K - 1 : ℕ) : ℝ) * Real.log (4 * n ^ C₀) := hlogPow
    _ ≤ ((K - 1 : ℕ) : ℝ) * (((C₀ : ℝ) + 2) * Real.log n) :=
      mul_le_mul_of_nonneg_left hlogbase (by positivity)
    _ ≤ (K : ℝ) * (((C₀ : ℝ) + 2) * Real.log n) :=
      mul_le_mul_of_nonneg_right hKreal hfactor0
    _ ≤ ((C₀ : ℝ) * (Real.sqrt n + n / Real.log p)) *
        (((C₀ : ℝ) + 2) * Real.log n) :=
      mul_le_mul_of_nonneg_right hKbound hfactor0
    _ = (C₀ : ℝ) * ((C₀ : ℝ) + 2) *
        (Real.sqrt n + n / Real.log p) * Real.log n := by ring
end NUS
