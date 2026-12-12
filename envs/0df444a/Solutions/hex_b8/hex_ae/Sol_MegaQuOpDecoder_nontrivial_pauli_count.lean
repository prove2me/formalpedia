-- Prove2me | solution 1 for MegaQuOpDecoder.nontrivial_pauli_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T07:21:50.629389+00:00
-- url     : https://prove2.me/submissions/4f8f61cc-c389-4ce3-ac2e-04c9f5e6be3e

import Mathlib
import Definitions.hex_b0.hex_b9.Def_MegaQuOpDecoder_PauliString

set_option autoImplicit false

open MegaQuOpDecoder

private def col0 (p : Fin 4) : Fin 2 :=
  if p = 0 ∨ p = 3 then 0 else 1

private lemma pauli1_zero_col0_ne_zero (p : Fin 4) : pauli1 p 0 (col0 p) ≠ 0 := by
  fin_cases p <;> simp [pauli1, col0, pauliI, pauliX, pauliY, pauliZ]

private lemma pauli1_eq_of_smul {p q : Fin 4} {c : ℂ} (_hc : c ≠ 0)
    (h : ∀ u v : Fin 2, pauli1 p u v = c * pauli1 q u v) : p = q := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  fin_cases p <;> fin_cases q <;> try rfl
  all_goals
    simp [pauli1, pauliI, pauliX, pauliY, pauliZ] at h00 h01 h10 h11
  all_goals
    first
    | (exfalso; rw [← h00] at h11; norm_num at h11; done)
    | (exfalso; rw [← h10] at h01; norm_num at h01; done)
    | (exfalso; have hi : (2 : ℂ) * Complex.I = 0 := by linear_combination h10 - h01
       exact Complex.I_ne_zero ((mul_eq_zero.mp hi).resolve_left (by norm_num)))

private lemma pauliString_injective (k : ℕ) :
    Function.Injective (pauliString (k := k)) := by
  intro σ τ h
  funext i
  let a0 : Fin k → Fin 2 := fun _ => 0
  let b0 : Fin k → Fin 2 := fun j => col0 (σ j)
  have hprod_σ : ∏ j : Fin k, pauli1 (σ j) (a0 j) (b0 j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pauli1_zero_col0_ne_zero (σ j))
  have hprod_eq : ∏ j : Fin k, pauli1 (σ j) (a0 j) (b0 j) =
      ∏ j : Fin k, pauli1 (τ j) (a0 j) (b0 j) := by
    have := congr_fun (congr_fun h a0) b0
    simpa [pauliString] using this
  have hprod_τ : ∏ j : Fin k, pauli1 (τ j) (a0 j) (b0 j) ≠ 0 := by
    rwa [← hprod_eq]
  have hσ_erase : ∏ j ∈ Finset.univ.erase i, pauli1 (σ j) (a0 j) (b0 j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pauli1_zero_col0_ne_zero (σ j))
  have hτ_erase : ∏ j ∈ Finset.univ.erase i, pauli1 (τ j) (a0 j) (b0 j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    exact (Finset.prod_ne_zero_iff.mp hprod_τ) j (Finset.mem_univ j)
  let cσ : ℂ := ∏ j ∈ Finset.univ.erase i, pauli1 (σ j) (a0 j) (b0 j)
  let cτ : ℂ := ∏ j ∈ Finset.univ.erase i, pauli1 (τ j) (a0 j) (b0 j)
  have hc : cτ / cσ ≠ 0 := div_ne_zero hτ_erase hσ_erase
  refine pauli1_eq_of_smul hc (fun u v => ?_)
  have huv := congr_fun (congr_fun h (Function.update a0 i u)) (Function.update b0 i v)
  simp only [pauliString, Matrix.of_apply] at huv
  have hL : ∏ j : Fin k, pauli1 (σ j) (Function.update a0 i u j) (Function.update b0 i v j) =
      pauli1 (σ i) u v * cσ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hji]
  have hR : ∏ j : Fin k, pauli1 (τ j) (Function.update a0 i u j) (Function.update b0 i v j) =
      pauli1 (τ i) u v * cτ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hji]
  rw [hL, hR] at huv
  have hdiv : pauli1 (σ i) u v = (pauli1 (τ i) u v * cτ) / cσ :=
    eq_div_of_mul_eq hσ_erase huv
  rw [hdiv]
  ring

theorem solution :
    (∀ k : ℕ, (nontrivialPaulis k).ncard = 4 ^ k - 1) ∧
    (nontrivialPaulis 6).ncard = 4095 ∧
    (nontrivialPaulis 2).ncard = 15 := by
  have hgen : ∀ k : ℕ, (nontrivialPaulis k).ncard = 4 ^ k - 1 := by
    intro k
    unfold nontrivialPaulis
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_range_self _)]
    have hfin : (Set.univ : Set (Fin k → Fin 4)).Finite := Set.finite_univ
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (pauliString_injective k)]
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  refine ⟨hgen, ?_, ?_⟩
  · rw [hgen 6]; norm_num
  · rw [hgen 2]; norm_num
