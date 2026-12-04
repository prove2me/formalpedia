-- Prove2me | solution 1 for MCAListDecoding.PowersGenerator.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:15:38.016343+00:00
-- url     : https://prove2.me/submissions/1d7f7145-8435-4a6a-9e85-563530d2fcd6

import Mathlib
import Definitions.hex_bf.hex_f8.Def_MCAListDecoding_PowersGenerator_Code

namespace MCAAux

open MCAListDecoding.PowersGenerator

lemma bad_imp {F Alph : Type*} [Field F] [AddCommGroup Alph] [Module F Alph] {n : ℕ}
    (C : Submodule F (Fin n → Alph)) (d : ℕ) (u : Fin (d + 1) → Fin n → Alph) (x : F)
    (h : IsMCABad C d 0 u x) : combinedWord d u x ∈ C ∧ ∃ j, u j ∉ C := by
  obtain ⟨T, hT, ⟨c, hc, hcT⟩, j, hj⟩ := h
  have hTu : T = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h1 : (n : ℝ) ≤ T.card := by simpa using hT
    have h2 : T.card ≤ n := by simpa using Finset.card_le_univ T
    have h3 : n ≤ T.card := by exact_mod_cast h1
    rw [Fintype.card_fin]; omega
  subst hTu
  refine ⟨?_, j, ?_⟩
  · have : c = combinedWord d u x := funext fun i => hcT i (Finset.mem_univ i)
    rw [← this]; exact hc
  · intro hu
    exact hj ⟨u j, hu, fun i _ => rfl⟩

end MCAAux

open MCAListDecoding.PowersGenerator

theorem solution {F Alph : Type*} [Field F] [Fintype F] [AddCommGroup Alph] [Module F Alph]
    [FiniteDimensional F Alph] {n : ℕ} (C : Submodule F (Fin n → Alph)) (hC : C ≠ ⊥)
    (d : ℕ) (hd : 1 ≤ d) (S : Finset F) (hS : S.Nonempty) (u : Fin (d + 1) → Fin n → Alph) :
    (badSeeds C d 0 u S).card ≤ d := by
  classical
  by_contra hlt
  push_neg at hlt
  obtain ⟨B, hBsub, hBcard⟩ :=
    Finset.exists_subset_card_eq (show d + 1 ≤ (badSeeds C d 0 u S).card by omega)
  let x : Fin (d + 1) → F := fun i => (B.equivFin.symm (Fin.cast hBcard.symm i) : F)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h1 := Subtype.val_injective hij
    have h2 := B.equivFin.symm.injective h1
    exact Fin.cast_injective _ h2
  have hbad : ∀ i, IsMCABad C d 0 u (x i) := by
    intro i
    have hm := hBsub (B.equivFin.symm (Fin.cast hBcard.symm i)).2
    unfold badSeeds at hm
    exact (Finset.mem_filter.mp hm).2
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) F := Matrix.vandermonde x
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]; exact hx_inj
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit hdet)
  have hall : ∀ j, u j ∈ C := by
    intro j
    have key : u j = ∑ i, (V⁻¹ j i) • combinedWord d u (x i) := by
      simp only [combinedWord, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      have hent : ∀ k : Fin (d + 1), (∑ i, V⁻¹ j i * x i ^ (k : ℕ)) = (V⁻¹ * V) j k := by
        intro k; simp [Matrix.mul_apply, V, Matrix.vandermonde_apply]
      simp_rw [hent, hinv, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [key]
    exact C.sum_mem fun i _ => C.smul_mem _ (MCAAux.bad_imp C d u (x i) (hbad i)).1
  obtain ⟨j, hj⟩ := (MCAAux.bad_imp C d u (x 0) (hbad 0)).2
  exact hj (hall j)
