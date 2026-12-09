-- Prove2me | solution 1 for KedlayaUmans.Reduction.step5_natDegree_lt
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:06:00.242011+00:00
-- url     : https://prove2.me/submissions/dce9b57a-0e12-458b-8cc8-ad7e855f8dcd

import Mathlib
import Definitions.hex_dc.hex_5a.Def_KedlayaUmans_Reduction_Algorithm

namespace KUSolS5
open Polynomial KedlayaUmans.Reduction

lemma getD_digit_le (b n j : ℕ) (hb : 2 ≤ b) : (Nat.digits b n).getD j 0 ≤ b - 1 := by
  rcases lt_or_ge j (Nat.digits b n).length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]
    have := Nat.digits_lt_base (by omega : 1 < b) (List.getElem_mem hj)
    omega
  · rw [List.getD_eq_default _ _ hj]; omega

lemma natDegree_modLc_le {R : Type*} [CommRing R] (p h : R[X]) (hlc : IsUnit h.leadingCoeff) :
    (modLc p h).natDegree ≤ h.natDegree := by
  unfold modLc
  have hq : (h * C (Ring.inverse h.leadingCoeff)).Monic := by
    rw [mul_comm]
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    exact Ring.inverse_mul_cancel _ hlc
  calc (p %ₘ (h * C (Ring.inverse h.leadingCoeff))).natDegree
      ≤ (h * C (Ring.inverse h.leadingCoeff)).natDegree := natDegree_modByMonic_le _ hq
    _ ≤ h.natDegree := natDegree_mul_C_le _ _

end KUSolS5

open KedlayaUmans.Reduction Polynomial in
theorem solution {R : Type*} [CommRing R] {m d N d₀ : ℕ}
    (hd₀ : 2 ≤ d₀) (hd₀d : d₀ < d) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (f : MvPolynomial (Fin m) R) (g : Fin m → R[X])
    (h : R[X]) (hh : h.natDegree ≤ N - 1) (hlc : IsUnit h.leadingCoeff) :
    (MvPolynomial.aeval (step2 d₀ d g h) (step1 d₀ d f)).natDegree < Nprime N m d₀ d := by
  have hℓ : 1 ≤ ell d₀ d := by
    unfold ell
    exact Nat.clog_pos (by omega) (by omega)
  have hstep : ∀ ij, (step2 d₀ d g h ij).natDegree ≤ N - 1 := fun ij =>
    le_trans (KUSolS5.natDegree_modLc_le _ _ hlc) hh
  have bound : (MvPolynomial.aeval (step2 d₀ d g h) (step1 d₀ d f)).natDegree ≤
      m * ell d₀ d * ((d₀ - 1) * (N - 1)) := by
    unfold step1 psi
    rw [map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e _
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [Finsupp.prod_fintype _ _ (by intro i; simp)]
    refine le_trans (natDegree_prod_le _ _) ?_
    calc ∑ ij, (step2 d₀ d g h ij ^ (digitExp d₀ (ell d₀ d) e ij)).natDegree
        ≤ ∑ _ij : Fin m × Fin (ell d₀ d), (d₀ - 1) * (N - 1) := by
          apply Finset.sum_le_sum
          intro ij _
          refine le_trans (natDegree_pow_le) ?_
          apply Nat.mul_le_mul _ (hstep ij)
          unfold digitExp
          show (Nat.digits d₀ (e ij.1)).getD ij.2 0 ≤ d₀ - 1
          exact KUSolS5.getD_digit_le _ _ _ hd₀
      _ = m * ell d₀ d * ((d₀ - 1) * (N - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
  refine lt_of_le_of_lt bound ?_
  unfold Nprime
  have h1 : (d₀ - 1) * (N - 1) < N * d₀ := by
    calc (d₀ - 1) * (N - 1) ≤ d₀ * (N - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < d₀ * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = N * d₀ := Nat.mul_comm _ _
  have hmℓ : 0 < m * ell d₀ d := Nat.mul_pos (by omega) (by omega)
  calc m * ell d₀ d * ((d₀ - 1) * (N - 1)) < m * ell d₀ d * (N * d₀) :=
        Nat.mul_lt_mul_of_pos_left h1 hmℓ
    _ = N * m * ell d₀ d * d₀ := by ring
