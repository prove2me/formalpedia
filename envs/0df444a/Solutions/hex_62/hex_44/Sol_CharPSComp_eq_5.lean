-- Prove2me | solution 1 for CharPSComp.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:41:14.041936+00:00
-- url     : https://prove2.me/submissions/6c8fbe45-e73c-445a-b51e-87501a987cdd

import Mathlib
import Definitions.hex_24.hex_a7.Def_CharPSComp_rep

open Polynomial

open CharPSComp

namespace P2M_6244de92

variable {R : Type*} [CommRing R]

/-- The block encoding before reduction modulo `h`, as a polynomial in `R[X][X]`. -/
noncomputable def liftB (s τ : ℕ) (P : R[X]) : R[X][X] :=
  ∑ i ∈ Finset.range τ, C (blockOf s P i) * X ^ i

theorem blockEncode_eq (h : R[X]) (s τ : ℕ) (P : R[X]) :
    blockEncode h s τ P = (liftB s τ P).map (AdjoinRoot.mk h) := by
  simp only [blockEncode, liftB, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]

theorem natDegree_blockOf_le (s : ℕ) (P : R[X]) (i : ℕ) :
    (blockOf s P i).natDegree ≤ s - 1 := by
  unfold blockOf
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_liftB (s τ : ℕ) (P : R[X]) (i : ℕ) :
    (liftB s τ P).coeff i = if i < τ then blockOf s P i else 0 := by
  simp only [liftB, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

theorem natDegree_coeff_liftB_le (s τ : ℕ) (P : R[X]) (i : ℕ) :
    ((liftB s τ P).coeff i).natDegree ≤ s - 1 := by
  rw [coeff_liftB]
  split_ifs
  · exact natDegree_blockOf_le s P i
  · simp

theorem natDegree_liftB_le (s τ : ℕ) (P : R[X]) : (liftB s τ P).natDegree ≤ τ - 1 := by
  unfold liftB
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Finset.mem_range] at hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem natDegree_coeff_mul_le {F G : R[X][X]} {a b : ℕ} (hF : ∀ i, (F.coeff i).natDegree ≤ a)
    (hG : ∀ i, (G.coeff i).natDegree ≤ b) (n : ℕ) : ((F * G).coeff n).natDegree ≤ a + b := by
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro x _
  exact natDegree_mul_le.trans (add_le_add (hF _) (hG _))

theorem natDegree_coeff_sum_le {ι : Type*} (S : Finset ι) (F : ι → R[X][X]) {a : ℕ}
    (hF : ∀ r ∈ S, ∀ i, ((F r).coeff i).natDegree ≤ a) (n : ℕ) :
    ((∑ r ∈ S, F r).coeff n).natDegree ≤ a := by
  rw [finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro r hr
  exact hF r hr n

theorem rep_mk_of_natDegree_lt (h : R[X]) (hmonic : h.Monic) (p : R[X])
    (hp : p.natDegree < h.natDegree) : rep h (AdjoinRoot.mk h p) = p := by
  unfold rep
  have hq' : AdjoinRoot.mk h (AdjoinRoot.mk_surjective (AdjoinRoot.mk h p)).choose
      = AdjoinRoot.mk h p := (AdjoinRoot.mk_surjective _).choose_spec
  rw [AdjoinRoot.mk_eq_mk] at hq'
  have h1 := (modByMonic_eq_zero_iff_dvd hmonic).mpr hq'
  rw [sub_modByMonic, sub_eq_zero] at h1
  rw [h1]
  nontriviality R
  exact (modByMonic_eq_self_iff hmonic).mpr (degree_lt_degree hp)

theorem sum_blocks {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → M) (τ : ℕ) :
    ∑ i ∈ Finset.range τ, ∑ j ∈ Finset.range s, f (s * i + j)
      = ∑ n ∈ Finset.range (s * τ), f n := by
  induction τ with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

theorem eval_liftB (s τ v : ℕ) (P : R[X]) (hP : P.degree < v) (hv : v ≤ s * τ) :
    (liftB s τ P).eval (X ^ s) = P := by
  unfold liftB blockOf
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  have e : ∀ i j, C (P.coeff (s * i + j)) * X ^ j * (X ^ s) ^ i
      = C (P.coeff (s * i + j)) * X ^ (s * i + j) := by
    intro i j
    rw [← pow_mul, mul_assoc, ← pow_add, add_comm j]
  simp only [e]
  rw [sum_blocks s (fun n => C (P.coeff n) * X ^ n) τ]
  ext n
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range, not_lt] at hn
    exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (by exact_mod_cast hv.trans hn))).symm

end P2M_6244de92

open P2M_6244de92 in
theorem solution {R : Type*} [CommRing R] (h : R[X]) (hmonic : h.Monic) (d s v : ℕ)
    (hd : h.natDegree = d) (hs : 1 ≤ s) (hsd : 2 * s < d + 2) (hv : 1 ≤ v)
    (a b c : ℕ) (A H : ℕ → ℕ → R[X])
    (hA : ∀ j < a, ∀ r < b, (A j r).degree < v) (hH : ∀ r < b, ∀ t < c, (H r t).degree < v)
    (j t : ℕ) (hj : j < a) (ht : t < c) :
    trunc v (∑ r ∈ Finset.range b, A j r * H r t)
      = trunc v (∑ i ∈ Finset.range (2 * ((v + s - 1) / s) - 1),
          X ^ (s * i) * rep h ((∑ r ∈ Finset.range b,
            blockEncode h s ((v + s - 1) / s) (A j r)
              * blockEncode h s ((v + s - 1) / s) (H r t)).coeff i)) := by
  congr 1
  have hvτ : v ≤ s * ((v + s - 1) / s) := by
    have h1 := Nat.div_add_mod (v + s - 1) s
    have h2 := Nat.mod_lt (v + s - 1) (show s > 0 by omega)
    omega
  generalize hτ : (v + s - 1) / s = τ at hvτ ⊢
  have hτ1 : 1 ≤ τ := by
    rcases Nat.eq_zero_or_pos τ with h0 | h0
    · rw [h0, mul_zero] at hvτ
      omega
    · exact h0
  obtain ⟨D, hD⟩ : ∃ D : R[X][X],
      D = ∑ r ∈ Finset.range b, liftB s τ (A j r) * liftB s τ (H r t) := ⟨_, rfl⟩
  have hmap : (∑ r ∈ Finset.range b, blockEncode h s τ (A j r) * blockEncode h s τ (H r t))
      = D.map (AdjoinRoot.mk h) := by
    rw [hD, Polynomial.map_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Polynomial.map_mul, blockEncode_eq, blockEncode_eq]
  have hdegD : ∀ i, (D.coeff i).natDegree ≤ (s - 1) + (s - 1) := by
    intro i
    rw [hD]
    apply natDegree_coeff_sum_le
    intro r _ n
    exact natDegree_coeff_mul_le (natDegree_coeff_liftB_le s τ _)
      (natDegree_coeff_liftB_le s τ _) n
  have hrep : ∀ i, rep h (AdjoinRoot.mk h (D.coeff i)) = D.coeff i := fun i =>
    rep_mk_of_natDegree_lt h hmonic _ (by have := hdegD i; omega)
  have hDdeg : D.natDegree < 2 * τ - 1 := by
    have : D.natDegree ≤ (τ - 1) + (τ - 1) := by
      rw [hD]
      apply natDegree_sum_le_of_forall_le
      intro r _
      exact natDegree_mul_le.trans
        (add_le_add (natDegree_liftB_le s τ _) (natDegree_liftB_le s τ _))
    omega
  have hevalD : D.eval (X ^ s) = ∑ r ∈ Finset.range b, A j r * H r t := by
    rw [hD, eval_finsetSum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [eval_mul, eval_liftB s τ v _ (hA j hj r hr) hvτ, eval_liftB s τ v _ (hH r hr t ht) hvτ]
  rw [← hevalD, eval_eq_sum_range' hDdeg, hmap]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_map, hrep, ← pow_mul, mul_comm (D.coeff i)]
