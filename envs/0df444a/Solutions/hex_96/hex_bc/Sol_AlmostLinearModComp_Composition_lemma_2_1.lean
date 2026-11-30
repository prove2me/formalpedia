-- Prove2me | solution 1 for AlmostLinearModComp.Composition.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:59:49.979947+00:00
-- url     : https://prove2.me/submissions/b17c1449-336e-4683-8daa-77a909fbdca6

import Definitions.hex_41.hex_a8.Def_AlmostLinearModComp_Composition_DigitEncoding

open scoped BigOperators
open Polynomial

namespace AlmostLinearModComp.Composition.L21

theorem truncateT_coeff {R : Type*} [CommRing R] (L k : ℕ) (p : Polynomial (Polynomial R)) :
    (truncateT L p).coeff k = if k < L then p.coeff k else 0 := by
  simp only [truncateT, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem reduceX_coeff {R : Type*} [CommRing R] (F : Polynomial R) (p : Polynomial (Polynomial R))
    (k : ℕ) : (reduceX F p).coeff k = p.coeff k %ₘ F := by
  simp only [reduceX, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, zero_modByMonic]

theorem coeff_prod_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (n : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem digit_sum (d : Radices) (e : ℕ) (he : e < d.size) :
    ∑ i, d.digit e i * d.weight i = e := by
  classical
  let W : ℕ → ℕ := fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin d.m => j.val < k), d.digitBound j
  have key : ∀ k ≤ d.m, ∑ i ∈ Finset.univ.filter (fun i : Fin d.m => i.val < k),
      d.digit e i * d.weight i = e % W k := by
    intro k
    induction k with
    | zero => intro _; simp [W, Nat.mod_one]
    | succ k ih =>
      intro hk
      have hk' : k < d.m := hk
      have hset : Finset.univ.filter (fun i : Fin d.m => i.val < k + 1) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun i : Fin d.m => i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hk'⟩ : Fin d.m) ∉ Finset.univ.filter (fun i : Fin d.m => i.val < k) := by
        simp
      have hW : d.weight ⟨k, hk'⟩ = W k := by
        unfold Radices.weight; simp only [W]; congr 1
      have hWs : W (k + 1) = W k * d.digitBound ⟨k, hk'⟩ := by
        simp only [W]; rw [hset, Finset.prod_insert hnot, mul_comm]
      rw [hset, Finset.sum_insert hnot, ih (by omega), hWs, Nat.mod_mul]
      unfold Radices.digit
      rw [hW]; ring
  have := key d.m le_rfl
  have hall : Finset.univ.filter (fun i : Fin d.m => i.val < d.m) = Finset.univ := by
    ext i; simp
  rw [hall] at this
  rw [this]
  have hWm : W d.m = d.size := by simp only [W, hall]; rfl
  rw [hWm, Nat.mod_eq_of_lt he]

theorem totalDigit_le (d : Radices) (e : ℕ) : d.totalDigit e ≤ d.precision - 1 := by
  unfold Radices.totalDigit Radices.precision
  have : ∀ i, d.digit e i ≤ d.digitBound i - 1 := by
    intro i
    have hpos : 0 < d.digitBound i := by unfold Radices.digitBound; positivity
    have := Nat.mod_lt (e / d.weight i) hpos
    unfold Radices.digit; omega
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
  omega

theorem prod_coeff (R : Type*) [CommRing R] (d : Radices) (F a : Polynomial R) (e : ℕ) :
    (∏ i, deformedTarget d F a i ^ d.digit e i).coeff (d.totalDigit e) =
      ∏ i, powerTarget d F a i ^ d.digit e i := by
  unfold Radices.totalDigit
  rw [coeff_prod_sum]
  · congr 1; funext i
    have h1 : (deformedTarget d F a i).natDegree ≤ 1 := by
      unfold deformedTarget; rw [add_comm, mul_comm]; exact natDegree_linear_le
    have := coeff_pow_of_natDegree_le (m := d.digit e i) h1
    rw [mul_one] at this
    rw [this]
    congr 1
    unfold deformedTarget
    simp [coeff_C, -map_pow]
  · intro i _
    have h1 : (deformedTarget d F a i).natDegree ≤ 1 := by
      unfold deformedTarget; rw [add_comm, mul_comm]; exact natDegree_linear_le
    exact (natDegree_pow_le_of_le _ h1).trans (by simp)

theorem eval_coeff (R : Type*) [CommRing R] (n : ℕ) (d : Radices) (F a g : Polynomial R) :
    (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R))
      (deformedTarget d F a) (encodedOuter n d g)).coeff (d.precision - 1) =
      ∑ e ∈ Finset.range n, C (g.coeff e) * ∏ i, powerTarget d F a i ^ d.digit e i := by
  unfold encodedOuter
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, coe_mapRingHom, map_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hle := totalDigit_le d e
  have hsplit : d.precision - 1 = d.totalDigit e + (d.precision - 1 - d.totalDigit e) := by omega
  have hcoeff : ∀ q : Polynomial (Polynomial R), q.coeff (d.precision - 1) =
      q.coeff (d.totalDigit e + (d.precision - 1 - d.totalDigit e)) := by
    intro q; rw [← hsplit]
  rw [hcoeff, coeff_monomial_mul]
  have hmi : ∀ i, d.multiIndex e i = d.digit e i := fun i => by
    simp [Radices.multiIndex]
  simp only [hmi]
  rw [prod_coeff]

theorem final (R : Type) [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (f a g : Polynomial R) (hf : f.Monic) (hdeg : f.degree = (n : WithBot ℕ))
    (ha : a.degree < (n : WithBot ℕ)) (hg : g.degree < (n : WithBot ℕ))
    (d : Radices) (hd : d.size = paddedSize n) :
    (encodedEvaluation n d (paddedModulus n d f) a g).coeff (d.precision - 1) =
      g.comp a %ₘ paddedModulus n d f := by
  set F := paddedModulus n d f with hFdef
  have hF : F.Monic := (monic_X_pow _).mul hf
  have hP : 0 < d.precision := by unfold Radices.precision; omega
  unfold encodedEvaluation
  rw [truncateT_coeff, if_pos (by omega), reduceX_coeff, eval_coeff]
  apply modByMonic_eq_of_dvd_sub hF
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  set π := Ideal.Quotient.mk (Ideal.span {F})
  have hmod : ∀ p : R[X], π (p %ₘ F) = π p := by
    intro p
    conv_rhs => rw [← modByMonic_add_div p F]
    have hF0 : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
    rw [map_add, map_mul, hF0, zero_mul, add_zero]
  have hb : ∀ i, π (powerTarget d F a i) = π a ^ d.weight i := by
    intro i; unfold powerTarget; rw [hmod, map_pow]
  have hsize : n ≤ d.size := by rw [hd]; exact Nat.le_pow_clog (by norm_num) n
  have hgn : g.natDegree < n := by
    by_cases h0 : g = 0
    · subst h0; simp; omega
    · exact (natDegree_lt_iff_degree_lt h0).mpr hg
  have hcomp : g.comp a = ∑ e ∈ Finset.range n, C (g.coeff e) * a ^ e := by
    rw [comp, eval₂_eq_sum_range' C hgn]
  rw [hcomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : e < d.size := lt_of_lt_of_le (Finset.mem_range.mp he) hsize
  rw [map_mul, map_mul, map_prod, map_pow]
  congr 1
  simp only [map_pow, hb, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _).trans (digit_sum d e he')

end AlmostLinearModComp.Composition.L21

open AlmostLinearModComp.Composition in
theorem solution (R : Type) [CommRing R] (n : ℕ) (hn : 2 ≤ n)
    (f a g : Polynomial R) (hf : f.Monic) (hdeg : f.degree = (n : WithBot ℕ))
    (ha : a.degree < (n : WithBot ℕ)) (hg : g.degree < (n : WithBot ℕ))
    (d : Radices) (hd : d.size = paddedSize n) :
    (encodedEvaluation n d (paddedModulus n d f) a g).coeff (d.precision - 1) =
      g.comp a %ₘ paddedModulus n d f :=
  AlmostLinearModComp.Composition.L21.final R n hn f a g hf hdeg ha hg d hd
