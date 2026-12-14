-- Prove2me | solution 1 for CharPSComp.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:42:50.722244+00:00
-- url     : https://prove2.me/submissions/667ffb7f-93e8-4214-a42a-6b4e3f0c93c4

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial

open CharPSComp

namespace P2M_5058956d

variable {R : Type*} [CommRing R]

lemma coeff_trunc (u : ℕ) (F : R[X]) (n : ℕ) :
    (trunc u F).coeff n = if n < u then F.coeff n else 0 := by
  simp only [trunc, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma trunc_eq_of_dvd {u : ℕ} {A B : R[X]} (h : X ^ u ∣ A - B) : trunc u A = trunc u B := by
  ext n
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · have := (X_pow_dvd_iff.1 h) n hn
    rw [coeff_sub] at this
    exact sub_eq_zero.1 this
  · rfl

lemma dvd_trunc_sub (u : ℕ) (A : R[X]) : X ^ u ∣ trunc u A - A := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_trunc, if_pos hd, sub_self]

lemma trunc_eq_self {u : ℕ} {A : R[X]} (h : ∀ n, u ≤ n → A.coeff n = 0) : trunc u A = A := by
  ext n
  rw [coeff_trunc]
  split_ifs with hn
  · rfl
  · exact (h n (not_lt.1 hn)).symm

lemma coeff_interleave {k : ℕ} (hk : 0 < k) (A : ℕ → R[X]) (n : ℕ) :
    (∑ j ∈ Finset.range k, X ^ j * expand R k (A j)).coeff n = (A (n % k)).coeff (n / k) := by
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single (n % k)]
  · rw [coeff_X_pow_mul', if_pos (Nat.mod_le n k), coeff_expand hk]
    have h1 : n - n % k = k * (n / k) := by
      have := Nat.mod_add_div n k
      omega
    rw [h1, if_pos (dvd_mul_right k _), Nat.mul_div_cancel_left _ hk]
  · intro j hj hjne
    rw [coeff_X_pow_mul']
    split_ifs with hjn
    · rw [coeff_expand hk]
      split_ifs with hdvd
      · exfalso
        apply hjne
        have hj' : j < k := Finset.mem_range.1 hj
        obtain ⟨c, hc⟩ := hdvd
        have : n = j + k * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
      · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt n hk)) h

lemma coeff_strided (f : R[X]) (m w t : ℕ) (hw : 0 < w) (n : ℕ) :
    (strided f m w t).coeff n = if t + w * n < m then f.coeff (t + w * n) else 0 := by
  simp only [strided, finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · split_ifs with h
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · rw [coeff_zero]
  · intro i _ hin
    split_ifs
    · rw [coeff_C_mul_X_pow, if_neg (Ne.symm hin)]
    · rw [coeff_zero]
  · intro hn
    have h1 : m ≤ n := by simpa using hn
    have h2 : ¬ (t + w * n < m) := by nlinarith
    rw [if_neg h2, coeff_zero]

lemma coeff_Phi {k : ℕ} (hk : k ≠ 0) (A : R[X]) (n : ℕ) : (Phi k A).coeff n = A.coeff n ^ k := by
  simp only [Phi, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow hk]

lemma coeff_leftMat (k v : ℕ) (G : ℕ → R[X]) (j r i : ℕ) :
    (leftMat k v G j r).coeff i = if i < v then (G r).coeff (k * i + j) else 0 := by
  simp only [leftMat, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma expand_Phi_pow (p : ℕ) [Fact p.Prime] [CharP R p] (j : ℕ) (A : R[X]) :
    expand R (p ^ j) (Phi (p ^ j) A) = A ^ (p ^ j) := by
  conv_rhs => rw [as_sum_range_C_mul_X_pow A]
  rw [sum_pow_char_pow]
  simp only [Phi, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, map_pow, expand_C, expand_X, mul_pow]
  ring

lemma sub_dvd_comp_sub (F Q1 Q2 : R[X]) : Q1 - Q2 ∣ F.comp Q1 - F.comp Q2 := by
  have h1 : F.comp Q1 = (F.map C).eval Q1 := by rw [eval_map]; rfl
  have h2 : F.comp Q2 = (F.map C).eval Q2 := by rw [eval_map]; rfl
  rw [h1, h2]
  exact sub_dvd_eval_sub Q1 Q2 _

lemma expand_comp (k : ℕ) (F Q : R[X]) : expand R k (F.comp Q) = F.comp (expand R k Q) := by
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc]

lemma expand_comp' (k : ℕ) (F Q : R[X]) : (expand R k F).comp Q = F.comp (Q ^ k) := by
  rw [expand_eq_comp_X_pow, comp_assoc, X_pow_comp]

lemma expand_dvd {k v : ℕ} {A : R[X]} (h : X ^ v ∣ A) : X ^ (k * v) ∣ expand R k A := by
  have := map_dvd (expand R k) h
  rwa [map_pow, expand_X, ← pow_mul] at this

lemma strided_decomp (f : R[X]) (m w k t : ℕ) (hw : 0 < w) (hk : 0 < k) :
    strided f m w t = ∑ r ∈ Finset.range k, X ^ r * expand R k (strided f m (w * k) (t + w * r)) := by
  ext n
  rw [coeff_interleave hk, coeff_strided f m w t hw, coeff_strided f m (w * k) _ (by positivity)]
  have h : t + w * (n % k) + w * k * (n / k) = t + w * n := by
    have := Nat.mod_add_div n k
    calc t + w * (n % k) + w * k * (n / k) = t + w * (n % k + k * (n / k)) := by ring
      _ = t + w * n := by rw [this]
  rw [h]

lemma recon {k v : ℕ} (hk : 0 < k) (P : R[X]) (hP : ∀ n, k * v ≤ n → P.coeff n = 0) :
    ∑ j ∈ Finset.range k, X ^ j * expand R k (leftMat k v (fun _ => P) j 0) = P := by
  ext n
  rw [coeff_interleave hk, coeff_leftMat]
  have h := Nat.mod_add_div n k
  split_ifs with hn
  · congr 1
    linarith
  · symm
    apply hP
    push Not at hn
    calc k * v ≤ k * (n / k) := Nat.mul_le_mul_left k hn
      _ ≤ n := Nat.mul_div_le n k

lemma main_general (p : ℕ) [Fact p.Prime] [CharP R p] (N m w j v t : ℕ) (f g : R[X])
    (hw : 0 < w) (hu : N / w = p ^ j * v) (hv : N / (w * p ^ j) = v) :
    J N m w t f g = mergeOut (p ^ j) v w (fun r => trunc (N / w) ((gamma N w g) ^ r))
      (fun c => J N m (w * p ^ j) c f g) t := by
  set k := p ^ j with hkdef
  have hk : 0 < k := by
    have := (Fact.out : p.Prime).pos
    positivity
  set u := N / w with hudef
  set γ := gamma N w g with hγ
  set γ' := gamma N (w * k) g with hγ'
  have hγ'def : γ' = trunc v (Phi (w * k) g) := by rw [hγ', gamma, hv]
  set G : ℕ → R[X] := fun r => trunc u (γ ^ r) with hG
  set S : ℕ → R[X] := fun r => strided f m (w * k) (t + w * r) with hS
  set Hc : ℕ → R[X] := fun c => J N m (w * k) c f g with hHc
  have hHc' : ∀ r, Hc (t + w * r) = trunc v ((S r).comp γ') := by
    intro r
    simp only [hHc, J, hv, hS, hγ']
  -- the RHS
  set RHS := mergeOut k v w G Hc t with hRHS
  -- Step 1: RHS = trunc u RHS
  have hR1 : trunc u RHS = RHS := by
    apply trunc_eq_self
    intro n hn
    rw [hRHS, mergeOut, coeff_interleave hk, mergeMat, coeff_trunc, if_neg]
    rw [not_lt]
    rw [hu] at hn
    exact (Nat.le_div_iff_mul_le hk).2 (by linarith)
  -- Step 2: chain of congruences
  set Q : ℕ → R[X] := fun jj => ∑ r ∈ Finset.range k, leftMat k v G jj r * Hc (t + w * r) with hQ
  set E1 := ∑ jj ∈ Finset.range k, X ^ jj * expand R k (Q jj) with hE1
  have d1 : X ^ u ∣ RHS - E1 := by
    rw [hRHS, mergeOut, hE1, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro jj _
    rw [← mul_sub, ← map_sub]
    apply Dvd.dvd.mul_left
    rw [hu]
    exact expand_dvd (dvd_trunc_sub v _)
  have hrecon : ∀ r, ∑ jj ∈ Finset.range k, X ^ jj * expand R k (leftMat k v G jj r) = G r := by
    intro r
    have := recon (k := k) (v := v) hk (G r) (by
      intro n hn
      simp only [hG]
      rw [coeff_trunc, if_neg]
      rw [hu]; omega)
    rw [← this]
    apply Finset.sum_congr rfl
    intro jj _
    congr 2
  have eE1 : E1 = ∑ r ∈ Finset.range k, G r * expand R k (Hc (t + w * r)) := by
    rw [hE1]
    simp only [hQ, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← hrecon r, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro jj _
    ring
  set E2 := ∑ r ∈ Finset.range k, γ ^ r * expand R k (Hc (t + w * r)) with hE2
  have d2 : X ^ u ∣ E1 - E2 := by
    rw [eE1, hE2, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro r _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    exact dvd_trunc_sub u _
  set E3 := ∑ r ∈ Finset.range k, γ ^ r * expand R k ((S r).comp γ') with hE3
  have d3 : X ^ u ∣ E2 - E3 := by
    rw [hE2, hE3, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro r _
    rw [← mul_sub, ← map_sub, hHc' r]
    apply Dvd.dvd.mul_left
    rw [hu]
    exact expand_dvd (dvd_trunc_sub v _)
  set E4 := ∑ r ∈ Finset.range k, γ ^ r * expand R k ((S r).comp (Phi k γ)) with hE4
  have hγdiff : X ^ v ∣ γ' - Phi k γ := by
    rw [X_pow_dvd_iff]
    intro d hd
    have hk0 : k ≠ 0 := hk.ne'
    have hw0 : w ≠ 0 := hw.ne'
    have hdu : d < u := by
      rw [hu]
      calc d < v := hd
        _ ≤ k * v := Nat.le_mul_of_pos_left v hk
    rw [coeff_sub, hγ'def, coeff_trunc, if_pos hd, coeff_Phi (by positivity), coeff_Phi hk0,
      hγ, gamma, coeff_trunc, if_pos hdu, coeff_Phi hw0, ← pow_mul, sub_self]
  have d4 : X ^ u ∣ E3 - E4 := by
    rw [hE3, hE4, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro r _
    rw [← mul_sub, ← map_sub]
    apply Dvd.dvd.mul_left
    rw [hu]
    exact expand_dvd (dvd_trans hγdiff (sub_dvd_comp_sub _ _ _))
  have eE4 : E4 = (strided f m w t).comp γ := by
    rw [hE4, strided_decomp f m w k t hw hk, sum_comp]
    apply Finset.sum_congr rfl
    intro r _
    rw [expand_comp, hkdef, expand_Phi_pow p j γ, mul_comp, X_pow_comp, expand_comp']
  have dtot : X ^ u ∣ RHS - (strided f m w t).comp γ := by
    have : RHS - (strided f m w t).comp γ = (RHS - E1) + (E1 - E2) + (E2 - E3) + (E3 - E4) := by
      rw [eE4]; ring
    rw [this]
    exact dvd_add (dvd_add (dvd_add d1 d2) d3) d4
  rw [← hR1, trunc_eq_of_dvd dtot]
  rfl

end P2M_5058956d

open P2M_5058956d in
theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : R[X]) (hf : f.degree < m) (hg : g.degree < n)
    (i j v : ℕ) (hwk : p ^ i * p ^ j ∣ Npow p n) (hu : Npow p n / p ^ i = p ^ j * v)
    (t : ℕ) (ht : t < p ^ i) :
    J (Npow p n) m (p ^ i) t f g
      = mergeOut (p ^ j) v (p ^ i)
          (fun r => trunc (Npow p n / p ^ i) ((gamma (Npow p n) (p ^ i) g) ^ r))
          (fun c => J (Npow p n) m (p ^ i * p ^ j) c f g) t := by
  have hp := (Fact.out : p.Prime).pos
  have hv : Npow p n / (p ^ i * p ^ j) = v := by
    rw [← Nat.div_div_eq_div_mul, hu, Nat.mul_div_cancel_left _ (by positivity)]
  exact main_general p (Npow p n) m (p ^ i) j v t f g (by positivity) hu hv
