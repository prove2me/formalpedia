-- Prove2me | solution 1 for CharPSComp.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T03:50:13.241251+00:00
-- url     : https://prove2.me/submissions/b57f8f7a-880a-4eac-9613-7e1c61375064

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial CharPSComp

lemma cps_coeff_trunc {R : Type*} [CommRing R] (u : ℕ) (F : R[X]) (i : ℕ) :
    (trunc u F).coeff i = if i < u then F.coeff i else 0 := by
  simp only [trunc, finset_sum_coeff, coeff_C_mul_X_pow]
  simp [Finset.sum_ite_eq]

lemma cps_trunc_dvd {R : Type*} [CommRing R] (u : ℕ) (F : R[X]) :
    (X : R[X]) ^ u ∣ trunc u F - F := by
  rw [X_pow_dvd_iff]
  intro d hd
  simp [cps_coeff_trunc, hd]

lemma cps_trunc_eq_of_dvd {R : Type*} [CommRing R] (u : ℕ) (F G : R[X])
    (h : (X : R[X]) ^ u ∣ F - G) : trunc u F = trunc u G := by
  rw [X_pow_dvd_iff] at h
  ext i
  rw [cps_coeff_trunc, cps_coeff_trunc]
  split_ifs with hi
  · have := h i hi
    rw [coeff_sub] at this
    exact sub_eq_zero.mp this
  · rfl

lemma cps_hpow_dvd {R : Type*} [CommRing R] (N p η j : ℕ) (g : R[X]) :
    (X : R[X]) ^ (N / p ^ j) ∣ hpow N p η j g - (Phi (p ^ j) g) ^ η := by
  have h1 : hpow N p η j g - (Phi (p ^ j) g) ^ η =
      (trunc (N / p ^ j) ((gamma N (p ^ j) g) ^ η) - (gamma N (p ^ j) g) ^ η) +
      ((gamma N (p ^ j) g) ^ η - (Phi (p ^ j) g) ^ η) := by
    simp only [hpow]; ring
  rw [h1]
  refine dvd_add (cps_trunc_dvd _ _) ?_
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
  have := cps_trunc_dvd (R := R) (N / p ^ j) (Phi (p ^ j) g)
  simpa [gamma] using this

lemma cps_key {R : Type*} [CommRing R] [Nontrivial R] (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e)
    [CharP R (p ^ e)] (g : R[X]) (j b : ℕ) :
    ((Phi (p ^ j) g) ^ (p ^ (e - 1))) ^ (p ^ b) =
      expand R (p ^ b) ((Phi (p ^ (j + b)) g) ^ (p ^ (e - 1))) := by
  have hexp : expand R (p ^ b) (Phi (p ^ (j + b)) g) =
      ∑ i ∈ Finset.range (g.natDegree + 1), (C (g.coeff i ^ (p ^ j)) * X ^ i) ^ (p ^ b) := by
    simp only [Phi, map_sum, map_mul, expand_C, map_pow, expand_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, ← C_pow, ← pow_mul, mul_comm (p ^ b)]
  have hphi : Phi (p ^ j) g = ∑ i ∈ Finset.range (g.natDegree + 1), (C (g.coeff i ^ (p ^ j)) * X ^ i) := by
    simp [Phi]
  rw [map_pow, hexp, ← pow_mul, mul_comm, pow_mul, hphi]
  -- goal: ((Σ y)^(p^b))^(p^(e-1)) = (Σ y^(p^b))^(p^(e-1))
  set s := ∑ i ∈ Finset.range (g.natDegree + 1), (C (g.coeff i ^ (p ^ j)) * X ^ i : R[X]) with hs
  set s' := ∑ i ∈ Finset.range (g.natDegree + 1), (C (g.coeff i ^ (p ^ j)) * X ^ i : R[X]) ^ (p ^ b) with hs'
  haveI : CharP R[X] (p ^ e) := Polynomial.charP
  have hp0 : ((p ^ e : ℕ) : R[X]) = 0 := CharP.cast_eq_zero R[X] _
  have hnu : (p : R[X]) ∈ nonunits R[X] := by
    intro hu
    have : IsUnit (((p ^ e : ℕ)) : R[X]) := by
      rw [Nat.cast_pow]; exact hu.pow e
    rw [hp0] at this
    exact not_isUnit_zero this
  haveI : CharP (R[X] ⧸ Ideal.span ({(p : R[X])} : Set R[X])) p := CharP.quotient R[X] p hnu
  have hmod : (p : R[X]) ∣ s ^ (p ^ b) - s' := by
    have : Ideal.Quotient.mk (Ideal.span ({(p : R[X])} : Set R[X])) (s ^ (p ^ b)) =
        Ideal.Quotient.mk (Ideal.span ({(p : R[X])} : Set R[X])) s' := by
      rw [map_pow, hs, hs', map_sum, map_sum]
      haveI : ExpChar (R[X] ⧸ Ideal.span ({(p : R[X])} : Set R[X])) p := ExpChar.prime (Fact.out)
      rw [sum_pow_char_pow]
      simp [map_pow]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
    exact this
  have := dvd_sub_pow_of_dvd_sub hmod (e - 1)
  rw [Nat.sub_add_cancel he] at this
  have hz : ((p : R[X])) ^ e = 0 := by
    have := hp0; rwa [Nat.cast_pow] at this
  rw [hz, zero_dvd_iff, sub_eq_zero] at this
  exact this

theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e)
    [CharP R (p ^ e)] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (g : R[X]) (hg : g.degree < n)
    (j b : ℕ) (hjb : j + b ≤ Nat.clog p (min m n)) :
    trunc (Npow p n / p ^ j) ((hpow (Npow p n) p (p ^ (e - 1)) j g) ^ (p ^ b))
      = trunc (Npow p n / p ^ j)
          (expand R (p ^ b) (hpow (Npow p n) p (p ^ (e - 1)) (j + b) g)) := by
  have hp := (Fact.out : p.Prime)
  have hc : j + b ≤ Nat.clog p n := hjb.trans (Nat.clog_mono_right p (min_le_right _ _))
  have hu : Npow p n / p ^ j = p ^ b * (Npow p n / p ^ (j + b)) := by
    unfold Npow
    rw [Nat.pow_div (by omega) hp.pos, Nat.pow_div hc hp.pos, ← pow_add]
    congr 1; omega
  apply cps_trunc_eq_of_dvd
  set N := Npow p n
  set η := p ^ (e - 1)
  set q := p ^ b
  set A := hpow N p η j g
  set B := hpow N p η (j + b) g
  have h1 : (X : R[X]) ^ (N / p ^ j) ∣ A - (Phi (p ^ j) g) ^ η := cps_hpow_dvd _ _ _ _ _
  have h2 : (X : R[X]) ^ (N / p ^ (j + b)) ∣ B - (Phi (p ^ (j + b)) g) ^ η := cps_hpow_dvd _ _ _ _ _
  have h3 : (X : R[X]) ^ (N / p ^ j) ∣ expand R q B - expand R q ((Phi (p ^ (j + b)) g) ^ η) := by
    rw [← map_sub, hu, pow_mul]
    have := map_dvd (expand R q) h2
    rwa [map_pow, expand_X] at this
  have h4 : (X : R[X]) ^ (N / p ^ j) ∣ A ^ q - ((Phi (p ^ j) g) ^ η) ^ q :=
    h1.trans (sub_dvd_pow_sub_pow _ _ _)
  have key := cps_key (R := R) p e he g j b
  have : A ^ q - expand R q B = (A ^ q - ((Phi (p ^ j) g) ^ η) ^ q) -
      (expand R q B - expand R q ((Phi (p ^ (j + b)) g) ^ η)) := by
    rw [key]; ring
  rw [this]
  exact dvd_sub h4 h3
