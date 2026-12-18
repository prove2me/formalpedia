-- Prove2me | solution 1 for StreamDQI.lemma_C_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:22.297995+00:00
-- url     : https://prove2.me/submissions/2c0e1e44-d263-4438-8a25-ed5907f3f76d

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

open Polynomial

open StreamDQI

namespace C4Aux

/-- The exponent vector of `monoC4 r ℓ d e v`. -/
noncomputable def expo (r ℓ d : ℕ) (hr : ℓ ≤ r) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ) :
    IVar r →₀ ℕ :=
  Finsupp.single none d +
    ∑ j : Fin (ℓ + 1), Finsupp.single (some ⟨j, by have := j.isLt; omega⟩) (e j) +
    ∑ t : Fin (r - ℓ), Finsupp.single (some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩) (v t)

lemma Yvar_eq {q : ℕ} (r j : ℕ) (h : j < r + 1) :
    (Yvar r j : MvPolynomial (IVar r) (ZMod q)) = MvPolynomial.X (some ⟨j, h⟩) := by
  unfold Yvar; rw [dif_pos h]

lemma monoC4_eq {q : ℕ} (r ℓ d : ℕ) (hr : ℓ ≤ r) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ) :
    (monoC4 r ℓ d e v : MvPolynomial (IVar r) (ZMod q)) =
      MvPolynomial.monomial (expo r ℓ d hr e v) 1 := by
  unfold monoC4 expo
  have h1 : ∀ j : Fin (ℓ + 1), (Yvar r (j : ℕ) ^ e j : MvPolynomial (IVar r) (ZMod q)) =
      MvPolynomial.monomial (Finsupp.single (some ⟨j, by have := j.isLt; omega⟩) (e j)) 1 := by
    intro j
    rw [Yvar_eq r j (by have := j.isLt; omega), MvPolynomial.X_pow_eq_monomial]
  have h2 : ∀ t : Fin (r - ℓ), (Yvar r (ℓ + 1 + (t : ℕ)) ^ v t : MvPolynomial (IVar r) (ZMod q)) =
      MvPolynomial.monomial
        (Finsupp.single (some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩) (v t)) 1 := by
    intro t
    rw [Yvar_eq r (ℓ + 1 + t) (by have := t.isLt; omega), MvPolynomial.X_pow_eq_monomial]
  rw [MvPolynomial.X_pow_eq_monomial, Finset.prod_congr rfl (fun j _ => h1 j),
    Finset.prod_congr rfl (fun t _ => h2 t), ← MvPolynomial.monomial_sum_one,
    ← MvPolynomial.monomial_sum_one, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
    mul_one, mul_one]

lemma expo_none (r ℓ d : ℕ) (hr : ℓ ≤ r) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ) :
    expo r ℓ d hr e v none = d := by
  simp [expo, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma expo_some_lo (r ℓ d : ℕ) (hr : ℓ ≤ r) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ)
    (j : Fin (ℓ + 1)) :
    expo r ℓ d hr e v (some ⟨j, by have := j.isLt; omega⟩) = e j := by
  simp only [expo, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h1 : (if (none : IVar r) = some ⟨j, by have := j.isLt; omega⟩ then d else 0) = 0 := by simp
  have h2 : ∀ j' : Fin (ℓ + 1), ((some ⟨(j' : ℕ), by have := j'.isLt; omega⟩ : IVar r) =
      some ⟨j, by have := j.isLt; omega⟩) ↔ j' = j := by
    intro j'
    simp only [Option.some.injEq, Fin.mk.injEq]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have h3 : ∀ t : Fin (r - ℓ), ¬ ((some ⟨ℓ + 1 + (t : ℕ), by have := t.isLt; omega⟩ : IVar r) =
      some ⟨j, by have := j.isLt; omega⟩) := by
    intro t h
    simp only [Option.some.injEq, Fin.mk.injEq] at h
    have := j.isLt
    omega
  rw [h1, zero_add]
  simp only [h2, h3, if_false, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma expo_some_hi (r ℓ d : ℕ) (hr : ℓ ≤ r) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ)
    (t : Fin (r - ℓ)) :
    expo r ℓ d hr e v (some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩) = v t := by
  simp only [expo, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h1 : (if (none : IVar r) = some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩ then d else 0) = 0 := by
    simp
  have h2 : ∀ j : Fin (ℓ + 1), ¬ ((some ⟨(j : ℕ), by have := j.isLt; omega⟩ : IVar r) =
      some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩) := by
    intro j h
    simp only [Option.some.injEq, Fin.mk.injEq] at h
    have := j.isLt
    omega
  have h3 : ∀ t' : Fin (r - ℓ), ((some ⟨ℓ + 1 + (t' : ℕ), by have := t'.isLt; omega⟩ : IVar r) =
      some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩) ↔ t' = t := by
    intro t'
    simp only [Option.some.injEq, Fin.mk.injEq]
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; rw [h]
  rw [h1, zero_add]
  simp only [h2, h3, if_false, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

lemma expo_injective (r ℓ : ℕ) (hr : ℓ ≤ r) :
    Function.Injective (fun x : ℕ × (Fin (ℓ + 1) → ℕ) × (Fin (r - ℓ) → ℕ) =>
      expo r ℓ x.1 hr x.2.1 x.2.2) := by
  rintro ⟨d, e, v⟩ ⟨d', e', v'⟩ h
  simp only at h
  have hd : d = d' := by
    have := congrArg (fun E => E none) h
    simpa [expo_none] using this
  have he : e = e' := by
    funext j
    have := congrArg (fun E => E (some ⟨j, by have := j.isLt; omega⟩)) h
    simpa only [expo_some_lo] using this
  have hv : v = v' := by
    funext t
    have := congrArg (fun E => E (some ⟨ℓ + 1 + t, by have := t.isLt; omega⟩)) h
    simpa only [expo_some_hi] using this
  rw [hd, he, hv]

lemma monoYDeg_expo (r ℓ d : ℕ) (hr : ℓ ≤ r) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ) :
    monoYDeg (expo r ℓ d hr e v) = ∑ j, e j + absV v := by
  unfold monoYDeg absV
  simp only [expo, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_add_distrib]
  have h0 : ∑ k : Fin (r + 1), (if (none : IVar r) = some k then d else 0) = 0 := by simp
  rw [h0, zero_add]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (⟨j, by have := j.isLt; omega⟩ : Fin (r + 1))]
    · simp
    · intro k _ hk
      rw [if_neg]
      intro h
      apply hk
      simp only [Option.some.injEq] at h
      exact h.symm
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (⟨ℓ + 1 + t, by have := t.isLt; omega⟩ : Fin (r + 1))]
    · simp
    · intro k _ hk
      rw [if_neg]
      intro h
      apply hk
      simp only [Option.some.injEq] at h
      exact h.symm
    · simp

end C4Aux

open C4Aux in
theorem solution (q K r ℓ : ℕ) [Fact q.Prime] (hK : 2 ≤ K) (hℓ : 1 ≤ ℓ) (hr : ℓ ≤ r)
    (s A : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (T : Finset (Fin (r - ℓ) → ℕ))
    (hT : ∀ v ∈ T, (absV v : ℝ) ≤ A) :
    (∀ Q ∈ rectSpace q r ℓ K s T, (totalYDeg Q : ℝ) ≤ A + ((ℓ : ℝ) + 1) * s ∧
      ∀ j : Fin (r + 1), (MvPolynomial.degreeOf (some j) Q : ℝ) ≤ A + ((ℓ : ℝ) + 1) * s) ∧
    (∀ Q ∈ rectSpace q r ℓ K s T, ∀ P : (ZMod q)[X], P.natDegree ≤ K - 1 →
      ((specialize P Q).natDegree : ℝ) < ((K : ℝ) - 1) * (A + ((ℓ : ℝ) + 2) * s)) ∧
    ((Module.finrank (ZMod q) (rectSpace q r ℓ K s T) : ℝ) =
        (⌈((K : ℝ) - 1) * s⌉₊ : ℝ) * ((⌊s⌋₊ : ℝ) + 1) ^ (ℓ + 1) * (T.card : ℝ) ∧
      ((K : ℝ) - 1) * s ^ (ℓ + 2) * (T.card : ℝ) ≤
        (⌈((K : ℝ) - 1) * s⌉₊ : ℝ) * ((⌊s⌋₊ : ℝ) + 1) ^ (ℓ + 1) * (T.card : ℝ)) := by
  classical
  set B : ℝ := A + ((ℓ : ℝ) + 1) * s with hB
  have hB0 : 0 ≤ B := by positivity
  set S : Set (MvPolynomial (IVar r) (ZMod q)) :=
    {Q | ∃ (d : ℕ) (e : Fin (ℓ + 1) → ℕ) (v : Fin (r - ℓ) → ℕ), v ∈ T ∧ (∀ j, (e j : ℝ) ≤ s) ∧
      (d : ℝ) < ((K : ℝ) - 1) * s ∧ Q = monoC4 r ℓ d e v} with hS
  have hrect : rectSpace q r ℓ K s T = Submodule.span (ZMod q) S := rfl
  have hsum_e : ∀ e : Fin (ℓ + 1) → ℕ, (∀ j, (e j : ℝ) ≤ s) → (∑ j, (e j : ℝ)) ≤ ((ℓ : ℝ) + 1) * s := by
    intro e he
    calc ∑ j, (e j : ℝ) ≤ ∑ _j : Fin (ℓ + 1), s := Finset.sum_le_sum fun j _ => he j
      _ = ((ℓ : ℝ) + 1) * s := by simp
  -- Y-degrees of the generators
  have hgenY : ∀ Q ∈ S, ∀ m ∈ Q.support, (monoYDeg m : ℝ) ≤ B := by
    rintro Q ⟨d, e, v, hv, he, hd, rfl⟩ m hm
    rw [monoC4_eq r ℓ d hr e v, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.mem_singleton] at hm
    subst hm
    rw [monoYDeg_expo]
    push_cast
    have h1 := hsum_e e he
    have h2 := hT v hv
    linarith
  have hY : ∀ Q ∈ rectSpace q r ℓ K s T, ∀ m ∈ Q.support, (monoYDeg m : ℝ) ≤ B := by
    intro Q hQ
    rw [hrect] at hQ
    induction hQ using Submodule.span_induction with
    | mem x hx => exact hgenY x hx
    | zero => simp
    | add x y _ _ hx hy =>
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hx m h
      · exact hy m h
    | smul c x _ hx =>
      intro m hm
      exact hx m (MvPolynomial.support_smul hm)
  refine ⟨fun Q hQ => ⟨?_, fun j => ?_⟩, ?_, ?_, ?_⟩
  · -- total `Y`-degree
    unfold totalYDeg
    have : Q.support.sup monoYDeg ≤ ⌊B⌋₊ :=
      Finset.sup_le fun m hm => Nat.le_floor (hY Q hQ m hm)
    calc ((Q.support.sup monoYDeg : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ B := Nat.floor_le hB0
  · -- each `Y_j`-degree
    rw [MvPolynomial.degreeOf_eq_sup]
    have : Q.support.sup (fun m => m (some j)) ≤ ⌊B⌋₊ := by
      refine Finset.sup_le fun m hm => Nat.le_floor ?_
      have h1 : m (some j) ≤ monoYDeg m :=
        Finset.single_le_sum (f := fun k => m (some k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ((m (some j) : ℕ) : ℝ) ≤ (monoYDeg m : ℝ) := by exact_mod_cast h1
      exact h2.trans (hY Q hQ m hm)
    calc ((Q.support.sup (fun m => m (some j)) : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ B := Nat.floor_le hB0
  · -- degree of the specialization
    intro Q hQ P hP
    set B2 : ℝ := ((K : ℝ) - 1) * (A + ((ℓ : ℝ) + 2) * s) with hB2
    have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hB2pos : 0 < B2 := by
      rw [hB2]; apply mul_pos (by linarith); positivity
    have hPdeg : ∀ k : ℕ, ((hasseDeriv k P).natDegree : ℝ) ≤ (K : ℝ) - 1 := by
      intro k
      have h2 : (hasseDeriv k P).natDegree ≤ K - 1 :=
        ((natDegree_hasseDeriv_le P k).trans (Nat.sub_le _ _)).trans hP
      have h3 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      calc ((hasseDeriv k P).natDegree : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast h2
        _ = _ := h3
    have hYv : ∀ (j : ℕ) (h : j < r + 1), specialize P (Yvar r j) = hasseDeriv j P := by
      intro j h
      unfold specialize
      rw [Yvar_eq r j h, MvPolynomial.aeval_X]
      rfl
    have hgen : ∀ Q ∈ S, ((specialize P Q).natDegree : ℝ) < B2 := by
      rintro Q ⟨d, e, v, hv, he, hd, rfl⟩
      have hspec : specialize P (monoC4 r ℓ d e v) =
          X ^ d * (∏ j : Fin (ℓ + 1), (hasseDeriv (j : ℕ) P) ^ e j) *
            ∏ t : Fin (r - ℓ), (hasseDeriv (ℓ + 1 + (t : ℕ)) P) ^ v t := by
        have hX : specialize P (MvPolynomial.X none ^ d : MvPolynomial (IVar r) (ZMod q)) = X ^ d := by
          unfold specialize; rw [map_pow, MvPolynomial.aeval_X]; rfl
        unfold monoC4
        have hm : ∀ a b : MvPolynomial (IVar r) (ZMod q),
            specialize P (a * b) = specialize P a * specialize P b := fun a b => map_mul _ a b
        have hp : ∀ {ι : Type} (u : Finset ι) (g : ι → MvPolynomial (IVar r) (ZMod q)),
            specialize P (∏ i ∈ u, g i) = ∏ i ∈ u, specialize P (g i) := fun u g => map_prod _ g u
        have hpow : ∀ (a : MvPolynomial (IVar r) (ZMod q)) (k : ℕ),
            specialize P (a ^ k) = (specialize P a) ^ k := fun a k => map_pow _ a k
        have hb : ∏ j : Fin (ℓ + 1), specialize P (Yvar r (j : ℕ) ^ e j) =
            ∏ j : Fin (ℓ + 1), (hasseDeriv (j : ℕ) P) ^ e j :=
          Finset.prod_congr rfl fun j _ => by rw [hpow, hYv j (by have := j.isLt; omega)]
        have hc : ∏ t : Fin (r - ℓ), specialize P (Yvar r (ℓ + 1 + (t : ℕ)) ^ v t) =
            ∏ t : Fin (r - ℓ), (hasseDeriv (ℓ + 1 + (t : ℕ)) P) ^ v t :=
          Finset.prod_congr rfl fun t _ => by rw [hpow, hYv (ℓ + 1 + t) (by have := t.isLt; omega)]
        rw [hm, hm, hp, hp, hX, hb, hc]
      rw [hspec]
      have hnat : (X ^ d * (∏ j : Fin (ℓ + 1), (hasseDeriv (j : ℕ) P) ^ e j) *
            ∏ t : Fin (r - ℓ), (hasseDeriv (ℓ + 1 + (t : ℕ)) P) ^ v t).natDegree ≤
          d + ∑ j : Fin (ℓ + 1), e j * (hasseDeriv (j : ℕ) P).natDegree +
            ∑ t : Fin (r - ℓ), v t * (hasseDeriv (ℓ + 1 + (t : ℕ)) P).natDegree := by
        refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_X_pow_le d) ?_)) ?_)
        · exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => natDegree_pow_le)
        · exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun t _ => natDegree_pow_le)
      have hcast : ((X ^ d * (∏ j : Fin (ℓ + 1), (hasseDeriv (j : ℕ) P) ^ e j) *
            ∏ t : Fin (r - ℓ), (hasseDeriv (ℓ + 1 + (t : ℕ)) P) ^ v t).natDegree : ℝ) ≤
          (d : ℝ) + ∑ j : Fin (ℓ + 1), (e j : ℝ) * ((hasseDeriv (j : ℕ) P).natDegree : ℝ) +
            ∑ t : Fin (r - ℓ), (v t : ℝ) * ((hasseDeriv (ℓ + 1 + (t : ℕ)) P).natDegree : ℝ) := by
        exact_mod_cast hnat
      have h1 : ∑ j : Fin (ℓ + 1), (e j : ℝ) * ((hasseDeriv (j : ℕ) P).natDegree : ℝ) ≤
          ((K : ℝ) - 1) * (((ℓ : ℝ) + 1) * s) := by
        calc ∑ j : Fin (ℓ + 1), (e j : ℝ) * ((hasseDeriv (j : ℕ) P).natDegree : ℝ)
            ≤ ∑ j : Fin (ℓ + 1), (e j : ℝ) * ((K : ℝ) - 1) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hPdeg j) (Nat.cast_nonneg _)
          _ = ((K : ℝ) - 1) * ∑ j, (e j : ℝ) := by rw [Finset.mul_sum]; simp [mul_comm]
          _ ≤ ((K : ℝ) - 1) * (((ℓ : ℝ) + 1) * s) :=
              mul_le_mul_of_nonneg_left (hsum_e e he) (by linarith)
      have h2 : ∑ t : Fin (r - ℓ), (v t : ℝ) * ((hasseDeriv (ℓ + 1 + (t : ℕ)) P).natDegree : ℝ) ≤
          ((K : ℝ) - 1) * A := by
        calc ∑ t : Fin (r - ℓ), (v t : ℝ) * ((hasseDeriv (ℓ + 1 + (t : ℕ)) P).natDegree : ℝ)
            ≤ ∑ t : Fin (r - ℓ), (v t : ℝ) * ((K : ℝ) - 1) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hPdeg _) (Nat.cast_nonneg _)
          _ = ((K : ℝ) - 1) * (absV v : ℝ) := by
              rw [absV, Nat.cast_sum, Finset.mul_sum]; simp [mul_comm]
          _ ≤ ((K : ℝ) - 1) * A := mul_le_mul_of_nonneg_left (hT v hv) (by linarith)
      calc _ ≤ _ := hcast
        _ < ((K : ℝ) - 1) * s + ((K : ℝ) - 1) * (((ℓ : ℝ) + 1) * s) + ((K : ℝ) - 1) * A := by
            linarith
        _ = B2 := by rw [hB2]; ring
    rw [hrect] at hQ
    induction hQ using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero =>
      unfold specialize
      rw [map_zero, natDegree_zero, Nat.cast_zero]
      exact hB2pos
    | add x y _ _ hx hy =>
      have : specialize P (x + y) = specialize P x + specialize P y := map_add _ x y
      rw [this]
      calc ((specialize P x + specialize P y).natDegree : ℝ)
          ≤ (max (specialize P x).natDegree (specialize P y).natDegree : ℕ) := by
            exact_mod_cast natDegree_add_le _ _
        _ < B2 := by
            rcases le_total (specialize P x).natDegree (specialize P y).natDegree with h | h
            · rw [max_eq_right h]; exact hy
            · rw [max_eq_left h]; exact hx
    | smul c x _ hx =>
      have : specialize P (c • x) = c • specialize P x := map_smul _ c x
      rw [this]
      calc ((c • specialize P x).natDegree : ℝ) ≤ ((specialize P x).natDegree : ℝ) := by
            exact_mod_cast natDegree_smul_le c _
        _ < B2 := hx
  · -- dimension
    set I : Finset (ℕ × (Fin (ℓ + 1) → ℕ) × (Fin (r - ℓ) → ℕ)) :=
      Finset.range ⌈((K : ℝ) - 1) * s⌉₊ ×ˢ
        ((Fintype.piFinset fun _ => Finset.range (⌊s⌋₊ + 1)) ×ˢ T) with hI
    let f : I → MvPolynomial (IVar r) (ZMod q) := fun x => monoC4 r ℓ x.1.1 x.1.2.1 x.1.2.2
    have hf : f = fun x => MvPolynomial.basisMonomials (IVar r) (ZMod q)
        (expo r ℓ x.1.1 hr x.1.2.1 x.1.2.2) := by
      funext x
      simp only [f, MvPolynomial.coe_basisMonomials]
      exact monoC4_eq r ℓ _ hr _ _
    have hli : LinearIndependent (ZMod q) f := by
      rw [hf]
      exact (MvPolynomial.basisMonomials (IVar r) (ZMod q)).linearIndependent.comp _
        ((expo_injective r ℓ hr).comp Subtype.val_injective)
    have hrange : Set.range f = S := by
      ext Q
      simp only [Set.mem_range, hS, Set.mem_setOf_eq, f]
      constructor
      · rintro ⟨⟨⟨d, e, v⟩, hmem⟩, rfl⟩
        simp only [hI, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset] at hmem
        obtain ⟨hd, he, hv⟩ := hmem
        refine ⟨d, e, v, hv, fun j => ?_, Nat.lt_ceil.mp hd, rfl⟩
        have := he j
        have h2 : e j ≤ ⌊s⌋₊ := by omega
        exact (Nat.le_floor_iff hs.le).mp h2
      · rintro ⟨d, e, v, hv, he, hd, rfl⟩
        refine ⟨⟨(d, e, v), ?_⟩, rfl⟩
        simp only [hI, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
        refine ⟨Nat.lt_ceil.mpr hd, fun j => ?_, hv⟩
        have := (Nat.le_floor_iff hs.le).mpr (he j)
        omega
    have hfin : Module.finrank (ZMod q) (rectSpace q r ℓ K s T) = I.card := by
      rw [hrect, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    rw [hfin, hI, Finset.card_product, Finset.card_product, Finset.card_range,
      Fintype.card_piFinset]
    simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  · -- the volume estimate
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have h1 : ((K : ℝ) - 1) * s ≤ (⌈((K : ℝ) - 1) * s⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : s ≤ (⌊s⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one s).le
    have h3 : s ^ (ℓ + 1) ≤ ((⌊s⌋₊ : ℝ) + 1) ^ (ℓ + 1) := pow_le_pow_left₀ hs.le h2 _
    have h4 : ((K : ℝ) - 1) * s ^ (ℓ + 2) ≤
        (⌈((K : ℝ) - 1) * s⌉₊ : ℝ) * ((⌊s⌋₊ : ℝ) + 1) ^ (ℓ + 1) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul h1 h3 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h4 hT0
