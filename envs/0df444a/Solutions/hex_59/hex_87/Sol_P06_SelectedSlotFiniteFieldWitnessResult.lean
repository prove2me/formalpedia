-- Prove2me | solution 1 for P06_SelectedSlotFiniteFieldWitnessResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T11:57:22.646503+00:00
-- url     : https://prove2.me/submissions/8a257137-d008-42c8-b761-66f18d0f2962

import Definitions.hex_94.hex_9c.Def_P06_SelectedSlotFiniteFieldCounterwitness
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Maps

open Cardinal Polynomial MvPolynomial


private theorem eval_sub_eval_zero_mem {A ι : Type*} [CommRing A]
    [Fintype ι] [DecidableEq ι] (B : ι → A) (p : MvPolynomial ι A) :
    MvPolynomial.eval B p - MvPolynomial.eval (fun _ : ι => (0 : A)) p ∈
      Ideal.span (Set.range B) := by
  let I : Ideal A := Ideal.span (Set.range B)
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using I.add_mem hp hq
  | mul_X p i hp =>
      have hBi : B i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      have hmul : MvPolynomial.eval B p * B i ∈ I := I.mul_mem_left _ hBi
      simpa only [map_mul, MvPolynomial.eval_X, zero_mul, mul_zero, sub_zero] using hmul

private theorem boolean_relation_eval_zero {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Bool) (i : Fin n) :
    evalBoolean (R := R) a
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
        MvPolynomial (Fin n) R) = 0 := by
  simp [evalBoolean, booleanValue]

private theorem finite_boolean_ideal_eval_zero {R : Type*} [CommRing R]
    {n : ℕ} (a : Fin n → Bool) (p : MvPolynomial (Fin n) R)
    (hp : p ∈ finiteBooleanRelationIdeal n) : evalBoolean a p = 0 := by
  let φ : MvPolynomial (Fin n) R →+* R :=
    MvPolynomial.eval (fun i => booleanValue (a i))
  have hle : finiteBooleanRelationIdeal n ≤ Ideal.comap φ ⊥ := by
    rw [finiteBooleanRelationIdeal, Ideal.span_le]
    rintro q ⟨i, rfl⟩
    apply Ideal.mem_comap.mpr
    change evalBoolean (R := R) a
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
        MvPolynomial (Fin n) R) = 0
    exact boolean_relation_eval_zero a i
  have hk := Ideal.mem_comap.mp (hle hp)
  simpa [φ, evalBoolean] using hk

/-- Every finite-variable nonzero polynomial whose individual variable degrees are
smaller than the finite field cardinality has a nonzero field evaluation. -/
theorem exists_eval_ne_zero_of_degreeOf_lt_card
    {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (p : MvPolynomial (Fin n) K)
    (hdeg : ∀ i : Fin n, p.degreeOf i < Fintype.card K)
    (hp : p ≠ 0) : ∃ a : Fin n → K, MvPolynomial.eval a p ≠ 0 := by
  induction n with
  | zero =>
      let a : Fin 0 → K := Fin.elim0
      have hAlg : Function.Injective (algebraMap K K) := fun _ _ h => h
      have hinj : Function.Injective (MvPolynomial.eval a) := by
        have h := (MvPolynomial.aeval_injective_iff_of_isEmpty
          (f := fun i : Fin 0 => a i)).2 hAlg
        simpa only [MvPolynomial.aeval_eq_eval] using h
      exact ⟨a, hinj.ne hp⟩
  | succ n ih =>
      let p' : Polynomial (MvPolynomial (Fin n) K) := MvPolynomial.finSuccEquiv K n p
      have hp' : p' ≠ 0 := (MvPolynomial.finSuccEquiv K n).injective.ne hp
      obtain ⟨i, hi⟩ : ∃ i : ℕ, p'.coeff i ≠ 0 := by
        have hs := Polynomial.support_nonempty.mpr hp'
        rcases hs with ⟨i, hi⟩
        exact ⟨i, Polynomial.mem_support_iff.mp hi⟩
      have hcoeffdeg : ∀ j : Fin n, (p'.coeff i).degreeOf j < Fintype.card K := by
        intro j
        exact lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv p j i)
          (hdeg j.succ)
      obtain ⟨r, hr⟩ := ih (p'.coeff i) hcoeffdeg hi
      let q : Polynomial K := Polynomial.map (MvPolynomial.eval r) p'
      have hq : q ≠ 0 := by
        intro hz
        have hcoeff : q.coeff i = MvPolynomial.eval r (p'.coeff i) := by
          simpa [q] using MvPolynomial.coeff_eval_eq_eval_coeff r p' i
        rw [hz, Polynomial.coeff_zero] at hcoeff
        exact hr (hcoeff.symm)
      have hqdegNat : q.natDegree < Fintype.card K := by
        calc
          q.natDegree ≤ p'.natDegree := Polynomial.natDegree_map_le
          _ = p.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv p
          _ < Fintype.card K := hdeg 0
      have hqdeg : (q.natDegree : Cardinal) < #K := by
        simpa only [Cardinal.mk_fintype] using (Nat.cast_lt.mpr hqdegNat)
      obtain ⟨x, hx⟩ := q.exists_eval_ne_zero_of_natDegree_lt_card hq hqdeg
      refine ⟨Fin.cons x r, ?_⟩
      have heval := MvPolynomial.eval_eq_eval_mv_eval' r x p
      rw [heval]
      simpa [q, p'] using hx

/-- With a chosen Boolean assignment to the selected variables, a nonzero residual of
individual degrees below `|K|` has a genuine finite-field counter-evaluation. That same
nonzero residual rules out every ordinary repair using the selected Boolean relations. -/
theorem solution {K : Type*} [Field K] [Fintype K] {k m : ℕ}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) K))
    (a : Fin k → Bool)
    (hres : evalBoolean a p ≠ 0)
    (hdeg : ∀ j : Fin m, (evalBoolean a p).degreeOf j < Fintype.card K) :
    ∃ u : Fin m → K,
      MvPolynomial.eval u (evalBoolean a p) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = p := by
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_degreeOf_lt_card (evalBoolean a p) hdeg hres
  refine ⟨u, hu, ?_⟩
  intro hrepair
  let B : Fin k → MvPolynomial (Fin k) (MvPolynomial (Fin m) K) := fun i =>
    MvPolynomial.X i ^ 2 - MvPolynomial.X i
  have hdiff := eval_sub_eval_zero_mem B hrepair.choose
  have htarget : MvPolynomial.eval B hrepair.choose -
      MvPolynomial.eval (fun _ : Fin k =>
        (0 : MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) hrepair.choose = p := by
    rw [hrepair.choose_spec.2, hrepair.choose_spec.1]
    simp
  have hmem : p ∈ finiteBooleanRelationIdeal k := by
    rw [← htarget]
    simpa [finiteBooleanRelationIdeal, B] using hdiff
  exact hres (finite_boolean_ideal_eval_zero a p hmem)

#print axioms solution

