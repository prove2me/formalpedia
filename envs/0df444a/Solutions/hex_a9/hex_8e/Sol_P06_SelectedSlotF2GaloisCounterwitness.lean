-- Prove2me | solution 1 for P06_SelectedSlotF2GaloisCounterwitness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T14:23:55.355922+00:00
-- url     : https://prove2.me/submissions/94a7ad18-95ab-491e-a7ea-7bee1ec48357

import Definitions.hex_d3.hex_c2.Def_P06_GaloisCounterwitnessModel
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Maps

set_option autoImplicit false
open Cardinal Polynomial MvPolynomial

namespace P06GaloisCounterwitnessProof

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
      simpa only [map_mul, MvPolynomial.eval_X, zero_mul, mul_zero, sub_zero, I]
        using hmul

private theorem boolean_relation_eval_zero {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Bool) (i : Fin n) :
    evalBooleanProof a
      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := by
  simp [evalBooleanProof, evalBooleanAux]

private theorem finite_boolean_ideal_eval_zero {R : Type*} [CommRing R]
    {n : ℕ} (a : Fin n → Bool) (p : MvPolynomial (Fin n) R)
    (hp : p ∈ finiteBooleanRelationIdeal n) : evalBooleanProof a p = 0 := by
  let φ : MvPolynomial (Fin n) R →+* R :=
    MvPolynomial.eval (fun i => evalBooleanAux (a i))
  have hle : finiteBooleanRelationIdeal n ≤ Ideal.comap φ ⊥ := by
    rw [finiteBooleanRelationIdeal, Ideal.span_le]
    rintro q ⟨i, rfl⟩
    apply Ideal.mem_comap.mpr
    simpa [φ, evalBooleanProof] using boolean_relation_eval_zero (R := R) a i
  have hk := Ideal.mem_comap.mp (hle hp)
  simpa [φ, evalBooleanProof] using hk

private theorem exists_eval_ne_zero_of_degreeOf_lt_card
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
        have hcoeff : q.coeff i = MvPolynomial.eval r (p'.coeff i) := by simp [q]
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

private theorem map_nonzero_of_injective {R S : Type*} [CommSemiring R]
    [CommSemiring S] {σ : Type*} (f : R →+* S) (hf : Function.Injective f)
    (p : MvPolynomial σ R) (hp : p ≠ 0) : MvPolynomial.map f p ≠ 0 := by
  intro hmap
  apply hp
  exact (MvPolynomial.map_injective f hf) (by simpa using hmap)

private theorem degreeOf_map_of_injective {R S : Type*} [CommSemiring R]
    [CommSemiring S] {σ : Type*} [DecidableEq σ] (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial σ R) (i : σ) :
    (MvPolynomial.map f p).degreeOf i = p.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
    MvPolynomial.support_map_of_injective p hf]

private theorem evalBooleanProof_map {R S : Type*} [CommRing R] [CommRing S]
    {k : ℕ} (f : R →+* S) (p : MvPolynomial (Fin k) R)
    (a : Fin k → Bool) :
    f (evalBooleanProof a p) =
      evalBooleanProof a (MvPolynomial.map f p) := by
  unfold evalBooleanProof
  calc
    f (MvPolynomial.eval (fun i => evalBooleanAux (a i)) p) =
        MvPolynomial.eval (f ∘ fun i => evalBooleanAux (a i))
          (MvPolynomial.map f p) := MvPolynomial.map_eval f _ p
    _ = MvPolynomial.eval (fun i => evalBooleanAux (a i))
          (MvPolynomial.map f p) := by
      have hg : f ∘ (fun i => evalBooleanAux (a i)) =
          (fun i => evalBooleanAux (a i)) := by
        funext i
        cases h : a i <;> simp [evalBooleanAux, h]
      rw [hg]

/-- Reproof of the published arbitrary finite-field bridge, kept in this
    namespace because the published theorem's source is not a local module. -/
theorem baseChangeCounterwitness {K : Type*} [Field K] [Fintype K] {k m : ℕ}
    (f : ZMod 2 →+* K) (hf : Function.Injective f)
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool)
    (hres : evalBooleanProof a p ≠ 0)
    (hdeg : ∀ j : Fin m,
      (evalBooleanProof a p).degreeOf j < Fintype.card K) :
    ∃ u : Fin m → K,
      MvPolynomial.eval u
        (evalBooleanProof a (MvPolynomial.map (MvPolynomial.map f) p)) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair =
                MvPolynomial.map (MvPolynomial.map f) p := by
  let f' : MvPolynomial (Fin m) (ZMod 2) →+* MvPolynomial (Fin m) K :=
    MvPolynomial.map f
  have hres' : f' (evalBooleanProof a p) ≠ 0 :=
    map_nonzero_of_injective f hf (evalBooleanProof a p) hres
  have hres_eq : f' (evalBooleanProof a p) =
      evalBooleanProof a (MvPolynomial.map f' p) := evalBooleanProof_map f' p a
  have hdeg' : ∀ j : Fin m,
      (evalBooleanProof a (MvPolynomial.map f' p)).degreeOf j < Fintype.card K := by
    intro j
    rw [← hres_eq, degreeOf_map_of_injective f hf (evalBooleanProof a p) j]
    exact hdeg j
  obtain ⟨u, hu⟩ := exists_eval_ne_zero_of_degreeOf_lt_card
    (evalBooleanProof a (MvPolynomial.map f' p)) hdeg'
    (by simpa [hres_eq] using hres')
  refine ⟨u, hu, ?_⟩
  intro hrepair
  let pK : MvPolynomial (Fin k) (MvPolynomial (Fin m) K) := MvPolynomial.map f' p
  let B : Fin k → MvPolynomial (Fin k) (MvPolynomial (Fin m) K) := fun i =>
    MvPolynomial.X i ^ 2 - MvPolynomial.X i
  have hdiff := eval_sub_eval_zero_mem B hrepair.choose
  have htarget : MvPolynomial.eval B hrepair.choose -
      MvPolynomial.eval (fun _ : Fin k =>
        (0 : MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) hrepair.choose = pK := by
    rw [hrepair.choose_spec.2, hrepair.choose_spec.1]
    simp [pK, f']
  have hmem : pK ∈ finiteBooleanRelationIdeal k := by
    rw [← htarget]
    simpa [finiteBooleanRelationIdeal, B] using hdiff
  have hresK : evalBooleanProof a pK ≠ 0 := by
    simpa [pK, hres_eq] using hres'
  exact hresK (finite_boolean_ideal_eval_zero a pK hmem)

end P06GaloisCounterwitnessProof

noncomputable section

open MvPolynomial P06GaloisCounterwitness

theorem solution {s k m : ℕ}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool)
    (hres : evalBooleanProof a p ≠ 0)
    (hdeg : ResidualDegreeBound s (evalBooleanProof a p)) :
    ∃ u : Fin m → GaloisField 2 (s + 1),
      MvPolynomial.eval u
        (evalBooleanProof a
          (MvPolynomial.map
            (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (s + 1)))) p)) ≠ 0 ∧
      ¬ ∃ repair : RepairCandidate k m (GaloisField 2 (s + 1)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) (GaloisField 2 (s + 1))))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) (GaloisField 2 (s + 1))))) repair =
                MvPolynomial.map
                  (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (s + 1)))) p := by
  let K := GaloisField 2 (s + 1)
  letI : Finite K := inferInstance
  letI : Fintype K := Fintype.ofFinite K
  have hcardNat : Nat.card K = 2 ^ (s + 1) := by
    exact GaloisField.card 2 (s + 1) (Nat.succ_ne_zero s)
  have hcard : Fintype.card K = 2 ^ (s + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardNat
  have hf : Function.Injective (algebraMap (ZMod 2) K) := by
    exact (algebraMap (ZMod 2) K).injective
  have hdeg' : ∀ j : Fin m,
      (evalBooleanProof a p).degreeOf j < Fintype.card K := by
    intro j
    calc
      (evalBooleanProof a p).degreeOf j ≤ 2 ^ s := hdeg j
      _ < 2 ^ (s + 1) := by
        rw [pow_succ]
        have hp : 0 < 2 ^ s := Nat.pow_pos (by decide)
        omega
      _ = Fintype.card K := hcard.symm
  exact P06GaloisCounterwitnessProof.baseChangeCounterwitness
    (K := K) (algebraMap (ZMod 2) K) hf p a hres hdeg'

#print axioms _root_.solution
#check _root_.solution

example {m : ℕ} (s : ℕ)
    (p : MvPolynomial (Fin 0) (MvPolynomial (Fin m) (ZMod 2)))
    (hres : evalBooleanProof (Fin.elim0) p ≠ 0)
    (hdeg : ResidualDegreeBound s (evalBooleanProof (Fin.elim0) p)) :
    ∃ u : Fin m → GaloisField 2 (s + 1),
      MvPolynomial.eval u
        (evalBooleanProof (Fin.elim0)
          (MvPolynomial.map
            (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (s + 1)))) p)) ≠ 0 := by
  obtain ⟨u, hu, _⟩ := solution p (Fin.elim0) hres hdeg
  exact ⟨u, hu⟩

noncomputable section

example :
    ∃ u : Fin 1 → GaloisField 2 (0 + 1),
      MvPolynomial.eval u
        (evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
          (MvPolynomial.map
            (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (0 + 1))))
            (MvPolynomial.C (MvPolynomial.X 0) :
              MvPolynomial (Fin 0) (MvPolynomial (Fin 1) (ZMod 2))))) ≠ 0 := by
  have hres : evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
      (MvPolynomial.C (MvPolynomial.X 0) :
        MvPolynomial (Fin 0) (MvPolynomial (Fin 1) (ZMod 2))) ≠ 0 := by
    simp [evalBooleanProof]
  have hdeg : ResidualDegreeBound 0
      (evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
        (MvPolynomial.C (MvPolynomial.X 0) :
          MvPolynomial (Fin 0) (MvPolynomial (Fin 1) (ZMod 2)))) := by
    intro j
    fin_cases j
    simp [evalBooleanProof]
  obtain ⟨u, hu, _⟩ := solution (s := 0) _ _ hres hdeg
  exact ⟨u, hu⟩

example :
    ∃ u : Fin 0 → GaloisField 2 (1 + 1),
      MvPolynomial.eval u
        (evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
          (MvPolynomial.map
            (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (1 + 1))))
            (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 0) (ZMod 2))))) ≠ 0 ∧
      ¬ ∃ repair : RepairCandidate 0 0 (GaloisField 2 (1 + 1)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin 0) (MvPolynomial (Fin 0) (GaloisField 2 (1 + 1))))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin 0) (MvPolynomial (Fin 0) (GaloisField 2 (1 + 1))))) repair =
                MvPolynomial.map
                  (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (1 + 1))))
                  (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 0) (ZMod 2))) := by
  have hres : evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
      (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 0) (ZMod 2))) ≠ 0 := by
    simp [evalBooleanProof]
  have hdeg : ResidualDegreeBound 1
      (evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
        (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 0) (ZMod 2)))) := by
    intro j
    exact Fin.elim0 j
  exact solution (s := 1) _ _ hres hdeg

example :
    ∃ u : Fin 1 → GaloisField 2 (0 + 1),
      MvPolynomial.eval u
        (evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
          (MvPolynomial.map
            (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (0 + 1))))
            (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 1) (ZMod 2))))) ≠ 0 := by
  have hres : evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
      (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 1) (ZMod 2))) ≠ 0 := by
    simp [evalBooleanProof]
  have hdeg : ResidualDegreeBound 0
      (evalBooleanProof (Fin.elim0 : Fin 0 → Bool)
        (1 : MvPolynomial (Fin 0) (MvPolynomial (Fin 1) (ZMod 2)))) := by
    intro j
    fin_cases j
    simp [evalBooleanProof]
  obtain ⟨u, hu, _⟩ := solution (s := 0) _ _ hres hdeg
  exact ⟨u, hu⟩
