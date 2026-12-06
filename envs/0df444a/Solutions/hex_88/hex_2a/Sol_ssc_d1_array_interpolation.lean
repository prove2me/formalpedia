-- Prove2me | solution 1 for ssc_d1_array_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:39.471563+00:00
-- url     : https://prove2.me/submissions/778adc2d-ef9a-46e2-8b06-677c47106e1b

import Definitions.hex_35.hex_b4.Def_SscArrayInterpolation
namespace ArrayInterpolationProof
open Ssc.D1.RingCode

private theorem addValue {B R : Type} [CommRing R] (ops : Ssc.D1.RingCode B) (read : B → R)
    (ok : ops.Correct read) (xs ys : List B) :
    readPolynomial read (addCoefficients ops xs ys)=readPolynomial read xs+readPolynomial read ys := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients,readPolynomial]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoefficients,readPolynomial]
    | cons y ys =>
      simp only [addCoefficients,readPolynomial,ih,ok.2.1,map_add]
      ring

private theorem linearValue {B R : Type} [CommRing R] (ops : Ssc.D1.RingCode B) (read : B → R)
    (ok : ops.Correct read) (a t : B) (xs : List B) :
    readPolynomial read (newtonStep ops a t xs)=Polynomial.C (read a)+
      (Polynomial.X-Polynomial.C (read t))*readPolynomial read xs := by
  have scale (ys : List B) : readPolynomial read (ys.map (fun c => ops.sub ops.zero (ops.mul t c)))=
      -(Polynomial.C (read t)*readPolynomial read ys) := by
    induction ys with
    | nil => simp [readPolynomial]
    | cons c cs ih =>
      simp only [List.map_cons,readPolynomial,ok.2.2.1,ok.1,ok.2.2.2,zero_sub,map_neg,map_mul,ih]
      ring
  unfold newtonStep
  rw [addValue ops read ok,scale,readPolynomial]
  ring

private theorem solve {A B R : Type} [CommRing R] [Nontrivial R] (ops : Ssc.D1.RingCode B)
    (read : B → R) (ok : ops.Correct read) (embed : A → B) (invDiff : A → A → B) (n : ℕ) :
    ∀ (rows : List (A × B)) (F : Polynomial R), rows.length=n →
      (F=0 ∨ F.natDegree < n) →
      rows.Pairwise (fun a b =>
        (read (embed b.1)-read (embed a.1))*read (invDiff b.1 a.1)=1) →
      (∀ v∈rows, read v.2=F.eval (read (embed v.1))) →
      readPolynomial read (interpolateRows ops embed invDiff n rows)=F := by
  classical
  induction n with
  | zero =>
    intro rows F _ bound _ _
    have zero : F=0 := bound.resolve_right (Nat.not_lt_zero _)
    simp [interpolateRows,readPolynomial,zero]
  | succ n ih =>
    intro samples F hlen bound pair values
    cases samples with
    | nil => simp at hlen
    | cons q qs =>
      have size : qs.length=n := by simpa using hlen
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp pair
      let z := read (embed q.1)
      let Q := F /ₘ (Polynomial.X-Polynomial.C z)
      let newRows := qs.map (dividedValue ops invDiff q)
      have first : read q.2=F.eval z := values q (by simp)
      have split : Polynomial.C (read q.2)+(Polynomial.X-Polynomial.C z)*Q=F := by
        rw [first,←Polynomial.modByMonic_X_sub_C_eq_C_eval]
        exact Polynomial.modByMonic_add_div _ _
      have smaller : Q=0 ∨ Q.natDegree<n := by
        by_cases h : Q=0
        · exact Or.inl h
        · right
          have fn : F≠0 := by
            intro eq
            apply h
            simp [Q,eq]
          have lt := Polynomial.degree_divByMonic_lt F (Polynomial.X-Polynomial.C z) fn (by simp)
          change Q.degree<F.degree at lt
          rw [Polynomial.degree_eq_natDegree h,Polynomial.degree_eq_natDegree fn] at lt
          have less : Q.natDegree<F.natDegree := by exact_mod_cast lt
          have old := bound.resolve_left fn
          omega
      have remains : newRows.Pairwise (fun a b =>
          (read (embed b.1)-read (embed a.1))*read (invDiff b.1 a.1)=1) := by
        simpa only [newRows,List.pairwise_map,dividedValue] using tail
      have accurate (v) (hv : v∈newRows) : read v.2=Q.eval (read (embed v.1)) := by
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
        let y := read (embed b.1)
        have eb : read b.2=F.eval y := values b (List.mem_cons_of_mem _ hb)
        have formula := congrArg (fun P : Polynomial R => P.eval y) split
        simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
          Polynomial.eval_C] at formula
        have cancel : (y-z)*read (invDiff b.1 q.1)=1 := head b hb
        change read (ops.mul (ops.sub b.2 q.2) (invDiff b.1 q.1))=Q.eval y
        rw [ok.2.2.2,ok.2.2.1,eb,←formula]
        calc
          _ = ((y-z)*read (invDiff b.1 q.1))*Q.eval y := by ring
          _ = _ := by rw [cancel,one_mul]
      have recovered := ih newRows Q (by simpa [newRows] using size) smaller remains accurate
      change readPolynomial read (newtonStep ops q.2 (embed q.1) (interpolateRows ops embed invDiff n newRows))=F
      rw [linearValue ops read ok,recovered]
      exact split
end ArrayInterpolationProof

theorem solution {A B R : Type} [CommRing R] [Nontrivial R] (ops : Ssc.D1.RingCode B) (read : B → R)
    (correct : ops.Correct read) (embed : A → B) (invDiff : A → A → B) (rows : List (A × B)) (F : Polynomial R)
    (degree : F=0 ∨ F.natDegree < rows.length)
    (inverses : rows.Pairwise (fun a b => (read (embed b.1)-read (embed a.1))*read (invDiff b.1 a.1)=1))
    (values : ∀ v∈rows, read v.2=F.eval (read (embed v.1))) :
    Ssc.D1.RingCode.readPolynomial read (Ssc.D1.RingCode.interpolate ops embed invDiff rows)=F := by
  exact ArrayInterpolationProof.solve ops read correct embed invDiff rows.length rows F rfl degree inverses values
