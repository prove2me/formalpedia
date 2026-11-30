-- Prove2me | solution 10 for StudentTeacher976.Adaptivity.good_pair_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:25:36.733288+00:00
-- url     : https://prove2.me/submissions/0bfeb532-a09a-438a-a137-592807168a1e

import Theorems.hex_b0.hex_bd.Thm_StudentTeacher976_Adaptivity_quantitative_teacher_advice_cover
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
open scoped Classical
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent) (hf : UniformTupleStudent i f)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (U : Finset Word) (hU : ∀ x, x ∈ U ↔ x ∈ positiveInputs W n) :
    ∃ A : List (Finset Word), ∃ R : Finset Word,
      A.length ≤ k * (n + 1) ∧
      (∀ S ∈ A, S ⊆ U ∧ S.card = k - 1) ∧ R ⊆ U ∧ R.card < k ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ S ∈ A, x ∈ S ∨
        GoodPair W n k (resource q (n * k)) f S x := by
  classical
  have hk : 0<k := by
    obtain ⟨ε,hε,hb⟩ := hr.2.2.2
    have hp := (hb (max 1 (n*k)) (by omega)).1
    rw [hsize]
    exact lt_of_lt_of_le Nat.zero_lt_one hp
  have hqpos : 0<resource q (n*k) := by
    have h := hq.2.1 (max 1 (n*k)) (by omega)
    change 0<q (max 1 (n*k))
    omega
  have hfast : ∀V⊆U,V.card=k →
      (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length+1≤k := by
    intro V hVU hVk
    have hX : TupleShape n k (V.sort (·≤·)) := by
      refine ⟨by simp [hVk],?_⟩
      intro x hx
      exact ((hU x).mp (hVU (by simpa using hx))).1
    have hshort := fixed_teacher_trace_short W f n k (resource q (n*k)) _ hX hshape hsolve
    convert Nat.succ_le_of_lt hshort using 1 <;> congr 6
  obtain ⟨A,R,hA,hsets,hRU,hsmall,hcover⟩ := quantitative_teacher_advice_cover W f n k
    (resource q (n*k)) 1 hk hqpos (by omega) (by omega) hshape U
    (fun x hx=>(hU x).mp hx) hfast
  have hA' : A.length≤k*(n+1) := by simpa [Nat.sub_add_cancel hk] using hA
  refine ⟨A,R,hA',hsets,hRU,hsmall,?_⟩
  intro x hx
  rcases hcover x hx with hxR|⟨S,hS,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hS,Or.inr hG⟩
end
