-- Prove2me | solution 9 for StudentTeacher976.Adaptivity.good_pair_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:22:10.29548+00:00
-- url     : https://prove2.me/submissions/64aa4bab-720b-42a3-b535-01d6bfb1abe4

import Theorems.hex_73.hex_ec.Thm_StudentTeacher976_Adaptivity_teacher_deficit_good_pair_degree
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short
import Theorems.hex_a1.hex_e3.Thm_StudentTeacher976_Adaptivity_greedy_deficit_residual_cover
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open scoped Classical
namespace StudentTeacher976.Adaptivity.TeacherDeficitCover
private theorem words_length (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih => simp [wordsOfLength, ih, pow_succ]; omega

private theorem words_mem (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength, ih]

end StudentTeacher976.Adaptivity.TeacherDeficitCover
open StudentTeacher976.Adaptivity.TeacherDeficitCover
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
  have hcard : U.card≤2^n := by
    calc
      U.card≤(wordsOfLength n).toFinset.card := Finset.card_le_card (by
        intro x hx
        exact List.mem_toFinset.mpr ((words_mem n x).mpr ((hU x).mp hx).1))
      _≤(wordsOfLength n).length := List.toFinset_card_le _
      _=2^n := words_length n
  let G := GoodPair W n k (resource q (n*k)) f
  let covers := fun (S:Finset Word) (x:Word)=>x∉S ∧ G S x
  have progress : ∀V⊆U,k≤V.card → ∃S:Finset Word,
      (S⊆U ∧ S.card=k-1) ∧
      k*(V\V.filter (covers S)).card≤(k-1)*V.card+(k-1) := by
    intro V hVU hbig
    have hfast : ∀T⊆V,T.card=k →
        (fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length+1≤k := by
      intro T hTV hTk
      have hX : TupleShape n k (T.sort (·≤·)) := by
        refine ⟨by simp [hTk],?_⟩
        intro x hx
        exact ((hU x).mp (hVU (hTV (by simpa using hx)))).1
      have hshort := fixed_teacher_trace_short W f n k (resource q (n*k)) _ hX hshape hsolve
      convert Nat.succ_le_of_lt hshort using 1 <;> congr 6
    obtain ⟨S,hSV,hScard,hdeg⟩ := teacher_deficit_good_pair_degree W f n k
      (resource q (n*k)) 1 hk hqpos hshape V (fun x hx=>(hU x).mp (hVU hx)) hbig hfast
    refine ⟨S,⟨hSV.trans hVU,hScard⟩,?_⟩
    have hsum : (V\V.filter (covers S)).card+(V.filter (covers S)).card=V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    change 1*(V.card-k+1)≤k*(V.filter (covers S)).card at hdeg
    have hN : V.card-k+k=V.card := Nat.sub_add_cancel hbig
    have hK : k-1+1=k := Nat.sub_add_cancel hk
    nlinarith
  obtain ⟨A,R,hA,hAS,hRU,hsmall,hcover⟩ := greedy_deficit_residual_cover U n k 1 (k-1)
    hk (by omega) (by omega) hcard covers (fun S:Finset Word=>S⊆U ∧ S.card=k-1)
    (by intro V hVU hbig;simpa using progress V hVU (by omega))
  have hA' : A.length≤k*(n+1) := by simpa [Nat.sub_add_cancel hk] using hA
  have hR' : R.card<k := by omega
  refine ⟨A,R,hA',hAS,hRU,hR',?_⟩
  intro x hx
  rcases hcover x hx with hxR|⟨S,hSA,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hSA,Or.inr hG.2⟩
end
end
