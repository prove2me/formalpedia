-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.quantitative_teacher_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:25:35.475465+00:00
-- url     : https://prove2.me/submissions/88df6642-561e-4052-8fc1-f17b7fd9ecf7

import Theorems.hex_73.hex_ec.Thm_StudentTeacher976_Adaptivity_teacher_deficit_good_pair_degree
import Theorems.hex_a1.hex_e3.Thm_StudentTeacher976_Adaptivity_greedy_deficit_residual_cover
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
set_option autoImplicit false
open scoped Classical
namespace StudentTeacher976.Adaptivity.QuantitativeTeacherCover
private theorem words_length (n : ℕ) : (wordsOfLength n).length=2^n := by
  induction n with
  | zero=>simp [wordsOfLength]
  | succ n ih=>simp [wordsOfLength,ih,pow_succ];omega
private theorem words_mem (n : ℕ) (w : Word) : w∈wordsOfLength n ↔ w.length=n := by
  induction n generalizing w with
  | zero=>simp [wordsOfLength,List.length_eq_zero_iff]
  | succ n ih=>
    cases w with
    | nil=>simp [wordsOfLength]
    | cons b w=>cases b <;> simp [wordsOfLength,ih]

/-- Quantitative advice-cover existence from actual fixed-teacher trace deficits. -/
theorem cover {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (hfast : ∀V⊆U,V.card=k → (fixedTrace W f q (V.sort (·≤·)) k).length+d≤k) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card<k ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := by
  classical
  have hcard : U.card≤2^n := by
    calc
      U.card≤(wordsOfLength n).toFinset.card := Finset.card_le_card (by
        intro x hx
        exact List.mem_toFinset.mpr ((words_mem n x).mpr (hU x hx).1))
      _≤(wordsOfLength n).length := List.toFinset_card_le _
      _=2^n := words_length n
  let G := GoodPair W n k q f
  let covers := fun (S:Finset Word) (x:Word)=>x∉S ∧ G S x
  have progress : ∀V⊆U,k-1<V.card → ∃S:Finset Word,
      (S⊆U ∧ S.card=k-1) ∧
      k*(V\V.filter (covers S)).card≤(k-d)*V.card+d*(k-1) := by
    intro V hVU hbig
    have hbig' : k≤V.card := by omega
    obtain ⟨S,hSV,hScard,hdeg⟩ := teacher_deficit_good_pair_degree W f n k q d hk hq hs
      V (fun x hx=>hU x (hVU hx)) hbig'
      (fun T hTV hTk=>hfast T (hTV.trans hVU) hTk)
    refine ⟨S,⟨hSV.trans hVU,hScard⟩,?_⟩
    have hsum : (V\V.filter (covers S)).card+(V.filter (covers S)).card=V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    change d*(V.card-k+1)≤k*(V.filter (covers S)).card at hdeg
    have hN : V.card-k+k=V.card := Nat.sub_add_cancel hbig'
    have hK : k-d+d=k := Nat.sub_add_cancel hdk
    have hKm1 : k-1+1=k := Nat.sub_add_cancel hk
    nlinarith
  obtain ⟨A,R,hA,hlegal,hRU,hsmall,hcover⟩ := greedy_deficit_residual_cover U n k d (k-1)
    hk hd hdk hcard covers (fun S:Finset Word=>S⊆U ∧ S.card=k-1) progress
  refine ⟨A,R,hA,hlegal,hRU,by omega,?_⟩
  intro x hx
  rcases hcover x hx with hxR|⟨S,hS,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hS,hG.2⟩
end StudentTeacher976.Adaptivity.QuantitativeTeacherCover
end

section
open StudentTeacher976.Adaptivity
open scoped Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (hfast : ∀V⊆U,V.card=k → (fixedTrace W f q (V.sort (·≤·)) k).length+d≤k) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card<k ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := QuantitativeTeacherCover.cover W f n k q d hk hq hd hdk hs U hU hfast
end
