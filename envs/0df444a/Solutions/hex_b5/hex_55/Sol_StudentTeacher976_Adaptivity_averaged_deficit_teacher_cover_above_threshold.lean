-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.averaged_deficit_teacher_cover_above_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:41:43.887589+00:00
-- url     : https://prove2.me/submissions/274e83d6-769d-42b1-9980-3effa3de8ef2

import Theorems.hex_cc.hex_76.Thm_StudentTeacher976_Adaptivity_average_teacher_deficit_good_pair_degree
import Theorems.hex_a1.hex_e3.Thm_StudentTeacher976_Adaptivity_greedy_deficit_residual_cover
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.AverageThresholdTeacherCover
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

/-- Averaged actual deficits above a threshold suffice for a bounded residual cover. -/
theorem cover {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d b : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k) (hb : k-1≤b)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (haverage : ∀ V ⊆ U, b < V.card →
      V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length)) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card≤b ∧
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
  have progress : ∀V⊆U,b<V.card → ∃S:Finset Word,
      (S⊆U ∧ S.card=k-1) ∧
      k*(V\V.filter (covers S)).card≤(k-d)*V.card+d*b := by
    intro V hVU hbig
    have hbig' : k≤V.card := by omega
    obtain ⟨S,hSV,hScard,hdeg⟩ := average_teacher_deficit_good_pair_degree W f n k q d hk hq hs
      V (fun x hx => hU x (hVU hx)) hbig' (haverage V hVU hbig)
    refine ⟨S,⟨hSV.trans hVU,hScard⟩,?_⟩
    have hsum : (V\V.filter (covers S)).card+(V.filter (covers S)).card=V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    change d*(V.card-k+1)≤k*(V.filter (covers S)).card at hdeg
    have hN : V.card-k+k=V.card := Nat.sub_add_cancel hbig'
    have hK : k-d+d=k := Nat.sub_add_cancel hdk
    have hKm1 : k-1+1=k := Nat.sub_add_cancel hk
    nlinarith
  obtain ⟨A,R,hA,hlegal,hRU,hsmall,hcover⟩ := greedy_deficit_residual_cover U n k d b
    hk hd hdk hcard covers (fun S:Finset Word=>S⊆U ∧ S.card=k-1) progress
  refine ⟨A,R,hA,hlegal,hRU,hsmall,?_⟩
  intro x hx
  rcases hcover x hx with hxR|⟨S,hS,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hS,hG.2⟩
end StudentTeacher976.Adaptivity.AverageThresholdTeacherCover
end

section
open StudentTeacher976.Adaptivity
open scoped BigOperators Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q d b : ℕ) (hk : 0<k) (hq : 0<q) (hd : 0<d) (hdk : d≤k) (hb : k-1≤b)
    (hs : TupleStudentShape W n k q f) (U : Finset Word)
    (hU : ∀x∈U,x∈positiveInputs W n)
    (haverage : ∀ V ⊆ U, b < V.card →
      V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k, (k-(fixedTrace W f q (T.sort (·≤·)) k).length)) :
    ∃A : List (Finset Word),∃R : Finset Word,
      A.length≤((k-d)/d+1)*(n+1) ∧
      (∀S∈A,S⊆U ∧ S.card=k-1) ∧ R⊆U ∧ R.card≤b ∧
      ∀x∈U,x∈R ∨ ∃S∈A,GoodPair W n k q f S x := AverageThresholdTeacherCover.cover W f n k q d b hk hq hd hdk hb hs U hU haverage
end
