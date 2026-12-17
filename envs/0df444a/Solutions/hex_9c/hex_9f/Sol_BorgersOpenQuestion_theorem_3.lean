-- Prove2me | solution 1 for BorgersOpenQuestion.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:35:02.954679+00:00
-- url     : https://prove2.me/submissions/b02c04cd-5502-441d-bded-7c64e97b983a

import Theorems.hex_24.hex_cc.Thm_BorgersOpenQuestion_lemma_3
import Theorems.hex_a6.hex_2e.Thm_BorgersOpenQuestion_lemma_4
import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u
open BorgersOpenQuestion

private lemma euPure {Z : Type*} [Fintype Z] [DecidableEq Z] (v : Z → ℝ) (z : Z) :
    expectedUtility v (dirac z) = v z := by
  classical
  simp [expectedUtility, dirac, Pi.single_apply, ite_mul]

private lemma dictatorMechanism {I Z : Type*} [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {Θ : Set (I → Z → Z → Prop)} {Ω : Set (I → Z → ℝ)} {f : (I → Z → Z → Prop) → Z}
    (hd : IsDictatorial Θ f) :
    ∃ (S : I → Type u) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
      UDImplements Θ Ω f g ∧ UDInfImplements Θ Ω f g := by
  classical
  obtain ⟨d, hd⟩ := hd
  let A := ULift.{u} (Fin (Fintype.card Z))
  let e : A ≃ Z := Equiv.ulift.trans (Fintype.equivFin Z).symm
  let g (s : I → A) := dirac (e (s d))
  refine ⟨fun _ => A, fun _ => inferInstance, g, ?_⟩
  suffices H : ∀ θ ∈ Θ, ∀ v ∈ omegaAt Ω θ,
      g '' UD g v = {dirac (f θ)} ∧ g '' UDInf g v = {dirac (f θ)} from
    ⟨fun θ h v hv => (H θ h v hv).1, fun θ h v hv => (H θ h v hv).2⟩
  intro θ hθ v hv
  let t := e.symm (f θ)
  let q : I → A := fun _ => t
  have top (x : Z) (hx : x ≠ f θ) : v d x < v d (f θ) :=
    lt_of_not_ge fun h => (hd θ hθ x hx).2 ((hv.2 _ _ _).mpr h)
  have weak (x : Z) : v d x ≤ v d (f θ) := by
    by_cases h : x = f θ
    · rw [h]
    · exact (top x h).le
  have surv (k : ℕ) : ∀ i, t ∈ udk g v k i := by
    induction k with
    | zero => exact fun _ => trivial
    | succ k ih =>
      intro i
      refine ⟨ih i, ?_⟩
      rintro ⟨b, hb⟩
      have H := hb q (fun j _ => ih j)
      by_cases h : d = i
      · subst i
        simpa [g, euPure, t, not_lt_of_ge (weak (e b))] using H
      · simpa [g, Function.update_of_ne h] using H
  have unique {s : I → A} (hs : s ∈ UD g v) : g s = dirac (f θ) := by
    by_cases h : e (s d) = f θ
    · simp [g,h]
    · exact False.elim ((hs d trivial).2 ⟨t, fun r _ => by simpa [g,euPure,t] using top _ h⟩)
  have out : g q = dirac (f θ) := by simp [g,q,t]
  constructor
  · exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => unique h)
      (Set.singleton_subset_iff.mpr ⟨q, fun i _ => surv 1 i, out⟩)
  · exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h =>
      unique (fun i _ => Set.mem_iInter.mp (h i trivial) 0))
      (Set.singleton_subset_iff.mpr ⟨q, fun i _ => Set.mem_iInter.mpr fun k => surv (k+1) i, out⟩)

theorem solution {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ2 : Fintype.card Z = 2)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z) :
    (∃ (S : I → Type u) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
        UDInfImplements Θ Ω f g) ↔ IsDictatorial Θ f := by
  classical
  constructor
  · rintro ⟨S,hS,g,hg⟩
    by_contra h
    have hn (i : I) : ¬ IsDictator Θ f i := fun hi => h ⟨i,hi⟩
    choose s hs using fun i => lemma_4 hI hZ2 Θ Ω f hprob hsurj hS g hg i (hn i)
    have rect := lemma_3 hI (le_of_eq hZ2.symm) Θ Ω f hprob hsurj hdomLower hdomUpper hS g hg
    have out (z : Z) : g s = dirac z := by
      have H : g s ∈ g '' Set.pi Set.univ (fun i => Sz g i z) :=
        ⟨s,fun i _ => Set.mem_iInter.mp (hs i) z,rfl⟩
      rwa [rect] at H
    obtain ⟨x,y,hxy,_⟩ := Nat.card_eq_two_iff.mp ((Nat.card_eq_fintype_card).trans hZ2)
    have H := congrArg (fun v : Lottery Z => v.val x) ((out x).symm.trans (out y))
    simp [dirac, Pi.single_apply, hxy, hxy.symm] at H
  · intro hd
    obtain ⟨S,hS,g,_,hg⟩ := dictatorMechanism.{u} (Ω := Ω) hd
    exact ⟨S,hS,g,hg⟩
