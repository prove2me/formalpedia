-- Prove2me | solution 1 for BorgersOpenQuestion.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:35:34.081765+00:00
-- url     : https://prove2.me/submissions/2556fa41-4941-49a4-9c84-093ff36b2b7d

import Theorems.hex_dd.hex_5f.Thm_BorgersOpenQuestion_lemma_1
import Theorems.hex_81.hex_09.Thm_BorgersOpenQuestion_lemma_2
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

private lemma euMax {Z : Type*} [Fintype Z] (v : Z → ℝ) (z : Z) (h : ∀ x, v x ≤ v z)
    (y : Lottery Z) : expectedUtility v y ≤ v z := by
  calc
    _ ≤ ∑ x, y.val x * v z := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (y.property.1 x)
    _ = _ := by rw [← Finset.sum_mul, y.property.2, one_mul]

private lemma udUpdate {I Z : Type*} [DecidableEq I] [Fintype Z] {S : I → Type*}
    {g : ((i : I) → S i) → Lottery Z} {v : I → Z → ℝ} {s : ∀ i, S i} (hs : s ∈ UD g v)
    {i : I} {a : S i} (ha : a ∈ udk g v 1 i) : Function.update s i a ∈ UD g v := by
  intro j _
  by_cases h : j = i
  · subst j; simpa using ha
  · simpa [Function.update_of_ne h] using hs j trivial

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
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z) :
    (∃ (S : I → Type u) (_ : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z),
        UDImplements Θ Ω f g) ↔ IsDictatorial Θ f := by
  classical
  constructor
  · rintro ⟨S,hS,g,hg⟩
    have rect := lemma_1 hI hZ Θ Ω f hprob hsurj hdomLower hdomUpper hS g hg
    have incl := lemma_2 hI hZ Θ Ω f hprob hsurj hdomLower hdomUpper hS g hg
    by_contra h
    have full (i : I) (w : Z) : Sz g i w = Set.univ := by
      have hn : ¬ IsDictator Θ f i := fun hi => h ⟨i,hi⟩
      unfold IsDictator at hn
      push_neg at hn
      obtain ⟨θ,hθ,x,hx,hnot⟩ := hn
      obtain ⟨v,hv⟩ := hprob.2.2 θ hθ
      obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (v i) ⟨x,Finset.mem_univ _⟩
      have htop (y : Z) := hz y (Finset.mem_univ _)
      have neq : z ≠ f θ := by
        rintro rfl
        have pref := (hv.2 _ _ _).mpr (htop x)
        exact hx ((hdomUpper hθ).2 _ _ i (by by_contra hn'; exact hnot ⟨pref,hn'⟩) pref)
      have img := hg θ hθ v hv
      obtain ⟨s,hs,_⟩ : dirac (f θ) ∈ g '' UD g v := by rw [img]; rfl
      have sub : Sz g i z ⊆ Sz g i (f θ) := by
        rintro a ⟨r,hr⟩
        have ha : a ∈ udk g v 1 i := by
          refine ⟨trivial, ?_⟩
          rintro ⟨b,hb⟩
          have H := hb r (fun _ _ => trivial)
          rw [hr,euPure] at H
          exact H.not_ge (euMax _ _ htop _)
        have out := Set.mem_image_of_mem g (udUpdate hs ha)
        rw [img] at out
        exact ⟨s,out⟩
      have hf := (incl i z (f θ) neq sub).2
      by_cases he : w = f θ
      · rwa [he]
      · exact (incl i w (f θ) he (by rw [hf]; exact Set.subset_univ _)).1.trans hf
    haveI : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,y,hxy⟩ := exists_pair_ne Z
    obtain ⟨s,hs,hsx⟩ : dirac x ∈ g '' Set.pi Set.univ (fun i => Sz g i x) := by rw [rect]; rfl
    have H : g s ∈ g '' Set.pi Set.univ (fun i => Sz g i y) :=
      ⟨s,fun i _ => by change s i ∈ Sz g i y; rw [full]; trivial,rfl⟩
    rw [rect] at H
    have E := congrArg (fun v : Lottery Z => v.val x) (hsx.symm.trans (Set.mem_singleton_iff.mp H))
    simp [dirac,Pi.single_apply,hxy,hxy.symm] at E
  · intro hd
    obtain ⟨S,hS,g,hg,_⟩ := dictatorMechanism.{u} (Ω := Ω) hd
    exact ⟨S,hS,g,hg⟩
