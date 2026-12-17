-- Prove2me | solution 1 for BorgersOpenQuestion.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:33:41.829474+00:00
-- url     : https://prove2.me/submissions/5bca2c4a-cd0d-4f66-8324-f66191989add

import Theorems.hex_dd.hex_5f.Thm_BorgersOpenQuestion_lemma_1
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

private lemma topState {I Z : Type*} [Fintype Z] [DecidableEq Z] (z : Z) :
    ∃ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ i x, θ i z x := by
  classical
  let e := Fintype.equivFin Z
  let r (x : Z) : ℕ := if x = z then Fintype.card Z else (e x).val
  have inj : Function.Injective r := by
    intro x y he
    by_cases hx : x = z <;> by_cases hy : y = z
    · exact hx.trans hy.symm
    · simp [r,hx,hy] at he
      exact False.elim ((e y).isLt.ne he.symm)
    · simp [r,hx,hy] at he
      exact False.elim ((e x).isLt.ne he)
    · exact e.injective (Fin.ext (by simpa [r,hx,hy] using he))
  let θ : I → Z → Z → Prop := fun _ x y => r y ≤ r x
  have weak : θ ∈ ordinalStates I Z := fun _ => ⟨fun _ _ => le_total _ _, fun _ _ _ h k => k.trans h⟩
  refine ⟨θ, ⟨⟨weak, fun _ _ _ _ => Iff.rfl⟩, weak, fun _ _ _ a b => inj (le_antisymm b a)⟩, ?_⟩
  intro _ x
  change r x ≤ r z
  by_cases hx : x = z
  · simp [hx]
  · simpa [r,hx] using (e x).isLt.le

private lemma pureCoord {I Z : Type*} [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {S : I → Type*} {g : ((i : I) → S i) → Lottery Z} {s : (i : I) → S i}
    {z : Z} (h : g s = dirac z) (i : I) : s i ∈ Sz g i z :=
  ⟨s, by simpa using h⟩

private lemma survives {I Z : Type*} [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {S : I → Type*} {g : ((i : I) → S i) → Lottery Z} {u : I → Z → ℝ} {z : Z}
    (htop : ∀ i x, u i x ≤ u i z) (k : ℕ) : ∀ i, Sz g i z ⊆ udk g u k i := by
  induction k with
  | zero => exact fun _ _ _ => trivial
  | succ k ih =>
    intro i a ha
    refine ⟨ih i ha, ?_⟩
    obtain ⟨s, hs⟩ := ha
    rintro ⟨b, hb⟩
    have H := hb s (fun j hj => ih j (by simpa [Function.update_of_ne hj] using pureCoord hs j))
    rw [hs, euPure] at H
    exact H.not_ge (euMax _ _ (htop i) _)

private lemma udUpdate {I Z : Type*} [DecidableEq I] [Fintype Z] {S : I → Type*}
    {g : ((i : I) → S i) → Lottery Z} {v : I → Z → ℝ} {s : ∀ i, S i} (hs : s ∈ UD g v)
    {i : I} {a : S i} (ha : a ∈ udk g v 1 i) : Function.update s i a ∈ UD g v := by
  intro j _
  by_cases h : j = i
  · subst j; simpa using ha
  · simpa [Function.update_of_ne h] using hs j trivial

private lemma bestState {I Z : Type*} [Fintype Z] [DecidableEq Z] (z w : Z) (hne : z ≠ w) :
    ∃ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ i x, θ i z x ∧ θ i x w := by
  classical
  let e := Fintype.equivFin Z
  let r (x : Z) := if x = z then Fintype.card Z + 1 else if x = w then 0 else (e x).val + 1
  have inj : Function.Injective r := by
    intro x y he
    have hx := (e x).isLt
    have hy := (e y).isLt
    by_cases h : x = z <;> by_cases k : y = z <;> by_cases l : x = w <;> by_cases m : y = w <;>
      simp_all [r] <;> first | omega | exact e.injective (Fin.ext he)
  let θ : I → Z → Z → Prop := fun _ x y => r y ≤ r x
  have weak : θ ∈ ordinalStates I Z := fun _ => ⟨fun _ _ => le_total _ _, fun _ _ _ h k => k.trans h⟩
  refine ⟨θ, ⟨⟨weak, fun _ _ _ _ => Iff.rfl⟩, weak, fun _ _ _ a b => inj (le_antisymm b a)⟩, ?_⟩
  intro _ x
  change r x ≤ r z ∧ r w ≤ r x
  have hx := (e x).isLt
  simp [r,hne.symm]
  split_ifs <;> omega

theorem solution {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (himpl : UDImplements Θ Ω f g) :
    ∀ (i : I) (z z' : Z), z ≠ z' → Sz g i z ⊆ Sz g i z' →
      Sz g i z = Sz g i z' ∧ Sz g i z' = Set.univ := by
  classical
  intro i z w hne incl
  have rect := lemma_1 hI hZ Θ Ω f hprob hsurj hdomLower hdomUpper hS g himpl
  obtain ⟨θ, hθ, hzw⟩ := bestState (I := I) z w hne
  obtain ⟨v, hv⟩ := hprob.2.2 θ (hdomLower hθ)
  have ht i x := (hv.2 z x i).mp (hzw i x).1
  have hw i x := (hv.2 x w i).mp (hzw i x).2
  have img := himpl θ (hdomLower hθ) v hv
  obtain ⟨s, hs, hgz⟩ : dirac z ∈ g '' Set.pi Set.univ (fun j => Sz g j z) := by rw [rect]; rfl
  have hsur : s ∈ UD g v := fun j _ => survives ht 1 j (hs j trivial)
  have eq : dirac z ∈ g '' UD g v := ⟨s, hsur, hgz⟩
  rw [img] at eq
  have memsz {a : S i} (ha : a ∈ udk g v 1 i) : a ∈ Sz g i z := by
    have hg := Set.mem_image_of_mem g (udUpdate hsur ha)
    rw [img] at hg
    exact ⟨s, (Set.mem_singleton_iff.mp hg).trans (Set.mem_singleton_iff.mp eq).symm⟩
  obtain ⟨t, ht', _⟩ : dirac w ∈ g '' Set.pi Set.univ (fun j => Sz g j w) := by rw [rect]; rfl
  let V (a : S i) := expectedUtility (v i) (g (Function.update t i a))
  letI := Fintype.ofFinite (S i)
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ V ⟨t i, Finset.mem_univ _⟩
  have best (a : S i) (h : ∀ c, V c ≤ V a) : a ∈ udk g v 1 i := by
    refine ⟨trivial, ?_⟩
    rintro ⟨c, hc⟩
    exact (hc t (fun _ _ => trivial)).not_ge (h c)
  have hbw := incl (memsz (best b (fun c => hb c (Finset.mem_univ _))))
  have hin : Function.update t i b ∈ Set.pi Set.univ (fun j => Sz g j w) := by
    intro j _
    by_cases h : j = i
    · subst j; simpa using hbw
    · simpa [Function.update_of_ne h] using ht' j trivial
  have out := Set.mem_image_of_mem g hin
  rw [rect] at out
  have Vb : V b = v i w := by simp [V, Set.mem_singleton_iff.mp out, euPure]
  have allbest (a : S i) : V b ≤ V a := by
    rw [Vb]
    let y := g (Function.update t i a)
    calc
      _ = ∑ x, y.val x * v i w := by rw [← Finset.sum_mul, y.property.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw i x) (y.property.1 x)
  have full (a : S i) := memsz (best a fun c => (hb c (Finset.mem_univ _)).trans (allbest a))
  exact ⟨Set.Subset.antisymm incl fun a _ => full a, Set.eq_univ_of_forall fun a => incl (full a)⟩
