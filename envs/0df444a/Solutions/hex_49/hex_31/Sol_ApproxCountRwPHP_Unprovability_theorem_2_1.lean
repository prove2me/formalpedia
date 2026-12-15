-- Prove2me | solution 1 for ApproxCountRwPHP.Unprovability.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:01:36.000854+00:00
-- url     : https://prove2.me/submissions/1a46c326-45af-4f1f-b3ce-36e791fb65aa

import Definitions.hex_d5.hex_a8.Def_ApproxCountRwPHP_Unprovability_HerbrandSyntax

open FirstOrder FirstOrder.Language

namespace ApproxCountRwPHP.Unprovability

lemma realize_conj {L : Language} {M : Type*} [L.Structure M] (xs : List L.Sentence) :
    M ⊨ conjunction xs ↔ ∀ x ∈ xs, M ⊨ x := by
  induction xs with
  | nil => simp [conjunction, Sentence.realize_top]
  | cons x xs ih =>
    simp only [conjunction, List.foldr_cons] at ih ⊢
    rw [Sentence.realize_inf, ih]; simp

lemma realize_disj {L : Language} {M : Type*} [L.Structure M] (xs : List L.Sentence) :
    M ⊨ disjunction xs ↔ ∃ x ∈ xs, M ⊨ x := by
  induction xs with
  | nil => simp [disjunction]
  | cons x xs ih =>
    simp only [disjunction, List.foldr_cons] at ih ⊢
    rw [Sentence.realize_sup, ih]; simp

lemma realize_ground {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) (ts : Fin n → L.Term Empty) :
    M ⊨ groundSubstitution φ ts ↔ φ.Realize (default : Empty → M) (fun i => (ts i).realize (default : Empty → M)) := by
  unfold groundSubstitution
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
    BoundedFormula.realize_toFormula]
  have h1 : (fun a => (Sum.elim (Empty.elim : Empty → L.Term Empty) ts a).realize
      (default : Empty → M)) ∘ Sum.inl = (default : Empty → M) := by
    funext a; exact a.elim
  have h2 : (fun a => (Sum.elim (Empty.elim : Empty → L.Term Empty) ts a).realize
      (default : Empty → M)) ∘ Sum.inr = fun i => (ts i).realize default := by
    funext a; rfl
  rw [h1, h2]

lemma exists_fin_cover {α I : Type*} (f : I → α) (s : Set α) (hs : s.Finite)
    (h : s ⊆ Set.range f) : ∃ (m : ℕ) (g : Fin m → I), ∀ x ∈ s, ∃ j, f (g j) = x := by
  classical
  choose c hc using fun x : s => h x.2
  let F := hs.toFinset
  refine ⟨F.card, fun j => c ⟨((F.equivFin).symm j).1, hs.mem_toFinset.1 ((F.equivFin).symm j).2⟩, ?_⟩
  intro x hx
  refine ⟨F.equivFin ⟨x, hs.mem_toFinset.2 hx⟩, ?_⟩
  simp [hc]

lemma univ_form {L : Language} {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsUniversal) : ∃ (m : ℕ) (ψ : L.BoundedFormula α m), ψ.IsQF ∧ ψ.alls = φ.alls := by
  induction h with
  | of_isQF h => exact ⟨_, _, h, rfl⟩
  | all _ ih => exact ih


lemma isQF_onBF {L L' : Language} (g : L →ᴸ L') {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsQF) : (g.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 => exact ih1.imp ih2

lemma key {K : Language} (T : K.Theory) [T.IsUniversal]
    [Nonempty K.Constants] (p k : ℕ) (χ : K[[Fin p]].BoundedFormula Empty k)
    (hχ : χ.IsQF)
    (hproof : (K.lhomWithConstants (Fin p)).onTheory T ⊨ᵇ χ.exs)
    (M : Type*) [Nonempty M] [K[[Fin p]].Structure M]
    (hA : ∀ (a : UniversalAxiom T) (s : Fin a.variableCount → K[[Fin p]].Term Empty),
      M ⊨ axiomGroundInstance a s) :
    ∃ ts : Fin k → K[[Fin p]].Term Empty, M ⊨ groundSubstitution χ ts := by
  classical
  let L := K[[Fin p]]
  let S : L.Substructure M := Substructure.closure L (∅ : Set M)
  have hterm : ∀ x : S, ∃ t : L.Term Empty, t.realize (default : Empty → M) = (x : M) := by
    intro x
    obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.1 x.2
    refine ⟨t.relabel (fun a => (a.2 : False).elim), ?_⟩
    rw [Term.realize_relabel, ← ht]
    congr 1
    funext a; exact (a.2 : False).elim
  haveI : Nonempty S := by
    let c : L.Constants := (K.lhomWithConstants (Fin p)).onFunction (Classical.arbitrary K.Constants)
    exact ⟨⟨_, Substructure.constants_mem (L := L) (S := S) c⟩⟩
  letI : K.Structure S := (K.lhomWithConstants (Fin p)).reduct S
  haveI : (K.lhomWithConstants (Fin p)).IsExpansionOn S := LHom.isExpansionOn_reduct _ _
  haveI hS : S ⊨ (K.lhomWithConstants (Fin p)).onTheory T := by
    rw [Theory.model_iff]
    intro φ hφ
    obtain ⟨φ₀, h0, rfl⟩ := LHom.mem_onTheory.1 hφ
    rw [LHom.realize_onSentence]
    obtain ⟨m, ψ, hψ, hψφ⟩ := univ_form (Theory.IsUniversal.isUniversal_of_mem h0)
    have hmem : ψ.alls ∈ T := by
      have : ψ.alls = φ₀ := hψφ
      rw [this]; exact h0
    let a : UniversalAxiom T := ⟨m, ψ, hψ, hmem⟩
    have : ψ.alls = φ₀ := hψφ
    rw [← this, Sentence.Realize, BoundedFormula.realize_alls]
    intro xs
    choose ts hts using fun i => hterm (xs i)
    have h1 := hA a ts
    rw [axiomGroundInstance, realize_ground] at h1
    rw [← LHom.realize_onBoundedFormula (K.lhomWithConstants (Fin p)) ψ]
    rw [← (isQF_onBF (K.lhomWithConstants (Fin p)) hψ).realize_embedding S.subtype]
    convert h1 using 2
    exact (hts _).symm
  have hex := hproof.realize_sentence S
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hex
  obtain ⟨xs, hxs⟩ := hex
  choose ts hts using fun i => hterm (xs i)
  refine ⟨ts, ?_⟩
  rw [realize_ground]
  rw [← hχ.realize_embedding S.subtype] at hxs
  convert hxs using 2
  exact hts _


end ApproxCountRwPHP.Unprovability

open ApproxCountRwPHP.Unprovability

theorem solution (K : Language) (T : K.Theory) [T.IsUniversal]
    [Nonempty K.Constants] (p k : ℕ) (χ : K[[Fin p]].BoundedFormula Empty k)
    (hχ : χ.IsQF)
    (hproof : (K.lhomWithConstants (Fin p)).onTheory T ⊨ᵇ χ.exs) :
    ∃ (m r : ℕ) (axioms : Fin m → UniversalAxiom T)
      (ss : (j : Fin m) → Fin (axioms j).variableCount → K[[Fin p]].Term Empty)
      (ts : Fin r → Fin k → K[[Fin p]].Term Empty),
      (∅ : K[[Fin p]].Theory) ⊨ᵇ
        ((conjunction (List.ofFn (fun j => axiomGroundInstance (axioms j) (ss j)))).imp
          (disjunction (List.ofFn (fun i => groundSubstitution χ (ts i))))) := by
  classical
  let f1 : (Σ a : UniversalAxiom T, (Fin a.variableCount → K[[Fin p]].Term Empty)) →
      K[[Fin p]].Sentence := fun x => axiomGroundInstance x.1 x.2
  let f2 : (Fin k → K[[Fin p]].Term Empty) → K[[Fin p]].Sentence :=
    fun t => (groundSubstitution χ t).not
  let Sg : K[[Fin p]].Theory := Set.range f1 ∪ Set.range f2
  have hunsat : ¬ Sg.IsSatisfiable := by
    rintro ⟨N⟩
    haveI : Nonempty N := inferInstance
    obtain ⟨ts, hts⟩ := key T p k χ hχ hproof N (fun a s => by
      have : f1 ⟨a, s⟩ ∈ Sg := Or.inl ⟨_, rfl⟩
      exact Theory.realize_sentence_of_mem Sg this)
    have : f2 ts ∈ Sg := Or.inr ⟨_, rfl⟩
    have h2 := Theory.realize_sentence_of_mem Sg this (M := N)
    exact h2 hts
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hunsat
  push_neg at hunsat
  obtain ⟨T0, hT0, hT0u⟩ := hunsat
  obtain ⟨m, g1, hg1⟩ := exists_fin_cover f1 {x | x ∈ T0 ∧ x ∈ Set.range f1}
    (T0.finite_toSet.subset (fun x hx => hx.1)) (fun x hx => hx.2)
  obtain ⟨r, g2, hg2⟩ := exists_fin_cover f2 {x | x ∈ T0 ∧ x ∈ Set.range f2}
    (T0.finite_toSet.subset (fun x hx => hx.1)) (fun x hx => hx.2)
  refine ⟨m, r, fun j => (g1 j).1, fun j => (g1 j).2, g2, ?_⟩
  rw [Theory.models_sentence_iff]
  intro N
  rw [Sentence.realize_imp]
  intro hc
  by_contra hd
  rw [realize_conj] at hc
  rw [realize_disj] at hd
  apply hT0u
  have hmod : N ⊨ (T0 : K[[Fin p]].Theory) := by
    rw [Theory.model_iff]
    intro x hx
    have hx' : x ∈ Sg := hT0 hx
    rcases hx' with h | h
    · obtain ⟨j, hj⟩ := hg1 x ⟨hx, h⟩
      rw [← hj]
      have := hc (f1 (g1 j)) (by
        rw [List.mem_ofFn]; exact ⟨j, rfl⟩)
      exact this
    · obtain ⟨j, hj⟩ := hg2 x ⟨hx, h⟩
      rw [← hj]
      simp only [f2, Sentence.realize_not]
      intro h3
      exact hd ⟨groundSubstitution χ (g2 j), by rw [List.mem_ofFn]; exact ⟨j, rfl⟩, h3⟩
  exact Theory.Model.isSatisfiable N

