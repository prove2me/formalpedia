-- Prove2me | solution 1 for KunenZF.reinhardt_critical_seq_measurable
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-28T07:31:33.986639+00:00
-- url     : https://prove2.me/submissions/12d1f4aa-5870-457b-b99b-ce8b95555fbf

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical
import Theorems.hex_b0.hex_79.Thm_KunenZF_nontrivial_moves_ordinal_nonempty

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace KunenZFCritProof

/-! ### Part 1: Generic `freeVarFinset`, `Safe`/`SafeJ`, and variable hygiene -/

private lemma realize_congr_freeVar {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {α : Type*} [DecidableEq α] {φ : L.Formula α} {v₁ v₂ : α → M}
    (h : ∀ a ∈ φ.freeVarFinset, v₁ a = v₂ a) :
    φ.Realize v₁ ↔ φ.Realize v₂ := by
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun a : φ.freeVarFinset => v₁ a.1) (xs := default) v₁ (fun _ => rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun a : φ.freeVarFinset => v₁ a.1) (xs := default) v₂ (fun a => h a.1 a.2)
  exact h1.symm.trans h2

private lemma varFinsetLeft_relabel_sumMap_id {L : FirstOrder.Language} {α : Type*}
    [DecidableEq α] {m n : ℕ} (f : Fin m → Fin n) (t : L.Term (α ⊕ Fin m)) :
    (t.relabel (Sum.map id f)).varFinsetLeft = t.varFinsetLeft := by
  induction t with
  | var x => cases x <;> simp [Term.relabel, Term.varFinsetLeft]
  | func g ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft]
    exact Finset.biUnion_congr rfl fun i _ => ih i

private lemma freeVarFinset_castLE {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).freeVarFinset = φ.freeVarFinset := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, varFinsetLeft_relabel_sumMap_id]
  | rel R ts =>
    simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset, Function.comp_apply]
    exact Finset.biUnion_congr rfl fun i _ => varFinsetLeft_relabel_sumMap_id _ (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ih₁ h, ih₂ h]
  | all φ ih =>
    simp [BoundedFormula.castLE, BoundedFormula.freeVarFinset, ih (Nat.succ_le_succ h)]

private lemma mem_varFinsetLeft_relabelAux {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {k l : ℕ} (g : α → β ⊕ Fin k) (t : L.Term (α ⊕ Fin l))
    {v : β} (hv : v ∈ (t.relabel (BoundedFormula.relabelAux g l)).varFinsetLeft) :
    ∃ a ∈ t.varFinsetLeft, g a = Sum.inl v := by
  induction t with
  | var x =>
    cases x with
    | inl a =>
      simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl] at hv
      cases hga : g a with
      | inl b =>
        rw [hga] at hv
        simp only [Equiv.sumAssoc_apply_inl_inl, Sum.map_inl, id_eq, Term.varFinsetLeft,
          Finset.mem_singleton] at hv
        exact ⟨a, by simp [Term.varFinsetLeft], by rw [hga, hv]⟩
      | inr i =>
        rw [hga] at hv
        simp [Term.varFinsetLeft] at hv
    | inr j =>
      simp [Term.relabel, BoundedFormula.relabelAux, Term.varFinsetLeft] at hv
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    obtain ⟨a, ha, hga⟩ := ih i hi
    exact ⟨a, ⟨i, ha⟩, hga⟩

private lemma mem_freeVarFinset_relabel {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {k n : ℕ} (g : α → β ⊕ Fin k) (φ : L.BoundedFormula α n)
    {v : β} (hv : v ∈ (φ.relabel g).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, g a = Sum.inl v := by
  induction φ with
  | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel] at hv
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g t₁ h₁
      exact ⟨a, Or.inl ha, hga⟩
    · obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g t₂ h₂
      exact ⟨a, Or.inr ha, hga⟩
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    obtain ⟨a, ha, hga⟩ := mem_varFinsetLeft_relabelAux g (ts i) hi
    exact ⟨a, ⟨i, ha⟩, hga⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · obtain ⟨a, ha, hga⟩ := ih₁ h₁
      exact ⟨a, Or.inl ha, hga⟩
    · obtain ⟨a, ha, hga⟩ := ih₂ h₂
      exact ⟨a, Or.inr ha, hga⟩
  | all φ ih =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      freeVarFinset_castLE] at hv ⊢
    exact ih hv

private lemma freeVarFinset_alls {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} (φ : L.BoundedFormula α n) : φ.alls.freeVarFinset = φ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih φ.all

private lemma freeVarFinset_exs {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} (φ : L.BoundedFormula α n) : φ.exs.freeVarFinset = φ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BoundedFormula.exs (∼(∀' ∼φ))).freeVarFinset = φ.freeVarFinset
    rw [ih]
    simp

private lemma mem_freeVarFinset_iAlls {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Finite β] (φ : L.Formula (α ⊕ β))
    {v : α} (hv : v ∈ (Formula.iAlls β φ).freeVarFinset) :
    Sum.inl v ∈ φ.freeVarFinset := by
  simp only [Formula.iAlls, freeVarFinset_alls] at hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel _ φ hv
  cases a with
  | inl x =>
    simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hga
    rwa [hga] at ha
  | inr y => simp at hga

private lemma mem_freeVarFinset_iExs {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Finite β] (φ : L.Formula (α ⊕ β))
    {v : α} (hv : v ∈ (Formula.iExs β φ).freeVarFinset) :
    Sum.inl v ∈ φ.freeVarFinset := by
  simp only [Formula.iExs, freeVarFinset_exs] at hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel _ φ hv
  cases a with
  | inl x =>
    simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at hga
    rwa [hga] at ha
  | inr y => simp at hga

private lemma mem_freeVarFinset_formula_relabel {L : FirstOrder.Language} {α β : Type*}
    [DecidableEq α] [DecidableEq β] (g : α → β) (φ : L.Formula α)
    {v : β} (hv : v ∈ (Formula.relabel g φ).freeVarFinset) :
    ∃ a ∈ φ.freeVarFinset, g a = v := by
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_relabel (Sum.inl ∘ g) φ hv
  exact ⟨a, ha, Sum.inl.inj hga⟩

private lemma mem_varFinsetLeft_onTerm {L L' : FirstOrder.Language} (f : L →ᴸ L')
    {α : Type*} [DecidableEq α] {n : ℕ} (t : L.Term (α ⊕ Fin n))
    {v : α} (hv : v ∈ (f.onTerm t).varFinsetLeft) : v ∈ t.varFinsetLeft := by
  induction t with
  | var x =>
    cases x with
    | inl a => simpa [LHom.onTerm, Term.varFinsetLeft] using hv
    | inr i => simp [LHom.onTerm, Term.varFinsetLeft] at hv
  | func g ts ih =>
    simp only [LHom.onTerm, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, ih i hi⟩

private lemma mem_freeVarFinset_onBoundedFormula {L L' : FirstOrder.Language} (f : L →ᴸ L')
    {α : Type*} [DecidableEq α] {n : ℕ} (φ : L.BoundedFormula α n)
    {v : α} (hv : v ∈ (f.onBoundedFormula φ).freeVarFinset) : v ∈ φ.freeVarFinset := by
  induction φ with
  | falsum => simp [LHom.onBoundedFormula] at hv
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · exact Or.inl (mem_varFinsetLeft_onTerm f t₁ h₁)
    · exact Or.inr (mem_varFinsetLeft_onTerm f t₂ h₂)
  | rel R ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, mem_varFinsetLeft_onTerm f (ts i) hi⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, BoundedFormula.freeVarFinset, Finset.mem_union] at hv ⊢
    rcases hv with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | all φ ih =>
    simp only [LHom.onBoundedFormula, BoundedFormula.freeVarFinset] at hv ⊢
    exact ih hv

private lemma mem_freeVarFinset_all {x : ℕ} {φ : SFormula} {v : ℕ}
    (hv : v ∈ (all x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iAlls _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_ex {x : ℕ} {φ : SFormula} {v : ℕ}
    (hv : v ∈ (ex x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iExs _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_allJ {x : ℕ} {φ : SFormulaJ} {v : ℕ}
    (hv : v ∈ (allJ x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iAlls _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_exJ {x : ℕ} {φ : SFormulaJ} {v : ℕ}
    (hv : v ∈ (exJ x φ).freeVarFinset) : v ∈ φ.freeVarFinset ∧ v ≠ x := by
  have h1 := mem_freeVarFinset_iExs _ hv
  obtain ⟨a, ha, hga⟩ := mem_freeVarFinset_formula_relabel _ φ h1
  by_cases hax : a = x
  · simp [hax] at hga
  · simp only [hax, ↓reduceIte, Sum.inl.injEq] at hga
    subst hga; exact ⟨ha, hax⟩

private lemma mem_freeVarFinset_mem {x y v : ℕ} (hv : v ∈ (mem x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [mem, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_eq {x y v : ℕ} (hv : v ∈ (eq x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [eq, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_singleton] at hv
  exact hv

private lemma mem_freeVarFinset_memJ {x y v : ℕ} (hv : v ∈ (memJ x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [memJ, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_eqJ {x y v : ℕ} (hv : v ∈ (eqJ x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [eqJ, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_singleton] at hv
  exact hv

private lemma mem_freeVarFinset_jEq {x y v : ℕ}
    (hv : v ∈ (Term.equal (jTerm x) (Term.var y)).freeVarFinset) : v = x ∨ v = y := by
  simp only [jTerm, Term.equal, Term.bdEqual, Term.relabel, BoundedFormula.freeVarFinset,
    Finset.mem_union, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hv
  rcases hv with ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h

noncomputable def jMemVar (x y : ℕ) : SFormulaJ :=
  Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2) (jTerm x) (Term.var y)

noncomputable def varMemJ (x y : ℕ) : SFormulaJ :=
  Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2) (Term.var x) (jTerm y)

private lemma mem_freeVarFinset_jMemVar {x y v : ℕ} (hv : v ∈ (jMemVar x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [jMemVar, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [jTerm, Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_varMemJ {x y v : ℕ} (hv : v ∈ (varMemJ x y).freeVarFinset) :
    v = x ∨ v = y := by
  simp only [varMemJ, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 => simp [Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inl hmem
  | 1 => simp [jTerm, Term.relabel, Term.varFinsetLeft] at hmem; exact Or.inr hmem
  | _ + 2 => omega

private lemma mem_freeVarFinset_not {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ : L.BoundedFormula α n} {v : α} (hv : v ∈ (∼φ).freeVarFinset) :
    v ∈ φ.freeVarFinset := by
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_inf {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⊓ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  change v ∈ (φ.imp ψ.not).not.freeVarFinset at hv
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_sup {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⊔ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  change v ∈ (φ.not.imp ψ).freeVarFinset at hv
  simpa [BoundedFormula.not] using hv

private lemma mem_freeVarFinset_imp {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⟹ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  simpa [BoundedFormula.freeVarFinset] using hv

private lemma mem_freeVarFinset_iff {L : FirstOrder.Language} {α : Type*} [DecidableEq α]
    {n : ℕ} {φ ψ : L.BoundedFormula α n} {v : α} (hv : v ∈ (φ ⇔ ψ).freeVarFinset) :
    v ∈ φ.freeVarFinset ∨ v ∈ ψ.freeVarFinset := by
  rcases mem_freeVarFinset_inf hv with h | h
  · exact mem_freeVarFinset_imp h
  · exact (mem_freeVarFinset_imp h).symm

def SafeVar (n : ℕ) : Prop := n < 500 ∨ 1000 ≤ n
def Safe (φ : SFormula) : Prop := ∀ v ∈ φ.freeVarFinset, SafeVar v
def SafeJ (φ : SFormulaJ) : Prop := ∀ v ∈ φ.freeVarFinset, SafeVar v

private lemma safe_mem {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (mem x y) := fun _ hv =>
  (mem_freeVarFinset_mem hv).elim (· ▸ hx) (· ▸ hy)

private lemma safe_eq {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (eq x y) := fun _ hv =>
  (mem_freeVarFinset_eq hv).elim (· ▸ hx) (· ▸ hy)

private lemma safe_not {φ : SFormula} (h : Safe φ) : Safe (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma safe_inf {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma safe_sup {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma safe_imp {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma safe_iff {φ ψ : SFormula} (h1 : Safe φ) (h2 : Safe ψ) : Safe (φ ⇔ ψ) :=
  fun _ hv => (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

private lemma safe_all {x : ℕ} {φ : SFormula} (h : Safe φ) : Safe (all x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_all hv).1

private lemma safe_ex {x : ℕ} {φ : SFormula} (h : Safe φ) : Safe (ex x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_ex hv).1

private lemma safeJ_of_safe {φ : SFormula} (h : Safe φ) : SafeJ (incl.onBoundedFormula φ) :=
  fun v hv => h v (mem_freeVarFinset_onBoundedFormula incl φ hv)

private lemma safeJ_memJ {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : SafeJ (memJ x y) :=
  fun _ hv => (mem_freeVarFinset_memJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma safeJ_eqJ {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : SafeJ (eqJ x y) :=
  fun _ hv => (mem_freeVarFinset_eqJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma safeJ_jEq {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) :
    SafeJ (Term.equal (jTerm x) (Term.var y)) :=
  fun _ hv => (mem_freeVarFinset_jEq hv).elim (· ▸ hx) (· ▸ hy)

private lemma safeJ_jMemVar {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : SafeJ (jMemVar x y) :=
  fun _ hv => (mem_freeVarFinset_jMemVar hv).elim (· ▸ hx) (· ▸ hy)

private lemma safeJ_varMemJ {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : SafeJ (varMemJ x y) :=
  fun _ hv => (mem_freeVarFinset_varMemJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma safeJ_not {φ : SFormulaJ} (h : SafeJ φ) : SafeJ (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma safeJ_inf {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma safeJ_sup {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma safeJ_imp {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma safeJ_allJ {x : ℕ} {φ : SFormulaJ} (h : SafeJ φ) : SafeJ (allJ x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_allJ hv).1

private lemma safeJ_exJ {x : ℕ} {φ : SFormulaJ} (h : SafeJ φ) : SafeJ (exJ x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_exJ hv).1

private lemma safeJ_not_mem {φ : SFormulaJ} (h : SafeJ φ) {k : ℕ} (hk1 : 500 ≤ k) (hk2 : k < 1000) :
    k ∉ φ.freeVarFinset := fun hmem => by
  rcases h k hmem with h1 | h2 <;> omega

private lemma safe_subset {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (subset x y) :=
  safe_all (safe_imp (safe_mem (Or.inr (by omega)) hx) (safe_mem (Or.inr (by omega)) hy))

private lemma safe_isEmpty {x : ℕ} (hx : SafeVar x) : Safe (isEmpty x) :=
  safe_all (safe_not (safe_mem (Or.inr (by omega)) hx))

private lemma safe_isSucc {s z : ℕ} (hs : SafeVar s) (hz : SafeVar z) : Safe (isSucc s z) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hs)
    (safe_sup (safe_mem (Or.inr (by omega)) hz) (safe_eq (Or.inr (by omega)) hz)))

private lemma safe_isInductive {w : ℕ} (hw : SafeVar w) : Safe (isInductive w) :=
  safe_inf
    (safe_ex (safe_inf (safe_isEmpty (Or.inr (by omega))) (safe_mem (Or.inr (by omega)) hw)))
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hw)
      (safe_ex (safe_inf (safe_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_mem (Or.inr (by omega)) hw)))))

private lemma safe_isOmega {w : ℕ} (hw : SafeVar w) : Safe (isOmega w) :=
  safe_inf (safe_isInductive hw)
    (safe_all (safe_imp (safe_isInductive (Or.inr (by omega)))
      (safe_subset hw (Or.inr (by omega)))))

private lemma safe_isPowerset {p x : ℕ} (hp : SafeVar p) (hx : SafeVar x) : Safe (isPowerset p x) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hp) (safe_subset (Or.inr (by omega)) hx))

private lemma safe_isSingleton {t a : ℕ} (ht : SafeVar t) (ha : SafeVar a) : Safe (isSingleton t a) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) ht) (safe_eq (Or.inr (by omega)) ha))

private lemma safe_isDoubleton {t a b : ℕ} (ht : SafeVar t) (ha : SafeVar a) (hb : SafeVar b) :
    Safe (isDoubleton t a b) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) ht)
    (safe_sup (safe_eq (Or.inr (by omega)) ha) (safe_eq (Or.inr (by omega)) hb)))

private lemma safe_isPair {z a b : ℕ} (hz : SafeVar z) (ha : SafeVar a) (hb : SafeVar b) :
    Safe (isPair z a b) :=
  safe_all (safe_iff (safe_mem (Or.inr (by omega)) hz)
    (safe_sup (safe_isSingleton (Or.inr (by omega)) ha)
      (safe_isDoubleton (Or.inr (by omega)) ha hb)))

private lemma safe_pairIn {f a b : ℕ} (hf : SafeVar f) (ha : SafeVar a) (hb : SafeVar b) :
    Safe (pairIn f a b) :=
  safe_ex (safe_inf (safe_isPair (Or.inr (by omega)) ha hb) (safe_mem (Or.inr (by omega)) hf))

private lemma safe_isInjection {f x y : ℕ} (hf : SafeVar f) (hx : SafeVar x) (hy : SafeVar y) :
    Safe (isInjection f x y) :=
  safe_inf
    (safe_inf
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hx)
        (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hy)
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
      (safe_all (safe_all (safe_all (safe_imp
        (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hx)
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hx)
        (safe_mem (Or.inr (by omega)) hx))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma safe_injects {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) : Safe (injects x y) :=
  safe_ex (safe_isInjection (Or.inr (by omega)) hx hy)

/-! ### Part 2: Pure `{∈}`-formulas for ordinals, `V_α`, regularity, inaccessibility, and normal measures -/

noncomputable section PureFormulas

def isTransF (t : ℕ) : SFormula := all 2000 (mem 2000 t ⟹ subset 2000 t)

def isOrdF (α : ℕ) : SFormula := isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

def isCardF (κ : ℕ) : SFormula :=
  isOrdF κ ⊓ all 2015 (mem 2015 κ ⟹ ∼(injects κ 2015))

def isVSeqF (s α : ℕ) : SFormula :=
  isOrdF α ⊓
  ex 2020 (isSucc 2020 α ⊓
    all 2021 (mem 2021 s ⟹ ex 2022 (mem 2022 2020 ⊓ ex 2023 (isPair 2021 2022 2023))) ⊓
    all 2022 (mem 2022 2020 ⟹ ex 2023 (pairIn s 2022 2023)) ⊓
    all 2022 (all 2023 (all 2024 ((pairIn s 2022 2023 ⊓ pairIn s 2022 2024) ⟹ eq 2023 2024))) ⊓
    all 2022 (all 2023 ((mem 2022 2020 ⊓ pairIn s 2022 2023) ⟹
      all 2025 (mem 2025 2023 ⇔
        ex 2026 (mem 2026 2022 ⊓ ex 2027 (pairIn s 2026 2027 ⊓ subset 2025 2027))))))

def isVAtF (v α : ℕ) : SFormula :=
  isOrdF α ⊓ ex 2030 (isVSeqF 2030 α ⊓ pairIn 2030 α v)

def hasCfGtF (μ lam : ℕ) : SFormula :=
  all 2031 (isFunF 2031 lam μ ⟹
    ex 2032 (mem 2032 μ ⊓
      all 2033 (all 2034 ((mem 2033 lam ⊓ pairIn 2031 2033 2034) ⟹ mem 2034 2032))))

def isRegCardF (κ : ℕ) : SFormula :=
  isCardF κ ⊓
  ex 2036 (isOmega 2036 ⊓ subset 2036 κ) ⊓
  all 2037 (mem 2037 κ ⟹ hasCfGtF κ 2037)

def isInaccF (κ : ℕ) : SFormula :=
  isOrdF κ ⊓
  ex 2040 (isOmega 2040 ⊓ mem 2040 κ) ⊓
  all 2041 (all 2042 (all 2043
    ((mem 2041 κ ⊓ isVAtF 2042 2041 ⊓ isFunF 2043 2042 κ) ⟹
      ex 2044 (mem 2044 κ ⊓
        all 2045 (all 2046 ((mem 2045 2042 ⊓ pairIn 2043 2045 2046) ⟹ mem 2046 2044))))))

def nmBaseF (U κ : ℕ) : SFormula :=
  isOrdF κ ⊓
  ex 2050 (isOmega 2050 ⊓ mem 2050 κ) ⊓
  all 2051 (mem 2051 U ⟹ subset 2051 κ) ⊓
  all 2052 (isEmpty 2052 ⟹ ∼(mem 2052 U)) ⊓
  mem κ U ⊓
  all 2053 (all 2054 ((mem 2053 κ ⊓ isSingleton 2054 2053) ⟹ ∼(mem 2054 U))) ⊓
  all 2051 (all 2055 ((mem 2051 U ⊓ subset 2051 2055 ⊓ subset 2055 κ) ⟹ mem 2055 U)) ⊓
  all 2051 (all 2055
    ((subset 2051 κ ⊓ all 2056 (mem 2056 2055 ⇔ (mem 2056 κ ⊓ ∼(mem 2056 2051)))) ⟹
      (mem 2051 U ⊔ mem 2055 U)))

def nmCompF (U κ : ℕ) : SFormula :=
  all 2057 (all 2058 (all 2059
    ((mem 2057 κ ⊓ isFunF 2058 2057 U ⊓
      all 2060 (mem 2060 2059 ⇔
        (mem 2060 κ ⊓ all 2053 (all 2061 ((mem 2053 2057 ⊓ pairIn 2058 2053 2061) ⟹ mem 2060 2061))))) ⟹
      mem 2059 U)))

def nmDiagF (U κ : ℕ) : SFormula :=
  all 2058 (all 2059
    ((isFunF 2058 κ U ⊓
      all 2060 (mem 2060 2059 ⇔
        (mem 2060 κ ⊓ all 2053 (all 2061 ((mem 2053 2060 ⊓ pairIn 2058 2053 2061) ⟹ mem 2060 2061))))) ⟹
      mem 2059 U))

def isNormalMeasureF (U κ : ℕ) : SFormula :=
  nmBaseF U κ ⊓ nmCompF U κ ⊓ nmDiagF U κ

def isMeasF (κ : ℕ) : SFormula :=
  ex 2070 (isNormalMeasureF 2070 κ)

private lemma safe_isTransF {t : ℕ} (ht : SafeVar t) : Safe (isTransF t) :=
  safe_all (safe_imp (safe_mem (Or.inr (by omega)) ht) (safe_subset (Or.inr (by omega)) ht))

private lemma safe_isOrdF {α : ℕ} (hα : SafeVar α) : Safe (isOrdF α) :=
  safe_inf (safe_isTransF hα)
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hα) (safe_isTransF (Or.inr (by omega)))))

private lemma safe_isFunF {f A B : ℕ} (hf : SafeVar f) (hA : SafeVar A) (hB : SafeVar B) :
    Safe (isFunF f A B) :=
  safe_inf
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hA)
      (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hB)
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hA)
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma safe_isCardF {κ : ℕ} (hκ : SafeVar κ) : Safe (isCardF κ) :=
  safe_inf (safe_isOrdF hκ)
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hκ)
      (safe_not (safe_injects hκ (Or.inr (by omega))))))

private lemma safe_isVSeqF {s α : ℕ} (hs : SafeVar s) (hα : SafeVar α) : Safe (isVSeqF s α) :=
  safe_inf (safe_isOrdF hα)
    (safe_ex (safe_inf (safe_inf (safe_inf (safe_inf
      (safe_isSucc (Or.inr (by omega)) hα)
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hs)
        (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_ex (safe_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_ex (safe_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))))))
      (safe_all (safe_all (safe_all (safe_imp
        (safe_inf (safe_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (safe_all (safe_all (safe_imp
        (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_all (safe_iff (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (safe_ex (safe_inf (safe_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
              (safe_subset (Or.inr (by omega)) (Or.inr (by omega))))))))))))))

private lemma safe_isVAtF {v α : ℕ} (hv : SafeVar v) (hα : SafeVar α) : Safe (isVAtF v α) :=
  safe_inf (safe_isOrdF hα)
    (safe_ex (safe_inf (safe_isVSeqF (Or.inr (by omega)) hα)
      (safe_pairIn (Or.inr (by omega)) hα hv)))

private lemma safe_hasCfGtF {μ lam : ℕ} (hμ : SafeVar μ) (hlam : SafeVar lam) :
    Safe (hasCfGtF μ lam) :=
  safe_all (safe_imp (safe_isFunF (Or.inr (by omega)) hlam hμ)
    (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hμ)
      (safe_all (safe_all (safe_imp
        (safe_inf (safe_mem (Or.inr (by omega)) hlam)
          (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma safe_isRegCardF {κ : ℕ} (hκ : SafeVar κ) : Safe (isRegCardF κ) :=
  safe_inf (safe_inf (safe_isCardF hκ)
    (safe_ex (safe_inf (safe_isOmega (Or.inr (by omega))) (safe_subset (Or.inr (by omega)) hκ))))
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hκ)
      (safe_hasCfGtF hκ (Or.inr (by omega)))))

private lemma safe_isInaccF {κ : ℕ} (hκ : SafeVar κ) : Safe (isInaccF κ) :=
  safe_inf (safe_inf (safe_isOrdF hκ)
    (safe_ex (safe_inf (safe_isOmega (Or.inr (by omega))) (safe_mem (Or.inr (by omega)) hκ))))
    (safe_all (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hκ)
        (safe_isVAtF (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_isFunF (Or.inr (by omega)) (Or.inr (by omega)) hκ))
      (safe_ex (safe_inf (safe_mem (Or.inr (by omega)) hκ)
        (safe_all (safe_all (safe_imp
          (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (safe_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))))

private lemma safe_nmBaseF {U κ : ℕ} (hU : SafeVar U) (hκ : SafeVar κ) : Safe (nmBaseF U κ) :=
  safe_inf (safe_inf (safe_inf (safe_inf (safe_inf (safe_inf (safe_inf
    (safe_isOrdF hκ)
    (safe_ex (safe_inf (safe_isOmega (Or.inr (by omega))) (safe_mem (Or.inr (by omega)) hκ))))
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hU) (safe_subset (Or.inr (by omega)) hκ))))
    (safe_all (safe_imp (safe_isEmpty (Or.inr (by omega))) (safe_not (safe_mem (Or.inr (by omega)) hU)))))
    (safe_mem hκ hU))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_mem (Or.inr (by omega)) hκ) (safe_isSingleton (Or.inr (by omega)) (Or.inr (by omega))))
      (safe_not (safe_mem (Or.inr (by omega)) hU))))))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hU)
        (safe_subset (Or.inr (by omega)) (Or.inr (by omega))))
        (safe_subset (Or.inr (by omega)) hκ))
      (safe_mem (Or.inr (by omega)) hU)))))
    (safe_all (safe_all (safe_imp
      (safe_inf (safe_subset (Or.inr (by omega)) hκ)
        (safe_all (safe_iff (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_inf (safe_mem (Or.inr (by omega)) hκ)
            (safe_not (safe_mem (Or.inr (by omega)) (Or.inr (by omega))))))))
      (safe_sup (safe_mem (Or.inr (by omega)) hU) (safe_mem (Or.inr (by omega)) hU)))))

private lemma safe_nmCompF {U κ : ℕ} (hU : SafeVar U) (hκ : SafeVar κ) : Safe (nmCompF U κ) :=
  safe_all (safe_all (safe_all (safe_imp
    (safe_inf (safe_inf (safe_mem (Or.inr (by omega)) hκ)
      (safe_isFunF (Or.inr (by omega)) (Or.inr (by omega)) hU))
      (safe_all (safe_iff (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_inf (safe_mem (Or.inr (by omega)) hκ)
          (safe_all (safe_all (safe_imp
            (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
              (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
            (safe_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (safe_mem (Or.inr (by omega)) hU))))

private lemma safe_nmDiagF {U κ : ℕ} (hU : SafeVar U) (hκ : SafeVar κ) : Safe (nmDiagF U κ) :=
  safe_all (safe_all (safe_imp
    (safe_inf (safe_isFunF (Or.inr (by omega)) hκ hU)
      (safe_all (safe_iff (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (safe_inf (safe_mem (Or.inr (by omega)) hκ)
          (safe_all (safe_all (safe_imp
            (safe_inf (safe_mem (Or.inr (by omega)) (Or.inr (by omega)))
              (safe_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
            (safe_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (safe_mem (Or.inr (by omega)) hU)))

private lemma safe_isMeasF {κ : ℕ} (hκ : SafeVar κ) : Safe (isMeasF κ) :=
  safe_ex (safe_inf (safe_inf (safe_nmBaseF (Or.inr (by omega)) hκ)
    (safe_nmCompF (Or.inr (by omega)) hκ)) (safe_nmDiagF (Or.inr (by omega)) hκ))

end PureFormulas

/-! ### Part 3: Semantics on `M ⊨ reinhardtTheory` -/

section Semantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReduct : setLang.Structure M := incl.reduct M

private lemma realize_mem (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (mem x y) v ↔ MemZ (v x) (v y) := by
  rw [mem, Formula.realize_rel₂]; rfl

private lemma realize_eq (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (eq x y) v ↔ v x = v y := by
  rw [eq, Formula.realize_equal]; rfl

private lemma realize_all (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (all x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [all, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a
    convert h (fun _ => a) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i
    convert h (i ()) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_ex (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (ex x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [ex, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i (), ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_memJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (memJ x y) v ↔ MemZ (v x) (v y) := by
  rw [memJ, Formula.realize_rel₂]; rfl

private lemma realize_eqJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (eqJ x y) v ↔ v x = v y := by
  rw [eqJ, Formula.realize_equal]; rfl

private lemma realize_jTerm (v : ℕ → M) (x : ℕ) :
    Term.realize v (jTerm x) = jApp (v x) := by
  simp only [jTerm, Term.realize, jApp]
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

private lemma realize_jMemVar (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (jMemVar x y) v ↔ MemZ (jApp (v x)) (v y) := by
  rw [jMemVar, Formula.realize_rel₂, realize_jTerm]; rfl

private lemma realize_varMemJ (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (varMemJ x y) v ↔ MemZ (v x) (jApp (v y)) := by
  rw [varMemJ, Formula.realize_rel₂, realize_jTerm]; rfl

private lemma realize_allJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (allJ x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [allJ, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a
    convert h (fun _ => a) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i
    convert h (i ()) using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_exJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (exJ x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [exJ, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i (), ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    convert h using 2
    ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_of_close {φ : SFormula} (h : M ⊨ close φ) (v : ℕ → M) :
    Formula.Realize φ v := by
  simp only [Sentence.Realize, close, Formula.realize_iAlls, Formula.realize_relabel] at h
  have h1 := h (fun i => v i.1)
  refine (realize_congr_freeVar ?_).mp h1
  intro a ha
  have hlt : a < varBound φ + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  simp [Function.comp, Nat.mod_eq_of_lt hlt]

private lemma realize_of_closeJ {φ : SFormulaJ} (h : M ⊨ closeJ φ) (v : ℕ → M) :
    Formula.Realize φ v := by
  simp only [Sentence.Realize, closeJ, Formula.realize_iAlls, Formula.realize_relabel] at h
  have h1 := h (fun i => v i.1)
  refine (realize_congr_freeVar ?_).mp h1
  intro a ha
  have hlt : a < varBoundJ φ + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  simp [Function.comp, Nat.mod_eq_of_lt hlt]

private lemma closeJ_of_forall {φ : SFormulaJ} [Nonempty M]
    (h : ∀ v : ℕ → M, Formula.Realize φ v) : M ⊨ closeJ φ := by
  simp only [Sentence.Realize, closeJ, Formula.realize_iAlls, Formula.realize_relabel]
  intro f
  let v : ℕ → M := fun n => f ⟨n % (varBoundJ φ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  exact h v

private lemma realize_onBoundedFormula_formula (φ : SFormula) (v : ℕ → M) :
    Formula.Realize (incl.onBoundedFormula φ) v ↔ Formula.Realize φ v :=
  LHom.realize_onFormula incl φ

/-! #### Realization lemmas for pure `{∈}`-formulas -/

private lemma r_subset (v : ℕ → M) {x y : ℕ} (hx : x ≠ 1000) (hy : y ≠ 1000) :
    Formula.Realize (subset x y) v ↔ SubZ (v x) (v y) := by
  simp [subset, SubZ, realize_all, realize_mem, Function.update_of_ne hx, Function.update_of_ne hy]

private lemma r_isEmpty (v : ℕ → M) {x : ℕ} (hx : x ≠ 1001) :
    Formula.Realize (isEmpty x) v ↔ IsEmpZ (v x) := by
  simp [isEmpty, IsEmpZ, realize_all, realize_mem, Function.update_of_ne hx]

private lemma r_isSucc (v : ℕ → M) {s z : ℕ} (hs : s ≠ 1002) (hz : z ≠ 1002) :
    Formula.Realize (isSucc s z) v ↔ IsSuccZ (v s) (v z) := by
  simp [isSucc, IsSuccZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne hs, Function.update_of_ne hz]

private lemma r_isInductive (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1006 ≤ w) :
    Formula.Realize (isInductive w) v ↔ IsIndZ (v w) := by
  simp only [isInductive, IsIndZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isEmpty _ (by omega : (1003 : ℕ) ≠ 1001),
    r_isSucc _ (by omega : (1005 : ℕ) ≠ 1002) (by omega : (1004 : ℕ) ≠ 1002)]
  simp [Function.update_of_ne (by omega : w ≠ 1003),
    Function.update_of_ne (by omega : w ≠ 1004),
    Function.update_of_ne (by omega : w ≠ 1005)]

private lemma r_isOmega (v : ℕ → M) {w : ℕ} (hw : w < 1000 ∨ 1007 ≤ w) :
    Formula.Realize (isOmega w) v ↔ IsOmegaZ (v w) := by
  simp only [isOmega, IsOmegaZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    r_isInductive _ (by omega : w < 1000 ∨ 1006 ≤ w),
    r_isInductive _ (Or.inr (by omega) : (1006 : ℕ) < 1000 ∨ 1006 ≤ 1006),
    r_subset _ (by omega : w ≠ 1000) (by omega : (1006 : ℕ) ≠ 1000)]
  simp [Function.update_of_ne (by omega : w ≠ 1006)]

private lemma r_isPowerset (v : ℕ → M) {p x : ℕ}
    (hp : p ≠ 1007) (hx : x ≠ 1000 ∧ x ≠ 1007) :
    Formula.Realize (isPowerset p x) v ↔ IsPowZ (v p) (v x) := by
  simp [isPowerset, IsPowZ, realize_all, realize_mem,
    r_subset _ (by omega : (1007 : ℕ) ≠ 1000) hx.1,
    Function.update_of_ne hp, Function.update_of_ne hx.2]

private lemma r_isSingleton (v : ℕ → M) {t a : ℕ} (ht : t ≠ 1008) (ha : a ≠ 1008) :
    Formula.Realize (isSingleton t a) v ↔ IsSingZ (v t) (v a) := by
  simp [isSingleton, IsSingZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne ht, Function.update_of_ne ha]

private lemma r_isDoubleton (v : ℕ → M) {t a b : ℕ} (ht : t ≠ 1009) (ha : a ≠ 1009) (hb : b ≠ 1009) :
    Formula.Realize (isDoubleton t a b) v ↔ IsDblZ (v t) (v a) (v b) := by
  simp [isDoubleton, IsDblZ, realize_all, realize_mem, realize_eq,
    Function.update_of_ne ht, Function.update_of_ne ha, Function.update_of_ne hb]

private lemma r_isPair (v : ℕ → M) {z a b : ℕ}
    (hz : z ≠ 1010) (ha : a ≠ 1008 ∧ a ≠ 1009 ∧ a ≠ 1010) (hb : b ≠ 1009 ∧ b ≠ 1010) :
    Formula.Realize (isPair z a b) v ↔ IsPairZ (v z) (v a) (v b) := by
  simp only [isPair, IsPairZ, realize_all, Formula.realize_iff, realize_mem,
    Formula.realize_sup,
    r_isSingleton _ (by omega : (1010 : ℕ) ≠ 1008) ha.1,
    r_isDoubleton _ (by omega : (1010 : ℕ) ≠ 1009) ha.2.1 hb.1]
  simp [Function.update_of_ne hz, Function.update_of_ne ha.2.2, Function.update_of_ne hb.2]

private lemma r_pairIn (v : ℕ → M) {f a b : ℕ}
    (hf : f ≠ 1011)
    (ha : a ≠ 1008 ∧ a ≠ 1009 ∧ a ≠ 1010 ∧ a ≠ 1011)
    (hb : b ≠ 1009 ∧ b ≠ 1010 ∧ b ≠ 1011) :
    Formula.Realize (pairIn f a b) v ↔ PairInZ (v f) (v a) (v b) := by
  simp only [pairIn, PairInZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isPair _ (by omega : (1011 : ℕ) ≠ 1010) ⟨ha.1, ha.2.1, ha.2.2.1⟩ ⟨hb.1, hb.2.1⟩]
  simp [Function.update_of_ne hf, Function.update_of_ne ha.2.2.2, Function.update_of_ne hb.2.2]

private lemma r_isInjection (v : ℕ → M) {f x y : ℕ}
    (hf : f < 1000 ∨ 1016 ≤ f) (hx : x < 1000 ∨ 1016 ≤ x) (hy : y < 1000 ∨ 1016 ≤ y) :
    Formula.Realize (isInjection f x y) v ↔ IsInjZ (v f) (v x) (v y) := by
  simp only [isInjection, IsInjZ, IsFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 1012) (b := 1013) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 1012) (b := 1014) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 1015) (b := 1013) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 1012),
    Function.update_of_ne (by omega : f ≠ 1013),
    Function.update_of_ne (by omega : f ≠ 1014),
    Function.update_of_ne (by omega : f ≠ 1015),
    Function.update_of_ne (by omega : x ≠ 1012),
    Function.update_of_ne (by omega : x ≠ 1013),
    Function.update_of_ne (by omega : x ≠ 1014),
    Function.update_of_ne (by omega : x ≠ 1015),
    Function.update_of_ne (by omega : y ≠ 1012),
    Function.update_of_ne (by omega : y ≠ 1013),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1013),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1014),
    Function.update_of_ne (by omega : (1012 : ℕ) ≠ 1015),
    Function.update_of_ne (by omega : (1013 : ℕ) ≠ 1014),
    Function.update_of_ne (by omega : (1015 : ℕ) ≠ 1013)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun a b₁ b₂ ha p1 p2 => h2 a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩⟩,
      fun a₁ a₂ b h1' h2' p1 p2 => h3 a₁ a₂ b ⟨⟨⟨h1', h2'⟩, p1⟩, p2⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩ => h2 a b₁ b₂ ha p1 p2⟩,
      fun a₁ a₂ b ⟨⟨⟨h1', h2'⟩, p1⟩, p2⟩ => h3 a₁ a₂ b h1' h2' p1 p2⟩

private lemma r_injects (v : ℕ → M) {x y : ℕ}
    (hx : x < 1000 ∨ 1017 ≤ x) (hy : y < 1000 ∨ 1017 ≤ y) :
    Formula.Realize (injects x y) v ↔ InjectsZ (v x) (v y) := by
  simp only [injects, InjectsZ, realize_ex,
    r_isInjection (f := 1016) (x := x) (y := y) _ (Or.inr (by omega)) (by omega) (by omega)]
  simp [Function.update_of_ne (by omega : x ≠ 1016), Function.update_of_ne (by omega : y ≠ 1016)]

private lemma r_isTransF (v : ℕ → M) {t : ℕ} (ht : t < 1000 ∨ 2001 ≤ t) :
    Formula.Realize (isTransF t) v ↔ IsTransZ (v t) := by
  simp [isTransF, IsTransZ, realize_all, realize_mem,
    r_subset _ (by omega : (2000 : ℕ) ≠ 1000) (by omega : t ≠ 1000),
    Function.update_of_ne (by omega : t ≠ 2000)]

private lemma r_isOrdF (v : ℕ → M) {α : ℕ} (hα : α < 1000 ∨ 2002 ≤ α) :
    Formula.Realize (isOrdF α) v ↔ IsOrdZ (v α) := by
  simp [isOrdF, IsOrdZ, realize_all, realize_mem,
    r_isTransF (t := α) _ (by omega),
    r_isTransF (t := 2001) _ (Or.inr (by omega)),
    Function.update_of_ne (by omega : α ≠ 2001)]

private lemma r_isFunF (v : ℕ → M) {f A B : ℕ}
    (hf : f < 1000 ∨ 2013 ≤ f) (hA : A < 1000 ∨ 2013 ≤ A) (hB : B < 1000 ∨ 2013 ≤ B) :
    Formula.Realize (isFunF f A B) v ↔ IsFunZ (v f) (v A) (v B) := by
  simp only [isFunF, IsFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := f) (a := 2010) (b := 2011) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2010) (b := 2012) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2010),
    Function.update_of_ne (by omega : f ≠ 2011),
    Function.update_of_ne (by omega : f ≠ 2012),
    Function.update_of_ne (by omega : A ≠ 2010),
    Function.update_of_ne (by omega : A ≠ 2011),
    Function.update_of_ne (by omega : A ≠ 2012),
    Function.update_of_ne (by omega : B ≠ 2010),
    Function.update_of_ne (by omega : B ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2011),
    Function.update_of_ne (by omega : (2010 : ℕ) ≠ 2012),
    Function.update_of_ne (by omega : (2011 : ℕ) ≠ 2012)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a b₁ b₂ ha p1 p2 => h2 a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun a b₁ b₂ ⟨⟨ha, p1⟩, p2⟩ => h2 a b₁ b₂ ha p1 p2⟩

private lemma r_isCardF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000 ∨ 2016 ≤ κ) :
    Formula.Realize (isCardF κ) v ↔ IsCardZ (v κ) := by
  simp only [isCardF, IsCardZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isOrdF (α := κ) _ (by omega),
    r_injects (x := κ) (y := 2015) _ (by omega) (Or.inr (by omega))]
  simp [Function.update_of_ne (by omega : κ ≠ 2015)]

private lemma r_isVSeqF (v : ℕ → M) {s α : ℕ}
    (hs : s < 1000 ∨ 2028 ≤ s) (hα : α < 1000 ∨ 2028 ≤ α) :
    Formula.Realize (isVSeqF s α) v ↔ IsVSeqZ (v s) (v α) := by
  simp only [isVSeqF, IsVSeqZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isOrdF (α := α) _ (by omega),
    r_isSucc (s := 2020) (z := α) _ (by omega) (by omega),
    r_isPair (z := 2021) (a := 2022) (b := 2023) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := s) (a := 2022) (b := 2023) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2022) (b := 2024) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := s) (a := 2026) (b := 2027) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_subset (x := 2025) (y := 2027) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : s ≠ 2020),
    Function.update_of_ne (by omega : s ≠ 2021),
    Function.update_of_ne (by omega : s ≠ 2022),
    Function.update_of_ne (by omega : s ≠ 2023),
    Function.update_of_ne (by omega : s ≠ 2024),
    Function.update_of_ne (by omega : s ≠ 2025),
    Function.update_of_ne (by omega : s ≠ 2026),
    Function.update_of_ne (by omega : s ≠ 2027),
    Function.update_of_ne (by omega : α ≠ 2020),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2021),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2020 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2022),
    Function.update_of_ne (by omega : (2021 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2023),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2022 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2023 : ℕ) ≠ 2024),
    Function.update_of_ne (by omega : (2023 : ℕ) ≠ 2025),
    Function.update_of_ne (by omega : (2025 : ℕ) ≠ 2026),
    Function.update_of_ne (by omega : (2025 : ℕ) ≠ 2027),
    Function.update_of_ne (by omega : (2026 : ℕ) ≠ 2027)]
  refine and_congr_right fun _ => exists_congr fun a => ?_
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, fun γ v₁ v₂ p1 p2 => h4 γ v₁ v₂ ⟨p1, p2⟩,
      fun γ v hγ hp => h5 γ v ⟨hγ, hp⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun γ v₁ v₂ ⟨p1, p2⟩ => h4 γ v₁ v₂ p1 p2⟩,
      fun γ v ⟨hγ, hp⟩ => h5 γ v hγ hp⟩

private lemma r_isVAtF (v : ℕ → M) {u α : ℕ}
    (hu : u < 1000 ∨ 2031 ≤ u) (hα : α < 1000 ∨ 2031 ≤ α) :
    Formula.Realize (isVAtF u α) v ↔ IsVAtZ (v u) (v α) := by
  simp only [isVAtF, IsVAtZ, Formula.realize_inf, realize_ex,
    r_isOrdF (α := α) _ (by omega),
    r_isVSeqF (s := 2030) (α := α) _ (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2030) (a := α) (b := u) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp [Function.update_of_ne (by omega : u ≠ 2030), Function.update_of_ne (by omega : α ≠ 2030)]

private lemma r_hasCfGtF (v : ℕ → M) {μ lam : ℕ}
    (hμ : μ < 1000 ∨ 2035 ≤ μ) (hlam : lam < 1000 ∨ 2035 ≤ lam) :
    Formula.Realize (hasCfGtF μ lam) v ↔ HasCfGtZ (v μ) (v lam) := by
  simp only [hasCfGtF, HasCfGtZ, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
    realize_mem,
    r_isFunF (f := 2031) (A := lam) (B := μ) _ (Or.inr (by omega)) (by omega) (by omega),
    r_pairIn (f := 2031) (a := 2033) (b := 2034) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : μ ≠ 2031),
    Function.update_of_ne (by omega : μ ≠ 2032),
    Function.update_of_ne (by omega : lam ≠ 2031),
    Function.update_of_ne (by omega : lam ≠ 2032),
    Function.update_of_ne (by omega : lam ≠ 2033),
    Function.update_of_ne (by omega : lam ≠ 2034),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2032),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2031 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2032 : ℕ) ≠ 2033),
    Function.update_of_ne (by omega : (2032 : ℕ) ≠ 2034),
    Function.update_of_ne (by omega : (2033 : ℕ) ≠ 2034)]
  refine forall_congr' fun g => imp_congr_right fun _ => exists_congr fun δ =>
    and_congr_right fun _ => ?_
  constructor
  · intro h α y hα hp; exact h α y ⟨hα, hp⟩
  · intro h α y ⟨hα, hp⟩; exact h α y hα hp

private lemma r_isRegCardF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000 ∨ 2038 ≤ κ) :
    Formula.Realize (isRegCardF κ) v ↔ IsRegularCardZ (v κ) := by
  simp only [isRegCardF, IsRegularCardZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isCardF (κ := κ) _ (by omega),
    r_isOmega (w := 2036) _ (Or.inr (by omega)),
    r_subset (x := 2036) (y := κ) _ (by omega) (by omega),
    r_hasCfGtF (μ := κ) (lam := 2037) _ (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : κ ≠ 2036),
    Function.update_of_ne (by omega : κ ≠ 2037),
    and_assoc]

private lemma r_isInaccF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000 ∨ 2047 ≤ κ) :
    Formula.Realize (isInaccF κ) v ↔ IsInaccessibleZ (v κ) := by
  simp only [isInaccF, IsInaccessibleZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := κ) _ (by omega),
    r_isOmega (w := 2040) _ (Or.inr (by omega)),
    r_isVAtF (u := 2042) (α := 2041) _ (Or.inr (by omega)) (Or.inr (by omega)),
    r_isFunF (f := 2043) (A := 2042) (B := κ) _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2043) (a := 2045) (b := 2046) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : κ ≠ 2040),
    Function.update_of_ne (by omega : κ ≠ 2041),
    Function.update_of_ne (by omega : κ ≠ 2042),
    Function.update_of_ne (by omega : κ ≠ 2043),
    Function.update_of_ne (by omega : κ ≠ 2044),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2042),
    Function.update_of_ne (by omega : (2041 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2043),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2042 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2044),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2043 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2044 : ℕ) ≠ 2045),
    Function.update_of_ne (by omega : (2044 : ℕ) ≠ 2046),
    Function.update_of_ne (by omega : (2045 : ℕ) ≠ 2046)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun α u f hα hu hf => ?_⟩
    obtain ⟨γ, hγκ, hbd⟩ := h3 α u f ⟨⟨hα, hu⟩, hf⟩
    exact ⟨γ, hγκ, fun x y hx hp => hbd x y ⟨hx, hp⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun α u f ⟨⟨hα, hu⟩, hf⟩ => ?_⟩
    obtain ⟨γ, hγκ, hbd⟩ := h3 α u f hα hu hf
    exact ⟨γ, hγκ, fun x y ⟨hx, hp⟩ => hbd x y hx hp⟩

private lemma r_nmBaseF (v : ℕ → M) {U κ : ℕ}
    (hU : U < 1000 ∨ 2062 ≤ U) (hκ : κ < 1000 ∨ 2062 ≤ κ) :
    Formula.Realize (nmBaseF U κ) v ↔
      IsOrdZ (v κ) ∧
      (∃ w : M, IsOmegaZ w ∧ MemZ w (v κ)) ∧
      (∀ X : M, MemZ X (v U) → SubZ X (v κ)) ∧
      (∀ e : M, IsEmpZ e → ¬ MemZ e (v U)) ∧
      MemZ (v κ) (v U) ∧
      (∀ α s : M, MemZ α (v κ) → IsSingZ s α → ¬ MemZ s (v U)) ∧
      (∀ X Y : M, MemZ X (v U) → SubZ X Y → SubZ Y (v κ) → MemZ Y (v U)) ∧
      (∀ X Y : M, SubZ X (v κ) → (∀ z : M, MemZ z Y ↔ MemZ z (v κ) ∧ ¬ MemZ z X) →
        MemZ X (v U) ∨ MemZ Y (v U)) := by
  simp only [nmBaseF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_imp, Formula.realize_iff, realize_ex, realize_all, realize_mem,
    r_isOrdF (α := κ) _ (by omega),
    r_isOmega (w := 2050) _ (Or.inr (by omega)),
    r_subset (x := 2051) (y := κ) _ (by omega) (by omega),
    r_isEmpty (x := 2052) _ (by omega),
    r_isSingleton (t := 2054) (a := 2053) _ (by omega) (by omega),
    r_subset (x := 2051) (y := 2055) _ (by omega) (by omega),
    r_subset (x := 2055) (y := κ) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : U ≠ 2051),
    Function.update_of_ne (by omega : U ≠ 2052),
    Function.update_of_ne (by omega : U ≠ 2053),
    Function.update_of_ne (by omega : U ≠ 2054),
    Function.update_of_ne (by omega : U ≠ 2055),
    Function.update_of_ne (by omega : κ ≠ 2050),
    Function.update_of_ne (by omega : κ ≠ 2051),
    Function.update_of_ne (by omega : κ ≠ 2053),
    Function.update_of_ne (by omega : κ ≠ 2054),
    Function.update_of_ne (by omega : κ ≠ 2055),
    Function.update_of_ne (by omega : κ ≠ 2056),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2055),
    Function.update_of_ne (by omega : (2051 : ℕ) ≠ 2056),
    Function.update_of_ne (by omega : (2053 : ℕ) ≠ 2054),
    Function.update_of_ne (by omega : (2055 : ℕ) ≠ 2056)]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5,
      fun α s hα hs => h6 α s ⟨hα, hs⟩,
      fun X Y hX hXY hY => h7 X Y ⟨⟨hX, hXY⟩, hY⟩,
      fun X Y hX hY => h8 X Y ⟨hX, hY⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
      fun α s ⟨hα, hs⟩ => h6 α s hα hs⟩,
      fun X Y ⟨⟨hX, hXY⟩, hY⟩ => h7 X Y hX hXY hY⟩,
      fun X Y ⟨hX, hY⟩ => h8 X Y hX hY⟩

private lemma r_nmCompF (v : ℕ → M) {U κ : ℕ}
    (hU : U < 1000 ∨ 2062 ≤ U) (hκ : κ < 1000 ∨ 2062 ≤ κ) :
    Formula.Realize (nmCompF U κ) v ↔
      ∀ γ F D : M, MemZ γ (v κ) → IsFunZ F γ (v U) →
        (∀ ξ : M, MemZ ξ D ↔ MemZ ξ (v κ) ∧ ∀ α A : M, MemZ α γ → PairInZ F α A → MemZ ξ A) →
        MemZ D (v U) := by
  simp only [nmCompF, realize_all, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff,
    realize_mem,
    r_isFunF (f := 2058) (A := 2057) (B := U) _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2058) (a := 2053) (b := 2061) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : U ≠ 2057),
    Function.update_of_ne (by omega : U ≠ 2058),
    Function.update_of_ne (by omega : U ≠ 2059),
    Function.update_of_ne (by omega : κ ≠ 2057),
    Function.update_of_ne (by omega : κ ≠ 2058),
    Function.update_of_ne (by omega : κ ≠ 2059),
    Function.update_of_ne (by omega : κ ≠ 2060),
    Function.update_of_ne (by omega : (2057 : ℕ) ≠ 2058),
    Function.update_of_ne (by omega : (2057 : ℕ) ≠ 2059),
    Function.update_of_ne (by omega : (2057 : ℕ) ≠ 2060),
    Function.update_of_ne (by omega : (2057 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2057 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2059),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2060),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2059 : ℕ) ≠ 2060),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2053 : ℕ) ≠ 2061)]
  constructor
  · intro h γ F D hγ hF hD
    exact h γ F D ⟨⟨hγ, hF⟩, fun ξ => (hD ξ).trans (and_congr_right fun _ =>
      ⟨fun h1 α A ⟨ha, hp⟩ => h1 α A ha hp, fun h1 α A ha hp => h1 α A ⟨ha, hp⟩⟩)⟩
  · intro h γ F D ⟨⟨hγ, hF⟩, hD⟩
    exact h γ F D hγ hF fun ξ => (hD ξ).trans (and_congr_right fun _ =>
      ⟨fun h1 α A ha hp => h1 α A ⟨ha, hp⟩, fun h1 α A ⟨ha, hp⟩ => h1 α A ha hp⟩)

private lemma r_nmDiagF (v : ℕ → M) {U κ : ℕ}
    (hU : U < 1000 ∨ 2062 ≤ U) (hκ : κ < 1000 ∨ 2062 ≤ κ) :
    Formula.Realize (nmDiagF U κ) v ↔
      ∀ F D : M, IsFunZ F (v κ) (v U) →
        (∀ ξ : M, MemZ ξ D ↔ MemZ ξ (v κ) ∧ ∀ α A : M, MemZ α ξ → PairInZ F α A → MemZ ξ A) →
        MemZ D (v U) := by
  simp only [nmDiagF, realize_all, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff,
    realize_mem,
    r_isFunF (f := 2058) (A := κ) (B := U) _ (Or.inr (by omega)) (by omega) (by omega),
    r_pairIn (f := 2058) (a := 2053) (b := 2061) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : U ≠ 2058),
    Function.update_of_ne (by omega : U ≠ 2059),
    Function.update_of_ne (by omega : κ ≠ 2058),
    Function.update_of_ne (by omega : κ ≠ 2059),
    Function.update_of_ne (by omega : κ ≠ 2060),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2059),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2060),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2058 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2059 : ℕ) ≠ 2060),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2053),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2053 : ℕ) ≠ 2061)]
  constructor
  · intro h F D hF hD
    exact h F D ⟨hF, fun ξ => (hD ξ).trans (and_congr_right fun _ =>
      ⟨fun h1 α A ⟨ha, hp⟩ => h1 α A ha hp, fun h1 α A ha hp => h1 α A ⟨ha, hp⟩⟩)⟩
  · intro h F D ⟨hF, hD⟩
    exact h F D hF fun ξ => (hD ξ).trans (and_congr_right fun _ =>
      ⟨fun h1 α A ha hp => h1 α A ⟨ha, hp⟩, fun h1 α A ⟨ha, hp⟩ => h1 α A ha hp⟩)

private lemma r_isNormalMeasureF (v : ℕ → M) {U κ : ℕ}
    (hU : U < 1000 ∨ 2062 ≤ U) (hκ : κ < 1000 ∨ 2062 ≤ κ) :
    Formula.Realize (isNormalMeasureF U κ) v ↔ IsNormalMeasureZ (v U) (v κ) := by
  simp only [isNormalMeasureF, IsNormalMeasureZ, Formula.realize_inf,
    r_nmBaseF _ hU hκ, r_nmCompF _ hU hκ, r_nmDiagF _ hU hκ]
  tauto

private lemma r_isMeasF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000 ∨ 2071 ≤ κ) :
    Formula.Realize (isMeasF κ) v ↔ IsMeasurableZ (v κ) := by
  simp only [isMeasF, IsMeasurableZ, realize_ex,
    r_isNormalMeasureF (U := 2070) (κ := κ) _ (Or.inr (by omega)) (by omega)]
  simp [Function.update_of_ne (by omega : κ ≠ 2070)]

private lemma r_isOrdinalJ (v : ℕ → M) {α : ℕ} (hα : α < 1000) :
    Formula.Realize (isOrdinalJ α) v ↔ IsOrdZ (v α) := by
  have r_subJ : ∀ (w : ℕ → M) (x y : ℕ), x ≠ 1040 → y ≠ 1040 →
      (Formula.Realize (subsetJ x y) w ↔ SubZ (w x) (w y)) := fun w x y hx hy => by
    simp [subsetJ, SubZ, realize_allJ, realize_memJ, Function.update_of_ne hx, Function.update_of_ne hy]
  have r_trJ : ∀ (w : ℕ → M) (t : ℕ), t ≠ 1040 → t ≠ 1041 →
      (Formula.Realize (isTransitiveJ t) w ↔ IsTransZ (w t)) := fun w t h0 h1 => by
    simp [isTransitiveJ, IsTransZ, realize_allJ, realize_memJ, r_subJ _ 1041 t (by omega) h0,
      Function.update_of_ne h1]
  simp [isOrdinalJ, IsOrdZ, realize_allJ, realize_memJ,
    r_trJ _ α (by omega) (by omega),
    r_trJ _ 1042 (by omega) (by omega),
    Function.update_of_ne (by omega : α ≠ 1042)]

private lemma ord_emp {e : M} (he : IsEmpZ e) : IsOrdZ e :=
  ⟨fun x hx => absurd hx (he x), fun β hβ => absurd hβ (he β)⟩

private lemma ord_mem {α β : M} (hα : IsOrdZ α) (hβα : MemZ β α) : IsOrdZ β :=
  ⟨hα.2 β hβα, fun γ hγβ => hα.2 γ (hα.1 β hβα γ hγβ)⟩

private lemma ord_succ {α s : M} (hα : IsOrdZ α) (hs : IsSuccZ s α) : IsOrdZ s := by
  refine ⟨fun x hx z hzx => ?_, fun β hβ => ?_⟩
  · rcases (hs x).mp hx with hxα | rfl
    · exact (hs z).mpr (Or.inl (hα.1 x hxα z hzx))
    · exact (hs z).mpr (Or.inl hzx)
  · rcases (hs β).mp hβ with hβα | rfl
    · exact hα.2 β hβα
    · exact hα.1

private lemma ord_union {A u : M} (hA : ∀ α : M, MemZ α A → IsOrdZ α) (hu : IsUnionZ u A) :
    IsOrdZ u := by
  refine ⟨fun x hx z hzx => ?_, fun β hβ => ?_⟩
  · obtain ⟨α, hαA, hxα⟩ := (hu x).mp hx
    exact (hu z).mpr ⟨α, hαA, (hA α hαA).1 x hxα z hzx⟩
  · obtain ⟨α, hαA, hβα⟩ := (hu β).mp hβ
    exact (hA α hαA).2 β hβα

/-! #### Axioms extracted from `hM : M ⊨ reinhardtTheory` (pure `ZF(j)`, no AC) -/

variable (hM : M ⊨ reinhardtTheory)
include hM

private lemma model_zf_axiom {φ : SFormula} (hφ : φ ∈ ZFAxioms) (v : ℕ → M) :
    Formula.Realize φ v := by
  have hmem : incl.onSentence (close φ) ∈ reinhardtTheory :=
    Or.inl (Or.inl (Or.inl (Or.inl ⟨close φ, ⟨φ, hφ, rfl⟩, rfl⟩)))
  have hreal := hM.realize_of_mem _ hmem
  rw [LHom.realize_onSentence] at hreal
  exact realize_of_close hreal v

private lemma ax_ext (x y : M) (h : ∀ z : M, MemZ z x ↔ MemZ z y) : x = y := by
  have h0 := model_zf_axiom (φ := extensionality) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [extensionality, realize_all, Formula.realize_imp, Formula.realize_iff,
    realize_mem, realize_eq] at h0
  exact h0 x y (by simpa using h)

private lemma ax_found (x : M) (hne : ∃ y : M, MemZ y x) :
    ∃ y : M, MemZ y x ∧ ∀ z : M, ¬ (MemZ z y ∧ MemZ z x) := by
  have h0 := model_zf_axiom (φ := foundation) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [foundation, realize_all, realize_ex, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, realize_mem] at h0
  simpa using h0 x hne

private lemma ax_pair (a b : M) : ∃ p : M, IsDblZ p a b := by
  have h0 := model_zf_axiom (φ := pairing) hM (Or.inl (Or.inl (by simp))) (fun _ => a)
  simp only [pairing, realize_all, realize_ex,
    r_isDoubleton _ (by omega : (2 : ℕ) ≠ 1009) (by omega : (0 : ℕ) ≠ 1009)
      (by omega : (1 : ℕ) ≠ 1009)] at h0
  simpa using h0 a b

private lemma ax_union (x : M) : ∃ u : M, IsUnionZ u x := by
  have h0 := model_zf_axiom (φ := union) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [union, realize_all, realize_ex, Formula.realize_iff,
    Formula.realize_inf, realize_mem] at h0
  simpa [IsUnionZ] using h0 x

private lemma ax_pow (x : M) : ∃ p : M, IsPowZ p x := by
  have h0 := model_zf_axiom (φ := powerset) hM (Or.inl (Or.inl (by simp))) (fun _ => x)
  simp only [powerset, realize_all, realize_ex,
    r_isPowerset (p := 1) (x := 0) _ (by omega) ⟨by omega, by omega⟩] at h0
  simpa using h0 x

private lemma ax_infinity [Nonempty M] : ∃ w : M, IsIndZ w := by
  have h0 := model_zf_axiom (φ := infinity) hM (Or.inl (Or.inl (by simp)))
    (fun _ => Classical.arbitrary M)
  simp only [infinity, realize_ex, r_isInductive (w := 0) _ (Or.inl (by omega))] at h0
  simpa using h0

private lemma ax_sepJ (φ : SFormulaJ) (x : ℕ) (hx : x < 500) (hSafe : SafeJ φ)
    (A : M) (v : ℕ → M) :
    ∃ B : M, ∀ z : M, MemZ z B ↔ MemZ z A ∧ Formula.Realize φ (Function.update v x z) := by
  let a : ℕ := 500
  let b : ℕ := 501
  have hb : b ∉ φ.freeVarFinset := safeJ_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := safeJ_not_mem hSafe (by omega) (by omega)
  let σ : SFormulaJ := allJ a (exJ b (allJ x (memJ x b ⇔ (memJ x a ⊓ φ))))
  have hσ : IsSeparationJ σ := ⟨φ, x, a, b, by omega, by omega, by omega, hb, rfl⟩
  have hmem : closeJ σ ∈ reinhardtTheory :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩)))
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [σ, realize_allJ, realize_exJ, Formula.realize_iff, Formula.realize_inf,
    realize_memJ] at hreal
  obtain ⟨B, hB⟩ := hreal A
  refine ⟨B, fun z => ?_⟩
  have hz := hB z
  simp only [Function.update_self, Function.update_of_ne (by omega : b ≠ x),
    Function.update_of_ne (by omega : a ≠ x), Function.update_of_ne (by omega : a ≠ b)] at hz
  rw [hz]
  refine and_congr_right fun _ => realize_congr_freeVar fun n hn => ?_
  have hnb : n ≠ b := fun h => hb (h ▸ hn)
  have hna : n ≠ a := fun h => ha (h ▸ hn)
  by_cases hnx : n = x
  · subst hnx; simp
  · simp [hnx, hnb, hna]

private lemma ax_collJ (φ : SFormulaJ) (x y : ℕ) (hxy : x ≠ y) (hx : x < 500) (hy : y < 500)
    (hSafe : SafeJ φ) (A : M) (v : ℕ → M)
    (htot : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v x u) y w)) :
    ∃ B : M, ∀ u : M, MemZ u A →
      ∃ w : M, MemZ w B ∧ Formula.Realize φ (Function.update (Function.update v x u) y w) := by
  let a : ℕ := 500
  let b : ℕ := 501
  have hnodup : [x, y, a, b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, a, b]
    exact ⟨⟨hxy, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, ⟨not_false, List.nodup_nil⟩⟩⟩
  have hb : b ∉ φ.freeVarFinset := safeJ_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := safeJ_not_mem hSafe (by omega) (by omega)
  let σ : SFormulaJ := allJ a ((allJ x (memJ x a ⟹ exJ y φ)) ⟹
    exJ b (allJ x (memJ x a ⟹ exJ y (memJ y b ⊓ φ))))
  have hσ : IsCollectionJ σ := ⟨φ, x, y, a, b, hnodup, hb, rfl⟩
  have hmem : closeJ σ ∈ reinhardtTheory :=
    Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩))
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [σ, realize_allJ, realize_exJ, Formula.realize_imp, Formula.realize_inf,
    realize_memJ] at hreal
  have hpre : ∀ u : M, MemZ (Function.update (Function.update v a A) x u x)
        (Function.update (Function.update v a A) x u a) →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update (Function.update v a A) x u) y w) := by
    intro u hu
    have huA : MemZ u A := by
      simpa [Function.update_self, Function.update_of_ne (by omega : a ≠ x)] using hu
    obtain ⟨w, hw⟩ := htot u huA
    refine ⟨w, (realize_congr_freeVar ?_).mp hw⟩
    intro n hn
    have hna : n ≠ a := fun h => ha (h ▸ hn)
    by_cases hny : n = y
    · subst hny; simp
    · by_cases hnx : n = x
      · subst hnx; simp [hxy]
      · simp [hnx, hny, hna]
  obtain ⟨B, hB⟩ := hreal A hpre
  refine ⟨B, fun u hu => ?_⟩
  have hu' : MemZ (Function.update (Function.update (Function.update v a A) b B) x u x)
      (Function.update (Function.update (Function.update v a A) b B) x u a) := by
    simpa [Function.update_self, Function.update_of_ne (by omega : a ≠ x),
      Function.update_of_ne (by omega : a ≠ b)] using hu
  obtain ⟨w, hwB, hwφ⟩ := hB u hu'
  refine ⟨w, ?_, ?_⟩
  · simpa [Function.update_of_ne (by omega : b ≠ y), Function.update_of_ne (by omega : b ≠ x),
      Function.update_self] using hwB
  · refine (realize_congr_freeVar ?_).mp hwφ
    intro n hn
    have hna : n ≠ a := fun h => ha (h ▸ hn)
    have hnb : n ≠ b := fun h => hb (h ▸ hn)
    by_cases hny : n = y
    · subst hny; simp
    · by_cases hnx : n = x
      · subst hnx; simp [hxy]
      · simp [hnx, hny, hna, hnb]

private lemma ax_elem (φ : SFormula) (v : ℕ → M) :
    Formula.Realize φ v ↔ Formula.Realize φ (jApp ∘ v) := by
  have hmem : closeJ (elemFormula φ) ∈ reinhardtTheory :=
    Or.inl (Or.inr ⟨elemFormula φ, ⟨φ, rfl⟩, rfl⟩)
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [elemFormula, Formula.realize_iff, realize_onBoundedFormula_formula] at hreal
  rw [hreal]
  have hsub : Formula.Realize ((incl.onBoundedFormula φ).subst (fun n => jTerm n)) v ↔
      Formula.Realize (incl.onBoundedFormula φ) (fun n => (jTerm n).realize v) :=
    BoundedFormula.realize_subst
  rw [hsub, realize_onBoundedFormula_formula]
  refine realize_congr_freeVar fun n _ => ?_
  exact realize_jTerm v n

/-! #### Basic set operations and elementarity transport for `jApp` -/

private lemma exists_sing (a : M) : ∃ s : M, IsSingZ s a := by
  obtain ⟨s, hs⟩ := ax_pair hM a a
  exact ⟨s, fun z => by simp [hs z]⟩

private lemma exists_bunion (a b : M) : ∃ u : M, ∀ z : M, MemZ z u ↔ MemZ z a ∨ MemZ z b := by
  obtain ⟨p, hp⟩ := ax_pair hM a b
  obtain ⟨u, hu⟩ := ax_union hM p
  refine ⟨u, fun z => ?_⟩
  rw [hu z]
  constructor
  · rintro ⟨y, hyp, hzy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (hza | hzb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hzb⟩

private lemma exists_succ (a : M) : ∃ s : M, IsSuccZ s a := by
  obtain ⟨sa, hsa⟩ := exists_sing hM a
  obtain ⟨u, hu⟩ := exists_bunion hM a sa
  exact ⟨u, fun z => by rw [hu z, hsa z]⟩

private lemma succ_uniq {s₁ s₂ a : M} (h1 : IsSuccZ s₁ a) (h2 : IsSuccZ s₂ a) : s₁ = s₂ :=
  ax_ext hM s₁ s₂ fun z => by rw [h1 z, h2 z]

private lemma exists_kpair (a b : M) : ∃ p : M, IsPairZ p a b := by
  obtain ⟨s, hs⟩ := exists_sing hM a
  obtain ⟨d, hd⟩ := ax_pair hM a b
  obtain ⟨p, hp⟩ := ax_pair hM s d
  refine ⟨p, fun w => ?_⟩
  rw [hp w]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr hd
  · rintro (hw | hw)
    · exact Or.inl (ax_ext hM w s fun z => by rw [hw z, hs z])
    · exact Or.inr (ax_ext hM w d fun z => by rw [hw z, hd z])

private lemma kpair_inj {p a₁ b₁ a₂ b₂ : M}
    (h1 : IsPairZ p a₁ b₁) (h2 : IsPairZ p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨s₁, hs₁⟩ := exists_sing hM a₁
  obtain ⟨d₁, hd₁⟩ := ax_pair hM a₁ b₁
  obtain ⟨s₂, hs₂⟩ := exists_sing hM a₂
  obtain ⟨d₂, hd₂⟩ := ax_pair hM a₂ b₂
  have ha : a₁ = a₂ := by
    rcases (h2 s₁).mp ((h1 s₁).mpr (Or.inl hs₁)) with hs | hd
    · exact (hs a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd a₂).mpr (Or.inl rfl))).symm
  subst ha
  refine ⟨rfl, ?_⟩
  rcases (h2 d₁).mp ((h1 d₁).mpr (Or.inr hd₁)) with hs | hd
  · have hb1 : b₁ = a₁ := (hs b₁).mp ((hd₁ b₁).mpr (Or.inr rfl))
    subst hb1
    rcases (h1 d₂).mp ((h2 d₂).mpr (Or.inr hd₂)) with hs' | hd'
    · exact ((hs' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
    · rcases (hd' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl)) with h | h <;> exact h.symm
  · rcases (hd b₁).mp ((hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
    · subst hba
      rcases (h1 d₂).mp ((h2 d₂).mpr (Or.inr hd₂)) with hs' | hd'
      · exact ((hs' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
      · rcases (hd' b₂).mp ((hd₂ b₂).mpr (Or.inr rfl)) with h | h <;> exact h.symm
    · exact hbb

private lemma mem_irrefl (x : M) : ¬ MemZ x x := by
  intro hxx
  obtain ⟨s, hs⟩ := exists_sing hM x
  obtain ⟨y, hys, hdisj⟩ := ax_found hM s ⟨x, (hs x).mpr rfl⟩
  rw [(hs y).mp hys] at hdisj
  exact hdisj x ⟨hxx, (hs x).mpr rfl⟩

private lemma mem_asymm {x y : M} (h1 : MemZ x y) (h2 : MemZ y x) : False := by
  obtain ⟨d, hd⟩ := ax_pair hM x y
  obtain ⟨z, hzd, hdisj⟩ := ax_found hM d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd z).mp hzd with hzx | hzy
  · rw [hzx] at hdisj; exact hdisj y ⟨h2, (hd y).mpr (Or.inr rfl)⟩
  · rw [hzy] at hdisj; exact hdisj x ⟨h1, (hd x).mpr (Or.inl rfl)⟩

private lemma ord_trichotomy {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    MemZ α β ∨ α = β ∨ MemZ β α := by
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  obtain ⟨sβ, hsβ⟩ := exists_succ hM β
  have hsα_ord : IsOrdZ sα := ord_succ hα hsα
  have hsβ_ord : IsOrdZ sβ := ord_succ hβ hsβ
  let badF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ ∼(memJ 0 20 ⊔ eqJ 0 20 ⊔ memJ 20 0))
  have hSafeBad : SafeJ badF :=
    safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (safeJ_not (safeJ_sup (safeJ_sup (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (safeJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let v1 : ℕ → M := Function.update (fun _ => sα) 1 sβ
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad sα v1
  have hBspec : ∀ x : M, MemZ x B ↔
      MemZ x sα ∧ ∃ y : M, MemZ y sβ ∧ ¬ (MemZ x y ∨ x = y ∨ MemZ y x) := fun x => by
    rw [hB x]; simp [badF, v1, realize_exJ, realize_memJ, realize_eqJ, not_or, and_assoc]
  by_cases hBne : ∃ x : M, MemZ x B
  · exfalso
    obtain ⟨x, hxB, hxdisj⟩ := ax_found hM B hBne
    obtain ⟨hxsα, y₀, hy₀sβ, hnc₀⟩ := (hBspec x).mp hxB
    let badYF : SFormulaJ := ∼(memJ 1 0 ⊔ eqJ 1 0 ⊔ memJ 0 1)
    have hSafeBadY : SafeJ badYF :=
      safeJ_not (safeJ_sup (safeJ_sup (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (safeJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    obtain ⟨C, hC⟩ := ax_sepJ hM badYF 0 (by omega) hSafeBadY sβ (Function.update (fun _ => x) 1 x)
    have hCspec : ∀ y : M, MemZ y C ↔ MemZ y sβ ∧ ¬ (MemZ x y ∨ x = y ∨ MemZ y x) := fun y => by
      rw [hC y]; simp [badYF, realize_memJ, realize_eqJ, not_or, and_assoc]
    obtain ⟨y, hyC, hydisj⟩ := ax_found hM C ⟨y₀, (hCspec y₀).mpr ⟨hy₀sβ, hnc₀⟩⟩
    obtain ⟨hysβ, hnc⟩ := (hCspec y).mp hyC
    have hx_ord : IsOrdZ x := ord_mem hsα_ord hxsα
    have hy_ord : IsOrdZ y := ord_mem hsβ_ord hysβ
    refine hnc (Or.inr (Or.inl (ax_ext hM x y fun z => ?_)))
    constructor
    · intro hzx
      have hzsα : MemZ z sα := hsα_ord.1 x hxsα z hzx
      have hcomp : MemZ z y ∨ z = y ∨ MemZ y z := by
        by_contra h; exact hxdisj z ⟨hzx, (hBspec z).mpr ⟨hzsα, y, hysβ, h⟩⟩
      rcases hcomp with hzy | rfl | hyz
      · exact hzy
      · exact absurd (Or.inr (Or.inr hzx)) hnc
      · exact absurd (Or.inr (Or.inr (hx_ord.1 z hzx y hyz))) hnc
    · intro hzy
      have hzsβ : MemZ z sβ := hsβ_ord.1 y hysβ z hzy
      have hcomp : MemZ x z ∨ x = z ∨ MemZ z x := by
        by_contra h; exact hydisj z ⟨hzy, (hCspec z).mpr ⟨hzsβ, h⟩⟩
      rcases hcomp with hxz | rfl | hzx
      · exact absurd (Or.inl (hy_ord.1 z hzy x hxz)) hnc
      · exact absurd (Or.inl hzy) hnc
      · exact hzx
  · by_contra h
    exact hBne ⟨α, (hBspec α).mpr ⟨(hsα α).mpr (Or.inr rfl), β, (hsβ β).mpr (Or.inr rfl), h⟩⟩

private lemma exists_omega [Nonempty M] : ∃ w : M, IsOmegaZ w := by
  obtain ⟨w₀, hw₀⟩ := ax_infinity hM
  let inAllIndF : SFormulaJ := allJ 20 (incl.onBoundedFormula (isInductive 20) ⟹ memJ 0 20)
  have hSafe : SafeJ inAllIndF :=
    safeJ_allJ (safeJ_imp (safeJ_of_safe (safe_isInductive (Or.inl (by omega))))
      (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨w, hw⟩ := ax_sepJ hM inAllIndF 0 (by omega) hSafe w₀ (fun _ => w₀)
  have hwspec : ∀ z : M, MemZ z w ↔ MemZ z w₀ ∧ ∀ u : M, IsIndZ u → MemZ z u := fun z => by
    rw [hw z]
    simp only [inAllIndF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
      r_isInductive (w := 20) _ (Or.inl (by omega)), realize_memJ]
    simp
  refine ⟨w, ⟨?_, ?_⟩, fun u hu z hzw => ((hwspec z).mp hzw).2 u hu⟩
  · obtain ⟨e, he, hew₀⟩ := hw₀.1
    refine ⟨e, he, (hwspec e).mpr ⟨hew₀, fun u hu => ?_⟩⟩
    obtain ⟨e', he', he'u⟩ := hu.1
    rw [ax_ext hM e e' (fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he' z)⟩)]
    exact he'u
  · intro a haw
    obtain ⟨haw₀, haall⟩ := (hwspec a).mp haw
    obtain ⟨s, hs, hsw₀⟩ := hw₀.2 a haw₀
    refine ⟨s, hs, (hwspec s).mpr ⟨hsw₀, fun u hu => ?_⟩⟩
    obtain ⟨s', hs', hs'u⟩ := hu.2 a (haall u hu)
    rw [ax_ext hM s s' (fun z => by rw [hs z, hs' z])]
    exact hs'u

private lemma omega_indJ {w : M} (hw : IsOmegaZ w) (φ : SFormulaJ) (hSafe : SafeJ φ) (v : ℕ → M)
    (h0 : ∀ e : M, IsEmpZ e → Formula.Realize φ (Function.update v 0 e))
    (hstep : ∀ n s : M, MemZ n w → IsSuccZ s n →
      Formula.Realize φ (Function.update v 0 n) → Formula.Realize φ (Function.update v 0 s)) :
    ∀ n : M, MemZ n w → Formula.Realize φ (Function.update v 0 n) := by
  obtain ⟨B, hB⟩ := ax_sepJ hM φ 0 (by omega) hSafe w v
  have hBind : IsIndZ B := by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he, hew⟩ := hw.1.1
      exact ⟨e, he, (hB e).mpr ⟨hew, h0 e he⟩⟩
    · intro a haB
      obtain ⟨haw, hφa⟩ := (hB a).mp haB
      obtain ⟨s, hs, hsw⟩ := hw.1.2 a haw
      exact ⟨s, hs, (hB s).mpr ⟨hsw, hstep a s haw hs hφa⟩⟩
  intro n hnw
  exact ((hB n).mp (hw.2 B hBind n hnw)).2

private lemma omega_ord {w : M} (hw : IsOmegaZ w) : IsOrdZ w := by
  have hmem_ord : ∀ n : M, MemZ n w → IsOrdZ n := by
    have hSafe := safeJ_of_safe (safe_isOrdF (α := 0) (Or.inl (by omega)))
    have h := omega_indJ hM hw (incl.onBoundedFormula (isOrdF 0)) hSafe (fun _ => w)
      (fun e he => by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_emp he)
      (fun n s _ hs ih => by
        have ihn : IsOrdZ n := by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ih
        simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_succ ihn hs)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using h n hnw
  have hsub : ∀ n : M, MemZ n w → SubZ n w := by
    have hSafe := safeJ_of_safe (safe_subset (x := 0) (y := 1) (Or.inl (by omega)) (Or.inl (by omega)))
    let vw : ℕ → M := Function.update (fun _ => w) 1 w
    have h := omega_indJ hM hw (incl.onBoundedFormula (subset 0 1)) hSafe vw
      (fun e he => by
        simp only [realize_onBoundedFormula_formula, r_subset (x := 0) (y := 1) _ (by omega) (by omega), vw,
          Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)]
        exact fun z hz => absurd hz (he z))
      (fun n s hnw hs ih => by
        simp only [realize_onBoundedFormula_formula, r_subset (x := 0) (y := 1) _ (by omega) (by omega), vw,
          Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at ih ⊢
        intro z hzs
        rcases (hs z).mp hzs with hzn | rfl
        · exact ih z hzn
        · exact hnw)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_subset (x := 0) (y := 1) _ (by omega) (by omega), vw] using h n hnw
  exact ⟨hsub, fun n hnw => (hmem_ord n hnw).1⟩

private lemma j_mem (x y : M) : MemZ x y ↔ MemZ (jApp x) (jApp y) := by
  have h := ax_elem hM (mem 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_mem, Function.comp] using h

private lemma j_subset (x y : M) : SubZ x y ↔ SubZ (jApp x) (jApp y) := by
  have h := ax_elem hM (subset 0 1) (Function.update (fun _ => y) 0 x)
  simpa [r_subset (x := 0) (y := 1) _ (by omega) (by omega), Function.comp] using h

private lemma j_emp {e : M} (he : IsEmpZ e) : jApp e = e := by
  have hel := (ax_elem hM (isEmpty 0) (fun _ => e)).mp
  have hje : IsEmpZ (jApp e) := by
    simpa [r_isEmpty (x := 0) _ (by omega), Function.comp] using
      hel (by simpa [r_isEmpty (x := 0) _ (by omega)] using he)
  exact ax_ext hM (jApp e) e fun z => ⟨fun h => absurd h (hje z), fun h => absurd h (he z)⟩

private lemma j_sing {s a : M} (hs : IsSingZ s a) : IsSingZ (jApp s) (jApp a) := by
  have hel := (ax_elem hM (isSingleton 0 1) (Function.update (fun _ => a) 0 s)).mp
  simpa [r_isSingleton (t := 0) (a := 1) _ (by omega) (by omega), Function.comp] using
    hel (by simpa [r_isSingleton (t := 0) (a := 1) _ (by omega) (by omega)] using hs)

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have hel := (ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)).mp
  simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp] using
    hel (by simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega)] using hs)

private lemma j_omega {w : M} (hw : IsOmegaZ w) : jApp w = w := by
  have hel := (ax_elem hM (isOmega 0) (fun _ => w)).mp
  have hjw : IsOmegaZ (jApp w) := by
    simpa [r_isOmega (w := 0) _ (Or.inl (by omega)), Function.comp] using
      hel (by simpa [r_isOmega (w := 0) _ (Or.inl (by omega))] using hw)
  exact ax_ext hM (jApp w) w fun z => ⟨fun h => hjw.2 w hw.1 z h, fun h => hw.2 (jApp w) hjw.1 z h⟩

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => b) 0 f) 1 a
  have hel := ax_elem hM (pairIn 0 1 2) v
  simpa [v, r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using hel

private lemma j_fun {f A B : M} (h : IsFunZ f A B) : IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => B) 0 f) 1 A
  have h0 : Formula.Realize (isFunF 0 1 2) v := by
    rw [r_isFunF (f := 0) (A := 1) (B := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [v] using h
  have h1 := (ax_elem hM (isFunF 0 1 2) v).mp h0
  rw [r_isFunF (f := 0) (A := 1) (B := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h1
  simpa [v, Function.comp] using h1

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jApp α) := by
  have hel := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_vat (u α : M) : IsVAtZ u α ↔ IsVAtZ (jApp u) (jApp α) := by
  have hel := ax_elem hM (isVAtF 0 1) (Function.update (fun _ => α) 0 u)
  simpa [r_isVAtF (u := 0) (α := 1) _ (Or.inl (by omega)) (Or.inl (by omega)), Function.comp] using hel

private lemma j_regCard (κ : M) : IsRegularCardZ κ ↔ IsRegularCardZ (jApp κ) := by
  have hel := ax_elem hM (isRegCardF 0) (fun _ => κ)
  simpa [r_isRegCardF (κ := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_inacc (κ : M) : IsInaccessibleZ κ ↔ IsInaccessibleZ (jApp κ) := by
  have hel := ax_elem hM (isInaccF 0) (fun _ => κ)
  simpa [r_isInaccF (κ := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_meas (κ : M) : IsMeasurableZ κ ↔ IsMeasurableZ (jApp κ) := by
  have hel := ax_elem hM (isMeasF 0) (fun _ => κ)
  simpa [r_isMeasF (κ := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_fixes_omega {w : M} (hw : IsOmegaZ w) : ∀ n : M, MemZ n w → jApp n = n := by
  let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
  have hSafe : SafeJ fixF := safeJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have h := omega_indJ hM hw fixF hSafe (fun _ => w)
    (fun e he => by simpa [fixF, Formula.realize_equal, realize_jTerm] using j_emp hM he)
    (fun n s _ hs ih => by
      have hjn : jApp n = n := by simpa [fixF, Formula.realize_equal, realize_jTerm] using ih
      have hjs : IsSuccZ (jApp s) n := hjn ▸ j_succ hM hs
      have hjeq : jApp s = s := ax_ext hM (jApp s) s fun z => by rw [hjs z, hs z]
      simpa [fixF, Formula.realize_equal, realize_jTerm] using hjeq)
  intro n hnw
  simpa [fixF, Formula.realize_equal, realize_jTerm] using h n hnw

private lemma j_ord_le {α : M} (hα : IsOrdZ α) : MemZ α (jApp α) ∨ α = jApp α := by
  by_contra hno
  have hlt0 : MemZ (jApp α) α := by
    rcases ord_trichotomy hM hα ((j_ord hM α).mp hα) with h | h | h
    · exact absurd (Or.inl h) hno
    · exact absurd (Or.inr h) hno
    · exact h
  obtain ⟨s, hs⟩ := exists_succ hM α
  let downF : SFormulaJ := jMemVar 0 0
  have hSafe : SafeJ downF := safeJ_jMemVar (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨B, hB⟩ := ax_sepJ hM downF 0 (by omega) hSafe s (fun _ => α)
  have hBspec : ∀ γ : M, MemZ γ B ↔ MemZ γ s ∧ MemZ (jApp γ) γ := fun γ => by
    rw [hB γ, realize_jMemVar]; simp
  obtain ⟨γ, hγB, hmin⟩ := ax_found hM B ⟨α, (hBspec α).mpr ⟨(hs α).mpr (Or.inr rfl), hlt0⟩⟩
  obtain ⟨hγs, hjγlt⟩ := (hBspec γ).mp hγB
  have hjγs : MemZ (jApp γ) s := (ord_succ hα hs).1 γ hγs (jApp γ) hjγlt
  exact hmin (jApp γ) ⟨hjγlt, (hBspec (jApp γ)).mpr ⟨hjγs, (j_mem hM (jApp γ) γ).mp hjγlt⟩⟩

/-! ### Part 4: Von Neumann hierarchy `V_α` uniqueness and membership characterization -/

private lemma vseq_restrict {s α β a : M} (hs : IsVSeqZ s α) (ha : IsSuccZ a α) (hβa : MemZ β a) :
    ∃ s' : M, IsVSeqZ s' β ∧
      ∀ γ v : M, PairInZ s' γ v ↔ ∃ b : M, IsSuccZ b β ∧ MemZ γ b ∧ PairInZ s γ v := by
  obtain ⟨hαOrd, a', ha', hs_p, hs_d, hs_f, hs_r⟩ := hs
  have haEq : a' = a := succ_uniq hM ha' ha
  subst a'
  have haOrd : IsOrdZ a := ord_succ hαOrd ha
  have hβOrd : IsOrdZ β := ord_mem haOrd hβa
  obtain ⟨b, hb⟩ := exists_succ hM β
  have hb_sub_a : SubZ b a := by
    intro γ hγb
    rcases (hb γ).mp hγb with hγβ | rfl
    · exact haOrd.1 β hβa γ hγβ
    · exact hβa
  let φ : SFormulaJ := exJ 20 (memJ 20 1 ⊓ exJ 21 (incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ φ :=
    safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (safeJ_exJ (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨s', hs'⟩ := ax_sepJ hM φ 0 (by omega) hSafe s (Function.update (fun _ => s) 1 b)
  have hs'_mem : ∀ p : M, MemZ p s' ↔ MemZ p s ∧ ∃ γ : M, MemZ γ b ∧ ∃ v : M, IsPairZ p γ v := fun p => by
    rw [hs' p]
    refine and_congr_right fun _ => ?_
    simp [φ, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hs'_pair : ∀ γ v : M, PairInZ s' γ v ↔ MemZ γ b ∧ PairInZ s γ v := by
    intro γ v
    constructor
    · rintro ⟨p, hp, hps'⟩
      obtain ⟨hps, γ', hγ'b, v', hp'⟩ := (hs'_mem p).mp hps'
      have hγeq : γ = γ' := (kpair_inj hM hp hp').1
      subst hγeq
      exact ⟨hγ'b, p, hp, hps⟩
    · rintro ⟨hγb, p, hp, hps⟩
      exact ⟨p, hp, (hs'_mem p).mpr ⟨hps, γ, hγb, v, hp⟩⟩
  refine ⟨s', ⟨hβOrd, b, hb, ?_, ?_, ?_, ?_⟩, fun γ v => ?_⟩
  · intro p hps'; exact ((hs'_mem p).mp hps').2
  · intro γ hγb
    obtain ⟨v, hv⟩ := hs_d γ (hb_sub_a γ hγb)
    exact ⟨v, (hs'_pair γ v).mpr ⟨hγb, hv⟩⟩
  · intro γ v₁ v₂ h1 h2
    exact hs_f γ v₁ v₂ ((hs'_pair γ v₁).mp h1).2 ((hs'_pair γ v₂).mp h2).2
  · intro γ v hγb hγv z
    have hγv_s : PairInZ s γ v := ((hs'_pair γ v).mp hγv).2
    rw [hs_r γ v (hb_sub_a γ hγb) hγv_s z]
    have hbOrd : IsOrdZ b := ord_succ hβOrd hb
    constructor
    · rintro ⟨δ, hδγ, u, hδu, hzu⟩
      exact ⟨δ, hδγ, u, (hs'_pair δ u).mpr ⟨hbOrd.1 γ hγb δ hδγ, hδu⟩, hzu⟩
    · rintro ⟨δ, hδγ, u, hδu, hzu⟩
      exact ⟨δ, hδγ, u, ((hs'_pair δ u).mp hδu).2, hzu⟩
  · rw [hs'_pair]
    exact ⟨fun ⟨hγb, h⟩ => ⟨b, hb, hγb, h⟩,
      fun ⟨b', hb', hγb', h⟩ => ⟨(succ_uniq hM hb' hb) ▸ hγb', h⟩⟩

private lemma vseq_uniq {s₁ s₂ α : M} (h₁ : IsVSeqZ s₁ α) (h₂ : IsVSeqZ s₂ α) : s₁ = s₂ := by
  obtain ⟨hαOrd, a, ha, h1_p, h1_d, h1_f, h1_r⟩ := h₁
  obtain ⟨_, a₂, ha₂, h2_p, h2_d, h2_f, h2_r⟩ := h₂
  have haEq : a₂ = a := succ_uniq hM ha₂ ha
  subst a₂
  have haOrd : IsOrdZ a := ord_succ hαOrd ha
  let φ : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ φ :=
    safeJ_exJ (safeJ_exJ (safeJ_inf (safeJ_inf
      (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (safeJ_not (safeJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => a) 1 s₁) 2 s₂
  obtain ⟨D, hD⟩ := ax_sepJ hM φ 0 (by omega) hSafe a env
  have hD_mem : ∀ γ : M, MemZ γ D ↔
      MemZ γ a ∧ ∃ v₁ v₂ : M, PairInZ s₁ γ v₁ ∧ PairInZ s₂ γ v₂ ∧ v₁ ≠ v₂ := fun γ => by
    rw [hD γ]
    refine and_congr_right fun _ => ?_
    simp only [φ, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  have hD_emp : ∀ γ : M, ¬ MemZ γ D := by
    intro γ₀ hγ₀
    obtain ⟨γ, hγD, hmin⟩ := ax_found hM D ⟨γ₀, hγ₀⟩
    obtain ⟨hγa, v₁, v₂, hv₁, hv₂, hne⟩ := (hD_mem γ).mp hγD
    apply hne
    apply ax_ext hM v₁ v₂
    intro z
    rw [h1_r γ v₁ hγa hv₁ z, h2_r γ v₂ hγa hv₂ z]
    have hagree : ∀ δ u₁ u₂ : M, MemZ δ γ → PairInZ s₁ δ u₁ → PairInZ s₂ δ u₂ → u₁ = u₂ := by
      intro δ u₁ u₂ hδγ hu₁ hu₂
      by_contra hune
      have hδD : MemZ δ D := (hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩
      exact hmin δ ⟨hδγ, hδD⟩
    constructor
    · rintro ⟨δ, hδγ, u₁, hu₁, hzu⟩
      obtain ⟨u₂, hu₂⟩ := h2_d δ (haOrd.1 γ hγa δ hδγ)
      have heq := hagree δ u₁ u₂ hδγ hu₁ hu₂
      exact ⟨δ, hδγ, u₂, hu₂, heq ▸ hzu⟩
    · rintro ⟨δ, hδγ, u₂, hu₂, hzu⟩
      obtain ⟨u₁, hu₁⟩ := h1_d δ (haOrd.1 γ hγa δ hδγ)
      have heq := hagree δ u₁ u₂ hδγ hu₁ hu₂
      exact ⟨δ, hδγ, u₁, hu₁, heq.symm ▸ hzu⟩
  apply ax_ext hM s₁ s₂
  intro p
  constructor
  · intro hp1
    obtain ⟨γ, hγa, v₁, hpv₁⟩ := h1_p p hp1
    obtain ⟨v₂, p₂, hp₂, hp₂s2⟩ := h2_d γ hγa
    have hvEq : v₁ = v₂ := by
      by_contra hne
      exact hD_emp γ ((hD_mem γ).mpr ⟨hγa, v₁, v₂, ⟨p, hpv₁, hp1⟩, ⟨p₂, hp₂, hp₂s2⟩, hne⟩)
    subst hvEq
    have hpEq : p = p₂ := ax_ext hM p p₂ fun w => (hpv₁ w).trans (hp₂ w).symm
    exact hpEq ▸ hp₂s2
  · intro hp2
    obtain ⟨γ, hγa, v₂, hpv₂⟩ := h2_p p hp2
    obtain ⟨v₁, p₁, hp₁, hp₁s1⟩ := h1_d γ hγa
    have hvEq : v₁ = v₂ := by
      by_contra hne
      exact hD_emp γ ((hD_mem γ).mpr ⟨hγa, v₁, v₂, ⟨p₁, hp₁, hp₁s1⟩, ⟨p, hpv₂, hp2⟩, hne⟩)
    subst hvEq
    have hpEq : p = p₁ := ax_ext hM p p₁ fun w => (hpv₂ w).trans (hp₁ w).symm
    exact hpEq ▸ hp₁s1

private lemma vseq_agree {s₁ s₂ α₁ α₂ γ v₁ v₂ : M}
    (h₁ : IsVSeqZ s₁ α₁) (h₂ : IsVSeqZ s₂ α₂) (hp₁ : PairInZ s₁ γ v₁) (hp₂ : PairInZ s₂ γ v₂) :
    v₁ = v₂ := by
  have ⟨_, a₁, ha₁, h1_p, _, _, _⟩ := h₁
  have ⟨_, a₂, ha₂, h2_p, _, _, _⟩ := h₂
  have hγa1 : MemZ γ a₁ := by
    obtain ⟨p, hp, hps⟩ := hp₁
    obtain ⟨γ', hγ', _, hp'⟩ := h1_p p hps
    rwa [(kpair_inj hM hp hp').1]
  have hγa2 : MemZ γ a₂ := by
    obtain ⟨p, hp, hps⟩ := hp₂
    obtain ⟨γ', hγ', _, hp'⟩ := h2_p p hps
    rwa [(kpair_inj hM hp hp').1]
  obtain ⟨r₁, hr₁, hr₁_p⟩ := vseq_restrict hM h₁ ha₁ hγa1
  obtain ⟨r₂, hr₂, hr₂_p⟩ := vseq_restrict hM h₂ ha₂ hγa2
  have hrEq : r₁ = r₂ := vseq_uniq hM hr₁ hr₂
  subst hrEq
  obtain ⟨b, hb⟩ := exists_succ hM γ
  have hp1' : PairInZ r₁ γ v₁ := (hr₁_p γ v₁).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hp₁⟩
  have hp2' : PairInZ r₁ γ v₂ := (hr₂_p γ v₂).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hp₂⟩
  exact hr₁.2.choose_spec.2.2.2.1 γ v₁ v₂ hp1' hp2'

private lemma vat_uniq {v₁ v₂ α : M} (h₁ : IsVAtZ v₁ α) (h₂ : IsVAtZ v₂ α) : v₁ = v₂ := by
  obtain ⟨_, s₁, hs₁, hp₁⟩ := h₁
  obtain ⟨_, s₂, hs₂, hp₂⟩ := h₂
  exact vseq_agree hM hs₁ hs₂ hp₁ hp₂

private lemma vat_mem_iff {v α z : M} (hv : IsVAtZ v α) :
    MemZ z v ↔ ∃ δ : M, MemZ δ α ∧ ∃ u : M, IsVAtZ u δ ∧ SubZ z u := by
  obtain ⟨hαOrd, s, hs, hps⟩ := hv
  have ⟨_, a, ha, _, hs_d, _, hs_r⟩ := hs
  have hαa : MemZ α a := (ha α).mpr (Or.inr rfl)
  rw [hs_r α v hαa hps z]
  constructor
  · rintro ⟨δ, hδα, u, hδu, hzu⟩
    have hδOrd : IsOrdZ δ := ord_mem hαOrd hδα
    obtain ⟨r, hr, hr_p⟩ := vseq_restrict hM hs ha ((ha δ).mpr (Or.inl hδα))
    obtain ⟨b, hb⟩ := exists_succ hM δ
    exact ⟨δ, hδα, u, ⟨hδOrd, r, hr, (hr_p δ u).mpr ⟨b, hb, (hb δ).mpr (Or.inr rfl), hδu⟩⟩, hzu⟩
  · rintro ⟨δ, hδα, u, ⟨_, r, hr, hru⟩, hzu⟩
    obtain ⟨u', hδu'⟩ := hs_d δ ((ha δ).mpr (Or.inl hδα))
    have huEq : u' = u := vseq_agree hM hs hr hδu' hru
    subst huEq
    exact ⟨δ, hδα, u', hδu', hzu⟩

/-! ### Part 5: `ω`-recursion for `x ↦ jApp x` in `ZF(j)` -/

private lemma j_iter_seq {w : M} (hw : IsOmegaZ w) (a₀ : M) :
    ∃ f : M,
      (∀ n : M, MemZ n w → ∃ y : M, PairInZ f n y) ∧
      (∀ n y₁ y₂ : M, MemZ n w → PairInZ f n y₁ → PairInZ f n y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ f e a₀) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n → PairInZ f n y₁ → PairInZ f s y₂ → y₂ = jApp y₁) := by
  let approxF : SFormulaJ :=
    exJ 20 (incl.onBoundedFormula (isSucc 20 0) ⊓
      allJ 21 (memJ 21 1 ⟹ exJ 22 (memJ 22 20 ⊓ exJ 23 (incl.onBoundedFormula (isPair 21 22 23)))) ⊓
      allJ 22 (memJ 22 20 ⟹ exJ 23 (incl.onBoundedFormula (pairIn 1 22 23))) ⊓
      allJ 22 (allJ 23 (allJ 24 ((incl.onBoundedFormula (pairIn 1 22 23) ⊓
        incl.onBoundedFormula (pairIn 1 22 24)) ⟹ eqJ 23 24))) ⊓
      allJ 25 (incl.onBoundedFormula (isEmpty 25) ⟹ incl.onBoundedFormula (pairIn 1 25 2)) ⊓
      allJ 22 (allJ 26 (allJ 23 (allJ 24
        ((memJ 22 0 ⊓ incl.onBoundedFormula (isSucc 26 22) ⊓
          incl.onBoundedFormula (pairIn 1 22 23) ⊓ incl.onBoundedFormula (pairIn 1 26 24)) ⟹
          Term.equal (jTerm 23) (Term.var 24))))))
  have hSafeApprox : SafeJ approxF :=
    safeJ_exJ (safeJ_inf (safeJ_inf (safeJ_inf (safeJ_inf (safeJ_inf
      (safeJ_of_safe (safe_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (safeJ_allJ (safeJ_imp (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (safeJ_exJ (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
      (safeJ_allJ (safeJ_imp (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (safeJ_exJ (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
      (safeJ_allJ (safeJ_allJ (safeJ_allJ (safeJ_imp
        (safeJ_inf (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (safeJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
      (safeJ_allJ (safeJ_imp (safeJ_of_safe (safe_isEmpty (Or.inl (by omega))))
        (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
      (safeJ_allJ (safeJ_allJ (safeJ_allJ (safeJ_allJ (safeJ_imp
        (safeJ_inf (safeJ_inf (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (safeJ_of_safe (safe_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
          (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (safeJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))))))))
  let va : ℕ → M := Function.update (fun _ => a₀) 2 a₀
  let IsApprox (n g : M) : Prop :=
    ∃ s : M, IsSuccZ s n ∧
      (∀ p : M, MemZ p g → ∃ i : M, MemZ i s ∧ ∃ y : M, IsPairZ p i y) ∧
      (∀ i : M, MemZ i s → ∃ y : M, PairInZ g i y) ∧
      (∀ i y₁ y₂ : M, PairInZ g i y₁ → PairInZ g i y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ g e a₀) ∧
      (∀ i i' y₁ y₂ : M, MemZ i n → IsSuccZ i' i → PairInZ g i y₁ → PairInZ g i' y₂ → jApp y₁ = y₂)
  have happrox : ∀ n g : M, Formula.Realize approxF (Function.update (Function.update va 0 n) 1 g) ↔
      IsApprox n g := by
    intro n g
    simp only [approxF, IsApprox, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_imp,
      realize_memJ, realize_eqJ, Formula.realize_equal, realize_jTerm, Term.realize_var,
      realize_onBoundedFormula_formula,
      r_isSucc (s := 20) (z := 0) _ (by omega) (by omega),
      r_isPair (z := 21) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_pairIn (f := 1) (a := 22) (b := 23) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 22) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isEmpty (x := 25) _ (by omega),
      r_pairIn (f := 1) (a := 25) (b := 2) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isSucc (s := 26) (z := 22) _ (by omega) (by omega),
      r_pairIn (f := 1) (a := 26) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [va, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 25),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (22 : ℕ) ≠ 26),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 23),
      Function.update_of_ne (by omega : (26 : ℕ) ≠ 24)]
    refine exists_congr fun s => ?_
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, h3, fun i y₁ y₂ p1 p2 => h4 i y₁ y₂ ⟨p1, p2⟩, h5,
        fun i i' y₁ y₂ a b c d => h6 i i' y₁ y₂ ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun i y₁ y₂ ⟨p1, p2⟩ => h4 i y₁ y₂ p1 p2⟩, h5⟩,
        fun i i' y₁ y₂ ⟨⟨⟨a, b⟩, c⟩, d⟩ => h6 i i' y₁ y₂ a b c d⟩
  have hagree : ∀ n m g₁ g₂ : M, MemZ n w → MemZ m w → IsApprox n g₁ → IsApprox m g₂ →
      ∀ i y₁ y₂ : M, MemZ i w → PairInZ g₁ i y₁ → PairInZ g₂ i y₂ → y₁ = y₂ := by
    intro n m g₁ g₂ hnw hmw hg₁ hg₂
    let agF : SFormulaJ := allJ 20 (allJ 21
      ((incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (pairIn 3 0 21)) ⟹ eqJ 20 21))
    have hSafeAg : SafeJ agF :=
      safeJ_allJ (safeJ_allJ (safeJ_imp
        (safeJ_inf (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (safeJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let vag : ℕ → M := Function.update (Function.update (fun _ => w) 2 g₁) 3 g₂
    have hag : ∀ i : M, Formula.Realize agF (Function.update vag 0 i) ↔
        ∀ y₁ y₂ : M, PairInZ g₁ i y₁ → PairInZ g₂ i y₂ → y₁ = y₂ := fun i => by
      simp only [agF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vag]
    intro i y₁ y₂ hiw p1 p2
    refine (hag i).mp (omega_indJ hM hw agF hSafeAg vag ?_ ?_ i hiw) y₁ y₂ p1 p2
    · intro e he
      refine (hag e).mpr fun y₁ y₂ p1' p2' => ?_
      exact (hg₁.choose_spec.2.2.2.1 e y₁ a₀ p1' (hg₁.choose_spec.2.2.2.2.1 e he)).trans
        (hg₂.choose_spec.2.2.2.1 e y₂ a₀ p2' (hg₂.choose_spec.2.2.2.2.1 e he)).symm
    · intro k s hkw hs ih
      have ih' := (hag k).mp ih
      refine (hag s).mpr fun y₁ y₂ ⟨p1', hp1', h1⟩ ⟨p2', hp2', h2⟩ => ?_
      rcases hg₁ with ⟨sn, hsn, hdom1, htot1, _, _, hst1⟩
      rcases hg₂ with ⟨sm, hsm, hdom2, htot2, _, _, hst2⟩
      obtain ⟨i1, hi1, _, hq1⟩ := hdom1 p1' h1
      obtain ⟨rfl, _⟩ := kpair_inj hM hp1' hq1
      obtain ⟨i2, hi2, _, hq2⟩ := hdom2 p2' h2
      obtain ⟨rfl, _⟩ := kpair_inj hM hp2' hq2
      have hkn : MemZ k n := by
        rcases (hsn s).mp hi1 with h | rfl
        · exact (ord_mem (omega_ord hM hw) hnw).1 s h k ((hs k).mpr (Or.inr rfl))
        · exact (hs k).mpr (Or.inr rfl)
      have hkm : MemZ k m := by
        rcases (hsm s).mp hi2 with h | rfl
        · exact (ord_mem (omega_ord hM hw) hmw).1 s h k ((hs k).mpr (Or.inr rfl))
        · exact (hs k).mpr (Or.inr rfl)
      obtain ⟨z₁, hz₁⟩ := htot1 k ((hsn k).mpr (Or.inl hkn))
      obtain ⟨z₂, hz₂⟩ := htot2 k ((hsm k).mpr (Or.inl hkm))
      have hz : z₁ = z₂ := ih' z₁ z₂ hz₁ hz₂
      rw [← hst1 k s z₁ y₁ hkn hs hz₁ ⟨p1', hp1', h1⟩, ← hst2 k s z₂ y₂ hkm hs hz₂ ⟨p2', hp2', h2⟩, hz]
  have hex : ∀ n : M, MemZ n w → ∃ g : M, IsApprox n g := by
    let exF : SFormulaJ := exJ 1 approxF
    have hSafeEx : SafeJ exF := safeJ_exJ hSafeApprox
    have hexF : ∀ n : M, Formula.Realize exF (Function.update va 0 n) ↔ ∃ g : M, IsApprox n g := fun n => by
      simp only [exF, realize_exJ]; exact exists_congr fun g => happrox n g
    intro n hnw
    refine (hexF n).mp (omega_indJ hM hw exF hSafeEx va ?_ ?_ n hnw)
    · intro e he
      refine (hexF e).mpr ?_
      obtain ⟨se, hse⟩ := exists_succ hM e
      obtain ⟨p0, hp0⟩ := exists_kpair hM e a₀
      obtain ⟨g, hg⟩ := exists_sing hM p0
      refine ⟨g, se, hse, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg; rw [(hg p).mp hpg]; exact ⟨e, (hse e).mpr (Or.inr rfl), a₀, hp0⟩
      · intro i hi
        rcases (hse i).mp hi with hie | rfl
        · exact absurd hie (he i)
        · exact ⟨a₀, p0, hp0, (hg p0).mpr rfl⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rw [(hg p1).mp h1] at hp1; rw [(hg p2).mp h2] at hp2
        exact (kpair_inj hM hp1 hp2).2
      · intro e' he'
        rw [ax_ext hM e' e fun z => ⟨fun h => absurd h (he' z), fun h => absurd h (he z)⟩]
        exact ⟨p0, hp0, (hg p0).mpr rfl⟩
      · intro i _ _ _ hie; exact absurd hie (he i)
    · intro n s hnw hs ih
      obtain ⟨g, sn, hsn, hdom, htot, huniq, hemp, hst⟩ := (hexF n).mp ih
      have hss_eq : s = sn := ax_ext hM s sn fun z => by rw [hs z, hsn z]
      subst hss_eq
      obtain ⟨yn, hyn⟩ := htot n ((hsn n).mpr (Or.inr rfl))
      obtain ⟨p_new, hp_new⟩ := exists_kpair hM s (jApp yn)
      obtain ⟨sp, hsp⟩ := exists_sing hM p_new
      obtain ⟨g', hg'⟩ := exists_bunion hM g sp
      obtain ⟨ss, hss⟩ := exists_succ hM s
      have hne_s : ∀ i : M, MemZ i s → i ≠ s := fun i his h => mem_irrefl hM s (h ▸ his)
      refine (hexF s).mpr ⟨g', ss, hss, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hpsp
        · obtain ⟨i, his, y, hp⟩ := hdom p hpg
          exact ⟨i, (hss i).mpr (Or.inl his), y, hp⟩
        · rw [(hsp p).mp hpsp]; exact ⟨s, (hss s).mpr (Or.inr rfl), jApp yn, hp_new⟩
      · intro i hiss
        rcases (hss i).mp hiss with his | rfl
        · obtain ⟨y, p, hp, hpg⟩ := htot i his
          exact ⟨y, p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨jApp yn, p_new, hp_new, (hg' p_new).mpr (Or.inr ((hsp p_new).mpr rfl))⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rcases (hg' p1).mp h1 with h1g | h1s <;> rcases (hg' p2).mp h2 with h2g | h2s
        · exact huniq i y₁ y₂ ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
        · obtain ⟨i1, hi1s, _, hp1'⟩ := hdom p1 h1g
          have hi1 : i = i1 := (kpair_inj hM hp1 hp1').1
          rw [(hsp p2).mp h2s] at hp2
          exact absurd (hi1.symm.trans (kpair_inj hM hp2 hp_new).1) (hne_s i1 hi1s)
        · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
          have hi2 : i = i2 := (kpair_inj hM hp2 hp2').1
          rw [(hsp p1).mp h1s] at hp1
          exact absurd (hi2.symm.trans (kpair_inj hM hp1 hp_new).1) (hne_s i2 hi2s)
        · rw [(hsp p1).mp h1s] at hp1; rw [(hsp p2).mp h2s] at hp2
          exact (kpair_inj hM hp1 hp2).2
      · intro e he
        obtain ⟨p, hp, hpg⟩ := hemp e he
        exact ⟨p, hp, (hg' p).mpr (Or.inl hpg)⟩
      · intro i i' y₁ y₂ his hii' ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        have h1g : MemZ p1 g := ((hg' p1).mp h1).resolve_right fun h1s => by
          rw [(hsp p1).mp h1s] at hp1
          exact hne_s i his (kpair_inj hM hp1 hp_new).1
        rcases (hsn i).mp his with hin | hi_eq
        · have hi'_ne_s : i' ≠ s := by
            intro heq; rw [heq] at hii'
            rcases (hii' n).mp ((hsn n).mpr (Or.inr rfl)) with hni | hni_eq
            · exact mem_asymm hM hin hni
            · rw [hni_eq] at hin; exact mem_irrefl hM i hin
          have h2g : MemZ p2 g := ((hg' p2).mp h2).resolve_right fun h2s => by
            rw [(hsp p2).mp h2s] at hp2
            exact hi'_ne_s (kpair_inj hM hp2 hp_new).1
          exact hst i i' y₁ y₂ hin hii' ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
        · rw [hi_eq] at hii' hp1
          have hi'_eq_s : i' = s := ax_ext hM i' s fun z => by rw [hii' z, hsn z]
          rw [hi'_eq_s] at hp2
          have hy1 : y₁ = yn := huniq n y₁ yn ⟨p1, hp1, h1g⟩ hyn
          have hy2 : y₂ = jApp yn := by
            rcases (hg' p2).mp h2 with h2g | h2s
            · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
              exact absurd (kpair_inj hM hp2 hp2').1.symm (hne_s i2 hi2s)
            · rw [(hsp p2).mp h2s] at hp2
              exact (kpair_inj hM hp2 hp_new).2
          rw [hy1, hy2]
  have hne3_approx : (3 : ℕ) ∉ approxF.freeVarFinset := by
    intro h3
    have hfv_pairIn : ∀ {f a b r : ℕ}, r ∈ (pairIn f a b).freeVarFinset → r = f ∨ r = a ∨ r = b := by
      intro f a b r hr
      obtain ⟨h, hne11⟩ := mem_freeVarFinset_ex hr
      rcases mem_freeVarFinset_inf h with h1 | h2
      · obtain ⟨h1, hne10⟩ := mem_freeVarFinset_all h1
        rcases mem_freeVarFinset_iff h1 with h1a | h1b
        · rcases mem_freeVarFinset_mem h1a with rfl | rfl <;> [exact absurd rfl hne10; exact absurd rfl hne11]
        · rcases mem_freeVarFinset_sup h1b with hs | hd
          · obtain ⟨hs, hne8⟩ := mem_freeVarFinset_all hs
            rcases mem_freeVarFinset_iff hs with ha | hb
            · rcases mem_freeVarFinset_mem ha with rfl | rfl <;> [exact absurd rfl hne8; exact absurd rfl hne10]
            · rcases mem_freeVarFinset_eq hb with rfl | rfl <;> [exact absurd rfl hne8; exact Or.inr (Or.inl rfl)]
          · obtain ⟨hd, hne9⟩ := mem_freeVarFinset_all hd
            rcases mem_freeVarFinset_iff hd with ha | hb
            · rcases mem_freeVarFinset_mem ha with rfl | rfl <;> [exact absurd rfl hne9; exact absurd rfl hne10]
            · rcases mem_freeVarFinset_sup hb with hc | hd'
              · rcases mem_freeVarFinset_eq hc with rfl | rfl <;> [exact absurd rfl hne9; exact Or.inr (Or.inl rfl)]
              · rcases mem_freeVarFinset_eq hd' with rfl | rfl <;> [exact absurd rfl hne9; exact Or.inr (Or.inr rfl)]
      · rcases mem_freeVarFinset_mem h2 with rfl | rfl <;> [exact absurd rfl hne11; exact Or.inl rfl]
    have hfv_succ : ∀ {s z r : ℕ}, r ∈ (isSucc s z).freeVarFinset → r = s ∨ r = z := by
      intro s z r hr
      obtain ⟨h, hne⟩ := mem_freeVarFinset_all hr
      rcases mem_freeVarFinset_iff h with h1 | h2
      · rcases mem_freeVarFinset_mem h1 with rfl | rfl <;> [exact absurd rfl hne; exact Or.inl rfl]
      · rcases mem_freeVarFinset_sup h2 with h2a | h2b
        · rcases mem_freeVarFinset_mem h2a with rfl | rfl <;> [exact absurd rfl hne; exact Or.inr rfl]
        · rcases mem_freeVarFinset_eq h2b with rfl | rfl <;> [exact absurd rfl hne; exact Or.inr rfl]
    obtain ⟨h, _⟩ := mem_freeVarFinset_exJ h3
    rcases mem_freeVarFinset_inf h with h15 | h6
    · rcases mem_freeVarFinset_inf h15 with h14 | h5
      · rcases mem_freeVarFinset_inf h14 with h13 | h4
        · rcases mem_freeVarFinset_inf h13 with h12 | h3'
          · rcases mem_freeVarFinset_inf h12 with h1 | h2
            · rcases hfv_succ (mem_freeVarFinset_onBoundedFormula incl _ h1) with h' | h' <;> omega
            · obtain ⟨h2, _⟩ := mem_freeVarFinset_allJ h2
              rcases mem_freeVarFinset_imp h2 with ha | hb
              · rcases mem_freeVarFinset_memJ ha with h' | h' <;> omega
              · obtain ⟨hb, _⟩ := mem_freeVarFinset_exJ hb
                rcases mem_freeVarFinset_inf hb with hc | hd
                · rcases mem_freeVarFinset_memJ hc with h' | h' <;> omega
                · obtain ⟨hd, _⟩ := mem_freeVarFinset_exJ hd
                  have hd' := mem_freeVarFinset_onBoundedFormula incl _ hd
                  obtain ⟨hd', _⟩ := mem_freeVarFinset_all hd'
                  rcases mem_freeVarFinset_iff hd' with ha' | hb'
                  · rcases mem_freeVarFinset_mem ha' with h' | h' <;> omega
                  · rcases mem_freeVarFinset_sup hb' with hs | hd''
                    · obtain ⟨hs, _⟩ := mem_freeVarFinset_all hs
                      rcases mem_freeVarFinset_iff hs with x1 | x2
                      · rcases mem_freeVarFinset_mem x1 with h' | h' <;> omega
                      · rcases mem_freeVarFinset_eq x2 with h' | h' <;> omega
                    · obtain ⟨hd'', _⟩ := mem_freeVarFinset_all hd''
                      rcases mem_freeVarFinset_iff hd'' with x1 | x2
                      · rcases mem_freeVarFinset_mem x1 with h' | h' <;> omega
                      · rcases mem_freeVarFinset_sup x2 with y1 | y2
                        · rcases mem_freeVarFinset_eq y1 with h' | h' <;> omega
                        · rcases mem_freeVarFinset_eq y2 with h' | h' <;> omega
          · obtain ⟨h3', _⟩ := mem_freeVarFinset_allJ h3'
            rcases mem_freeVarFinset_imp h3' with ha | hb
            · rcases mem_freeVarFinset_memJ ha with h' | h' <;> omega
            · obtain ⟨hb, _⟩ := mem_freeVarFinset_exJ hb
              rcases hfv_pairIn (mem_freeVarFinset_onBoundedFormula incl _ hb) with h' | h' | h' <;> omega
        · obtain ⟨h4, _⟩ := mem_freeVarFinset_allJ h4
          obtain ⟨h4, _⟩ := mem_freeVarFinset_allJ h4
          obtain ⟨h4, _⟩ := mem_freeVarFinset_allJ h4
          rcases mem_freeVarFinset_imp h4 with ha | hb
          · rcases mem_freeVarFinset_inf ha with hc | hd
            · rcases hfv_pairIn (mem_freeVarFinset_onBoundedFormula incl _ hc) with h' | h' | h' <;> omega
            · rcases hfv_pairIn (mem_freeVarFinset_onBoundedFormula incl _ hd) with h' | h' | h' <;> omega
          · rcases mem_freeVarFinset_eqJ hb with h' | h' <;> omega
      · obtain ⟨h5, _⟩ := mem_freeVarFinset_allJ h5
        rcases mem_freeVarFinset_imp h5 with ha | hb
        · have ha' := mem_freeVarFinset_onBoundedFormula incl _ ha
          obtain ⟨ha', _⟩ := mem_freeVarFinset_all ha'
          rcases mem_freeVarFinset_mem (mem_freeVarFinset_not ha') with h' | h' <;> omega
        · rcases hfv_pairIn (mem_freeVarFinset_onBoundedFormula incl _ hb) with h' | h' | h' <;> omega
    · obtain ⟨h6, _⟩ := mem_freeVarFinset_allJ h6
      obtain ⟨h6, _⟩ := mem_freeVarFinset_allJ h6
      obtain ⟨h6, _⟩ := mem_freeVarFinset_allJ h6
      obtain ⟨h6, _⟩ := mem_freeVarFinset_allJ h6
      rcases mem_freeVarFinset_imp h6 with ha | hb
      · rcases mem_freeVarFinset_inf ha with h123 | h4
        · rcases mem_freeVarFinset_inf h123 with h12 | h3'
          · rcases mem_freeVarFinset_inf h12 with h1 | h2
            · rcases mem_freeVarFinset_memJ h1 with h' | h' <;> omega
            · rcases hfv_succ (mem_freeVarFinset_onBoundedFormula incl _ h2) with h' | h' <;> omega
          · rcases hfv_pairIn (mem_freeVarFinset_onBoundedFormula incl _ h3') with h' | h' | h' <;> omega
        · rcases hfv_pairIn (mem_freeVarFinset_onBoundedFormula incl _ h4) with h' | h' | h' <;> omega
      · rcases mem_freeVarFinset_jEq hb with h' | h' <;> omega
  obtain ⟨G₀, hG₀⟩ := ax_collJ hM approxF 0 1 (by omega) (by omega) (by omega) hSafeApprox w va
    fun n hnw => by obtain ⟨g, hg⟩ := hex n hnw; exact ⟨g, (happrox n g).mpr hg⟩
  let isSomeApproxF : SFormulaJ := exJ 0 (memJ 0 3 ⊓ approxF)
  have hSafeSome : SafeJ isSomeApproxF :=
    safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeApprox)
  let vaw : ℕ → M := Function.update va 3 w
  obtain ⟨G, hG⟩ := ax_sepJ hM isSomeApproxF 1 (by omega) hSafeSome G₀ vaw
  have hGspec : ∀ g : M, MemZ g G ↔ MemZ g G₀ ∧ ∃ n : M, MemZ n w ∧ IsApprox n g := fun g => by
    rw [hG g]
    simp only [isSomeApproxF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine and_congr_right fun _ => exists_congr fun n => ?_
    have h1 : MemZ (Function.update (Function.update vaw 1 g) 0 n 0)
        (Function.update (Function.update vaw 1 g) 0 n 3) ↔ MemZ n w := by
      simp [vaw]
    have h2 : Formula.Realize approxF (Function.update (Function.update vaw 1 g) 0 n) ↔ IsApprox n g := by
      rw [← happrox n g]
      refine realize_congr_freeVar fun r hr => ?_
      have hne3 : r ≠ 3 := fun h3 => hne3_approx (h3 ▸ hr)
      by_cases h0 : r = 0
      · subst h0; simp
      · by_cases h1 : r = 1
        · subst h1; simp
        · simp [vaw, h0, h1, hne3]
    rw [h1, h2]
  obtain ⟨f, hf⟩ := ax_union hM G
  have hmem_f : ∀ n y : M, MemZ n w → PairInZ f n y →
      ∃ m g : M, MemZ m w ∧ IsApprox m g ∧ PairInZ g n y := by
    intro n y _ ⟨p, hp, hpf⟩
    obtain ⟨g, hgG, hpg⟩ := (hf p).mp hpf
    obtain ⟨_, m, hmw, hmg⟩ := (hGspec g).mp hgG
    exact ⟨m, g, hmw, hmg, p, hp, hpg⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n hnw
    obtain ⟨g, hgG₀, hng⟩ := hG₀ n hnw
    have hng' := (happrox n g).mp hng
    have hgG : MemZ g G := (hGspec g).mpr ⟨hgG₀, n, hnw, hng'⟩
    rcases hng' with ⟨sn, hsn, _, htot, _, _, _⟩
    obtain ⟨y, p, hp, hpg⟩ := htot n ((hsn n).mpr (Or.inr rfl))
    exact ⟨y, p, hp, (hf p).mpr ⟨g, hgG, hpg⟩⟩
  · intro n y₁ y₂ hnw p1 p2
    obtain ⟨m1, g1, hm1, hg1, hp1⟩ := hmem_f n y₁ hnw p1
    obtain ⟨m2, g2, hm2, hg2, hp2⟩ := hmem_f n y₂ hnw p2
    exact hagree m1 m2 g1 g2 hm1 hm2 hg1 hg2 n y₁ y₂ hnw hp1 hp2
  · intro e he
    obtain ⟨e', he', he'w⟩ := hw.1.1
    rw [ax_ext hM e e' fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he' z)⟩]
    obtain ⟨g, hgG₀, heg⟩ := hG₀ e' he'w
    have heg' := (happrox e' g).mp heg
    have hgG : MemZ g G := (hGspec g).mpr ⟨hgG₀, e', he'w, heg'⟩
    obtain ⟨p, hp, hpg⟩ := heg'.choose_spec.2.2.2.2.1 e' he'
    exact ⟨p, hp, (hf p).mpr ⟨g, hgG, hpg⟩⟩
  · intro n s y₁ y₂ hnw hs p1 p2
    obtain ⟨s', hs', hs'w⟩ := hw.1.2 n hnw
    have hss' : s = s' := ax_ext hM s s' fun z => by rw [hs z, hs' z]
    subst hss'
    obtain ⟨g, hgG₀, hsg⟩ := hG₀ s hs'w
    have hsg' := (happrox s g).mp hsg
    rcases hsg' with ⟨ss, hss, hdom, htot, hu, he, hst⟩
    have hsg_all : IsApprox s g := ⟨ss, hss, hdom, htot, hu, he, hst⟩
    obtain ⟨z₁, hz₁⟩ := htot n ((hss n).mpr (Or.inl ((hs n).mpr (Or.inr rfl))))
    obtain ⟨z₂, hz₂⟩ := htot s ((hss s).mpr (Or.inr rfl))
    obtain ⟨m1, g1, hm1, hg1, hp1⟩ := hmem_f n y₁ hnw p1
    obtain ⟨m2, g2, hm2, hg2, hp2⟩ := hmem_f s y₂ hs'w p2
    have hy1 : y₁ = z₁ := hagree m1 s g1 g hm1 hs'w hg1 hsg_all n y₁ z₁ hnw hp1 hz₁
    have hy2 : y₂ = z₂ := hagree m2 s g2 g hm2 hs'w hg2 hsg_all s y₂ z₂ hs'w hp2 hz₂
    rw [hy1, hy2]
    exact (hst n s z₁ z₂ ((hs n).mpr (Or.inr rfl)) hs hz₁ hz₂).symm

/-! ### Part 6: Critical point `κ₀`, `j ↾ V_{κ₀} = id`, regularity, inaccessibility, measurability -/

private lemma exists_crit_point [Nonempty M] :
    ∃ κ₀ : M, IsCritPointJ κ₀ ∧ MemZ κ₀ (jApp κ₀) := by
  have hnot_fix : ¬ (M ⊨ closeJ fixesOrdinalsFormula) := by
    intro hfix
    refine KunenZF.nontrivial_moves_ordinal_nonempty (M := M) ⟨fun σ hσ => ?_⟩
    rcases hσ with h | rfl
    · exact hM.realize_of_mem σ h
    · exact hfix
  have hex_moved : ∃ α : M, IsOrdZ α ∧ jApp α ≠ α := by
    by_contra hnone
    push Not at hnone
    refine hnot_fix (closeJ_of_forall fun v => ?_)
    simp only [fixesOrdinalsFormula, realize_allJ, Formula.realize_imp, Formula.realize_equal,
      realize_jTerm, Term.realize_var, r_isOrdinalJ (α := 0) _ (by omega)]
    intro α hα
    exact hnone α hα
  obtain ⟨α₀, hα₀_ord, hα₀_ne⟩ := hex_moved
  obtain ⟨sα₀, hsα₀⟩ := exists_succ hM α₀
  let movedF : SFormulaJ := ∼(Term.equal (jTerm 0) (Term.var 0))
  have hSafeMoved : SafeJ movedF := safeJ_not (safeJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨Mset, hMset⟩ := ax_sepJ hM movedF 0 (by omega) hSafeMoved sα₀ (fun _ => α₀)
  have hMspec : ∀ α : M, MemZ α Mset ↔ MemZ α sα₀ ∧ jApp α ≠ α := fun α => by
    rw [hMset α]; simp [movedF, Formula.realize_equal, realize_jTerm]
  obtain ⟨κ₀, hκM, hκ_min⟩ :=
    ax_found hM Mset ⟨α₀, (hMspec α₀).mpr ⟨(hsα₀ α₀).mpr (Or.inr rfl), hα₀_ne⟩⟩
  obtain ⟨hκsα₀, hjκ_ne⟩ := (hMspec κ₀).mp hκM
  have hκ_ord : IsOrdZ κ₀ := ord_mem (ord_succ hα₀_ord hsα₀) hκsα₀
  have hκ_fix_below : ∀ β : M, MemZ β κ₀ → jApp β = β := fun β hβκ => by
    by_contra hne
    exact hκ_min β ⟨hβκ, (hMspec β).mpr ⟨(ord_succ hα₀_ord hsα₀).1 κ₀ hκsα₀ β hβκ, hne⟩⟩
  exact ⟨κ₀, ⟨hκ_ord, hjκ_ne, hκ_fix_below⟩, (j_ord_le hM hκ_ord).resolve_right (Ne.symm hjκ_ne)⟩

private lemma omega_mem_crit {w κ₀ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ₀) :
    MemZ w κ₀ := by
  rcases ord_trichotomy hM (omega_ord hM hw) hκ.1 with hlt | rfl | hgt
  · exact hlt
  · exact absurd (j_omega hM hw) hκ.2.1
  · exact absurd (j_fixes_omega hM hw κ₀ hgt) hκ.2.1

private lemma crit_isCard {κ₀ : M} (hκ : IsCritPointJ κ₀) (hκ_lt : MemZ κ₀ (jApp κ₀)) :
    IsCardZ κ₀ := by
  refine ⟨hκ.1, fun α hακ ⟨f, hf⟩ => ?_⟩
  have hjf : IsInjZ (jApp f) (jApp κ₀) (jApp α) := by
    let v : ℕ → M := Function.update (Function.update (fun _ => α) 0 f) 1 κ₀
    have h0 : Formula.Realize (isInjection 0 1 2) v := by
      rw [r_isInjection (f := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simpa [v] using hf
    have h1 := (ax_elem hM (isInjection 0 1 2) v).mp h0
    rw [r_isInjection (f := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h1
    simpa [v, Function.comp] using h1
  rw [hκ.2.2 α hακ] at hjf
  obtain ⟨β, hβα, hβp⟩ := hjf.1.1 κ₀ hκ_lt
  have hβκ : MemZ β κ₀ := hκ.1.1 α hακ β hβα
  have hjβ : jApp β = β := hκ.2.2 β hβκ
  let hitF : SFormula := ex 20 (mem 20 1 ⊓ pairIn 0 20 2)
  let v : ℕ → M := Function.update (Function.update (fun _ => β) 0 f) 1 κ₀
  have hhit : (∃ ξ : M, MemZ ξ κ₀ ∧ PairInZ f ξ β) ↔
      (∃ ξ : M, MemZ ξ (jApp κ₀) ∧ PairInZ (jApp f) ξ (jApp β)) := by
    have hel := ax_elem hM hitF v
    simpa [hitF, v, realize_ex, Formula.realize_inf, realize_mem,
      r_pairIn (f := 0) (a := 20) (b := 2) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using hel
  obtain ⟨ξ₀, hξ₀κ, hfξ₀β⟩ := hhit.mpr ⟨κ₀, hκ_lt, hjβ.symm ▸ hβp⟩
  have hjξ₀β : PairInZ (jApp f) ξ₀ β := by
    rw [← hκ.2.2 ξ₀ hξ₀κ, ← hjβ]
    exact (j_pairIn hM f ξ₀ β).mp hfξ₀β
  have hξ₀_eq : ξ₀ = κ₀ := hjf.2 ξ₀ κ₀ β (((j_ord hM κ₀).mp hκ.1).1 κ₀ hκ_lt ξ₀ hξ₀κ)
    hκ_lt hjξ₀β hβp
  exact mem_irrefl hM κ₀ (hξ₀_eq ▸ hξ₀κ)

/-- Every element of `V_β` for `β ∈ κ₀` is fixed pointwise by `j` (choice-free, by Foundation on `β`). -/
private lemma j_fixes_V_below_crit {κ₀ : M} (hκ : IsCritPointJ κ₀) :
    ∀ β u x : M, MemZ β κ₀ → IsVAtZ u β → MemZ x u → jApp x = x := by
  let badF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isVAtF 20 0) ⊓ memJ 21 20 ⊓ ∼(Term.equal (jTerm 21) (Term.var 21))))
  have hSafeBad : SafeJ badF :=
    safeJ_exJ (safeJ_exJ (safeJ_inf (safeJ_inf
      (safeJ_of_safe (safe_isVAtF (Or.inl (by omega)) (Or.inl (by omega))))
      (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (safeJ_not (safeJ_jEq (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad κ₀ (fun _ => κ₀)
  have hBspec : ∀ β : M, MemZ β B ↔
      MemZ β κ₀ ∧ ∃ u x : M, IsVAtZ u β ∧ MemZ x u ∧ jApp x ≠ x := fun β => by
    rw [hB β]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
      realize_jTerm, Term.realize_var, realize_memJ, realize_onBoundedFormula_formula,
      r_isVAtF (u := 20) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
    simp [and_assoc]
  intro β₀ u₀ x₀ hβ₀ hu₀ hx₀
  by_contra hne₀
  obtain ⟨β, hβB, hmin⟩ := ax_found hM B ⟨β₀, (hBspec β₀).mpr ⟨hβ₀, u₀, x₀, hu₀, hx₀, hne₀⟩⟩
  obtain ⟨hβκ, u, x, hu, hxu, hne⟩ := (hBspec β).mp hβB
  obtain ⟨δ, hδβ, u', hu', hxu'⟩ := (vat_mem_iff hM hu).mp hxu
  have hδκ : MemZ δ κ₀ := hκ.1.1 β hβκ δ hδβ
  have hjδ : jApp δ = δ := hκ.2.2 δ hδκ
  have hju' : jApp u' = u' := vat_uniq hM (hjδ ▸ (j_vat hM u' δ).mp hu') hu'
  have hfix_u' : ∀ z : M, MemZ z u' → jApp z = z := fun z hzu' => by
    by_contra hzne
    exact hmin δ ⟨hδβ, (hBspec δ).mpr ⟨hδκ, u', z, hu', hzu', hzne⟩⟩
  have hjx_sub : SubZ (jApp x) u' := hju' ▸ (j_subset hM x u').mp hxu'
  refine hne (ax_ext hM (jApp x) x fun z => ?_)
  constructor
  · intro hzjx
    have hzu' : MemZ z u' := hjx_sub z hzjx
    exact (j_mem hM z x).mpr ((hfix_u' z hzu').symm ▸ hzjx)
  · intro hzx
    have hzu' : MemZ z u' := hxu' z hzx
    exact hfix_u' z hzu' ▸ (j_mem hM z x).mp hzx

/-- Every element of `V_{κ₀}` is fixed pointwise by `j` (choice-free). -/
private lemma j_fixes_V_crit {κ₀ : M} (hκ : IsCritPointJ κ₀) :
    ∀ v x : M, IsVAtZ v κ₀ → MemZ x v → jApp x = x := by
  intro v x hv hxv
  obtain ⟨δ, hδκ, u, hu, hxu⟩ := (vat_mem_iff hM hv).mp hxv
  have hjδ : jApp δ = δ := hκ.2.2 δ hδκ
  have hju : jApp u = u := vat_uniq hM (hjδ ▸ (j_vat hM u δ).mp hu) hu
  have hfix_u : ∀ z : M, MemZ z u → jApp z = z := fun z hzu =>
    j_fixes_V_below_crit hM hκ δ u z hδκ hu hzu
  have hjx_sub : SubZ (jApp x) u := hju ▸ (j_subset hM x u).mp hxu
  exact ax_ext hM (jApp x) x fun z =>
    ⟨fun hzjx => (j_mem hM z x).mpr ((hfix_u z (hjx_sub z hzjx)).symm ▸ hzjx),
     fun hzx => hfix_u z (hxu z hzx) ▸ (j_mem hM z x).mp hzx⟩

/-- Shared elementarity-pullback bound for functions `f : A → κ₀` when `j(A) = A` and `j ↾ A = id`. -/
private lemma crit_bound_fun {κ₀ A f : M} (hκ : IsCritPointJ κ₀) (hκ_lt : MemZ κ₀ (jApp κ₀))
    (hjA : jApp A = A) (hfixA : ∀ x : M, MemZ x A → jApp x = x) (hf : IsFunZ f A κ₀) :
    ∃ γ : M, MemZ γ κ₀ ∧ ∀ x y : M, MemZ x A → PairInZ f x y → MemZ y γ := by
  let bdF : SFormula := ex 20 (mem 20 2 ⊓ all 21 (all 22 ((mem 21 1 ⊓ pairIn 0 21 22) ⟹ mem 22 20)))
  let v : ℕ → M := Function.update (Function.update (fun _ => κ₀) 0 f) 1 A
  have hbd : ∀ f' A' k' : M,
      Formula.Realize bdF (Function.update (Function.update (fun _ => k') 0 f') 1 A') ↔
      ∃ γ : M, MemZ γ k' ∧ ∀ x y : M, MemZ x A' → PairInZ f' x y → MemZ y γ := fun f' A' k' => by
    simp only [bdF, realize_ex, realize_all, Formula.realize_inf, Formula.realize_imp, realize_mem,
      r_pairIn (f := 0) (a := 21) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp only [Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
    refine exists_congr fun γ => and_congr_right fun _ => ?_
    exact ⟨fun h x y hx hp => h x y ⟨hx, hp⟩, fun h x y ⟨hx, hp⟩ => h x y hx hp⟩
  have hcomp : jApp ∘ v =
      Function.update (Function.update (fun _ => jApp κ₀) 0 (jApp f)) 1 (jApp A) := by
    ext n; by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [v, Function.comp, h0, h1]
  have hel := ax_elem hM bdF v
  rw [hbd f A κ₀, hcomp, hbd (jApp f) (jApp A) (jApp κ₀)] at hel
  refine hel.mpr ⟨κ₀, hκ_lt, fun x y hx hp => ?_⟩
  have hxA : MemZ x A := hjA ▸ hx
  obtain ⟨y₀, hy₀κ, hxy₀⟩ := hf.1 x hxA
  have hjxy₀ : PairInZ (jApp f) x y₀ := by
    rw [← hfixA x hxA, ← hκ.2.2 y₀ hy₀κ]
    exact (j_pairIn hM f x y₀).mp hxy₀
  have hy_eq : y = y₀ := (j_fun hM hf).2 x y y₀ hx hp hjxy₀
  exact hy_eq ▸ hy₀κ

private lemma crit_regular {w κ₀ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ₀)
    (hκ_lt : MemZ κ₀ (jApp κ₀)) : IsRegularCardZ κ₀ := by
  have hwκ : MemZ w κ₀ := omega_mem_crit hM hw hκ
  refine ⟨crit_isCard hM hκ hκ_lt, ⟨w, hw, hκ.1.1 w hwκ⟩, fun α hακ g hg => ?_⟩
  exact crit_bound_fun hM hκ hκ_lt (hκ.2.2 α hακ) (fun x hx => hκ.2.2 x (hκ.1.1 α hακ x hx)) hg

private lemma crit_inaccessible {w κ₀ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ₀)
    (hκ_lt : MemZ κ₀ (jApp κ₀)) : IsInaccessibleZ κ₀ := by
  refine ⟨hκ.1, ⟨w, hw, omega_mem_crit hM hw hκ⟩, fun α v f hακ hv hf => ?_⟩
  have hjα : jApp α = α := hκ.2.2 α hακ
  have hjv : jApp v = v := vat_uniq hM (hjα ▸ (j_vat hM v α).mp hv) hv
  exact crit_bound_fun hM hκ hκ_lt hjv (fun x hx => j_fixes_V_below_crit hM hκ α v x hακ hv hx) hf

private lemma crit_measurable {w κ₀ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ₀)
    (hκ_lt : MemZ κ₀ (jApp κ₀)) : IsMeasurableZ κ₀ := by
  obtain ⟨P, hP⟩ := ax_pow hM κ₀
  let uF : SFormulaJ := varMemJ 1 0
  have hSafeU : SafeJ uF := safeJ_varMemJ (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨U, hU⟩ := ax_sepJ hM uF 0 (by omega) hSafeU P (Function.update (fun _ => κ₀) 1 κ₀)
  have hUspec : ∀ X : M, MemZ X U ↔ SubZ X κ₀ ∧ MemZ κ₀ (jApp X) := fun X => by
    rw [hU X, hP X, realize_varMemJ]
    simp
  refine ⟨U, hκ.1, ⟨w, hw, omega_mem_crit hM hw hκ⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hXU; exact ((hUspec X).mp hXU).1
  · intro e he heU
    have hmem := ((hUspec e).mp heU).2
    rw [j_emp hM he] at hmem
    exact he κ₀ hmem
  · exact (hUspec κ₀).mpr ⟨fun _ h => h, hκ_lt⟩
  · intro α s hακ hs hsU
    have hjs : IsSingZ (jApp s) α := hκ.2.2 α hακ ▸ j_sing hM hs
    have heq : κ₀ = α := (hjs κ₀).mp ((hUspec s).mp hsU).2
    exact mem_irrefl hM κ₀ (heq ▸ hακ)
  · intro X Y hXU hXY hYκ
    exact (hUspec Y).mpr ⟨hYκ, (j_subset hM X Y).mp hXY κ₀ ((hUspec X).mp hXU).2⟩
  · intro X Y hXκ hYspec
    have hYκ : SubZ Y κ₀ := fun z hz => ((hYspec z).mp hz).1
    let compF : SFormula := all 20 (mem 20 2 ⇔ (mem 20 0 ⊓ ∼(mem 20 1)))
    let vc : ℕ → M := Function.update (Function.update (fun _ => Y) 0 κ₀) 1 X
    have hcomp : ∀ k' X' Y' : M,
        Formula.Realize compF (Function.update (Function.update (fun _ => Y') 0 k') 1 X') ↔
        ∀ z : M, MemZ z Y' ↔ MemZ z k' ∧ ¬ MemZ z X' := fun k' X' Y' => by
      simp [compF, realize_all, realize_mem]
    have hceq : jApp ∘ vc =
        Function.update (Function.update (fun _ => jApp Y) 0 (jApp κ₀)) 1 (jApp X) := by
      ext n; by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [vc, Function.comp, h0, h1]
    have hjY := (ax_elem hM compF vc).mp ((hcomp κ₀ X Y).mpr hYspec)
    rw [hceq, hcomp] at hjY
    by_cases hX : MemZ κ₀ (jApp X)
    · exact Or.inl ((hUspec X).mpr ⟨hXκ, hX⟩)
    · exact Or.inr ((hUspec Y).mpr ⟨hYκ, (hjY κ₀).mpr ⟨hκ_lt, hX⟩⟩)
  · intro γ F D hγκ hF hDspec
    have hDκ : SubZ D κ₀ := fun ξ hξ => ((hDspec ξ).mp hξ).1
    let interF : SFormula := all 20 (mem 20 3 ⇔
      (mem 20 0 ⊓ all 21 (all 22 ((mem 21 1 ⊓ pairIn 2 21 22) ⟹ mem 20 22))))
    let vi : ℕ → M := Function.update (Function.update (Function.update (fun _ => D) 0 κ₀) 1 γ) 2 F
    have hinter : ∀ k' g' F' D' : M,
        Formula.Realize interF (Function.update (Function.update (Function.update (fun _ => D') 0 k') 1 g') 2 F') ↔
        ∀ ξ : M, MemZ ξ D' ↔ MemZ ξ k' ∧ ∀ α A : M, MemZ α g' → PairInZ F' α A → MemZ ξ A := fun k' g' F' D' => by
      simp only [interF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
        realize_mem,
        r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
      refine forall_congr' fun ξ => iff_congr Iff.rfl (and_congr_right fun _ => ?_)
      exact ⟨fun h α A hα hp => h α A ⟨hα, hp⟩, fun h α A ⟨hα, hp⟩ => h α A hα hp⟩
    have hieq : jApp ∘ vi =
        Function.update (Function.update (Function.update (fun _ => jApp D) 0 (jApp κ₀)) 1 (jApp γ)) 2 (jApp F) := by
      ext n; by_cases h2 : n = 2 <;> by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;>
        simp [vi, Function.comp, h0, h1, h2]
    have hjD := (ax_elem hM interF vi).mp ((hinter κ₀ γ F D).mpr hDspec)
    rw [hieq, hinter] at hjD
    refine (hUspec D).mpr ⟨hDκ, (hjD κ₀).mpr ⟨hκ_lt, fun α A hαjγ hαA => ?_⟩⟩
    have hjγ : jApp γ = γ := hκ.2.2 γ hγκ
    have hαγ : MemZ α γ := hjγ ▸ hαjγ
    have hακ : MemZ α κ₀ := hκ.1.1 γ hγκ α hαγ
    obtain ⟨A₀, hA₀U, hαA₀⟩ := hF.1 α hαγ
    have hjαA₀ : PairInZ (jApp F) α (jApp A₀) := by
      rw [← hκ.2.2 α hακ]
      exact (j_pairIn hM F α A₀).mp hαA₀
    have hAeq : A = jApp A₀ := (j_fun hM hF).2 α A (jApp A₀) hαjγ hαA hjαA₀
    exact hAeq ▸ ((hUspec A₀).mp hA₀U).2
  · intro F D hF hDspec
    have hDκ : SubZ D κ₀ := fun ξ hξ => ((hDspec ξ).mp hξ).1
    let diagF : SFormula := all 20 (mem 20 2 ⇔
      (mem 20 0 ⊓ all 21 (all 22 ((mem 21 20 ⊓ pairIn 1 21 22) ⟹ mem 20 22))))
    let vd : ℕ → M := Function.update (Function.update (fun _ => D) 0 κ₀) 1 F
    have hdiag : ∀ k' F' D' : M,
        Formula.Realize diagF (Function.update (Function.update (fun _ => D') 0 k') 1 F') ↔
        ∀ ξ : M, MemZ ξ D' ↔ MemZ ξ k' ∧ ∀ α A : M, MemZ α ξ → PairInZ F' α A → MemZ ξ A := fun k' F' D' => by
      simp only [diagF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
        realize_mem,
        r_pairIn (f := 1) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
      refine forall_congr' fun ξ => iff_congr Iff.rfl (and_congr_right fun _ => ?_)
      exact ⟨fun h α A hα hp => h α A ⟨hα, hp⟩, fun h α A ⟨hα, hp⟩ => h α A hα hp⟩
    have hdeq : jApp ∘ vd =
        Function.update (Function.update (fun _ => jApp D) 0 (jApp κ₀)) 1 (jApp F) := by
      ext n; by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [vd, Function.comp, h0, h1]
    have hjD := (ax_elem hM diagF vd).mp ((hdiag κ₀ F D).mpr hDspec)
    rw [hdeq, hdiag] at hjD
    refine (hUspec D).mpr ⟨hDκ, (hjD κ₀).mpr ⟨hκ_lt, fun α A hακ hαA => ?_⟩⟩
    obtain ⟨A₀, hA₀U, hαA₀⟩ := hF.1 α hακ
    have hjαA₀ : PairInZ (jApp F) α (jApp A₀) := by
      rw [← hκ.2.2 α hακ]
      exact (j_pairIn hM F α A₀).mp hαA₀
    have hαjκ : MemZ α (jApp κ₀) := ((j_ord hM κ₀).mp hκ.1).1 κ₀ hκ_lt α hακ
    have hAeq : A = jApp A₀ := (j_fun hM hF).2 α A (jApp A₀) hαjκ hαA hjαA₀
    exact hAeq ▸ ((hUspec A₀).mp hA₀U).2

/-! ### Part 7: Assembly of the critical sequence and critical supremum package -/

private lemma main_theorem [Nonempty M] :
    ∃ w seq κ₀ lam : M,
      IsCritSeqJ w seq κ₀ lam ∧
      MemZ κ₀ (jApp κ₀) ∧
      (∀ v x : M, IsVAtZ v κ₀ → MemZ x v → jApp x = x) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n →
        PairInZ seq n y₁ → PairInZ seq s y₂ → MemZ y₁ y₂) ∧
      (∀ n y : M, MemZ n w → PairInZ seq n y →
        IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y) ∧
      IsCardZ lam ∧
      IsCofOmegaZ lam ∧
      jApp lam = lam ∧
      (∀ α : M, IsOrdZ α → MemZ κ₀ α → jApp α = α → SubZ lam α) := by
  obtain ⟨w, hw⟩ := exists_omega hM
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  obtain ⟨κ₀, hκ, hκ_lt⟩ := exists_crit_point hM
  have hw_sub_κ : SubZ w κ₀ := hκ.1.1 w (omega_mem_crit hM hw hκ)
  have hκ_reg : IsRegularCardZ κ₀ := crit_regular hM hw hκ hκ_lt
  have hκ_inacc : IsInaccessibleZ κ₀ := crit_inaccessible hM hw hκ hκ_lt
  have hκ_meas : IsMeasurableZ κ₀ := crit_measurable hM hw hκ hκ_lt
  obtain ⟨seq, hseq_tot, hseq_uniq, hseq0, hseq_step⟩ := j_iter_seq hM hw κ₀
  -- Lift regularity, choiceless strong inaccessibility, and measurability along `seq` via `omega_indJ`.
  have hseq_props : ∀ n y : M, MemZ n w → PairInZ seq n y →
      IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y := by
    let pF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⟹
      incl.onBoundedFormula (isRegCardF 20 ⊓ isInaccF 20 ⊓ isMeasF 20))
    have hSafeP : SafeJ pF :=
      safeJ_allJ (safeJ_imp
        (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (safeJ_of_safe (safe_inf (safe_inf
          (safe_isRegCardF (Or.inl (by omega)))
          (safe_isInaccF (Or.inl (by omega))))
          (safe_isMeasF (Or.inl (by omega))))))
    let vs : ℕ → M := Function.update (fun _ => seq) 2 seq
    have hp : ∀ n : M, Formula.Realize pF (Function.update vs 0 n) ↔
        ∀ y : M, PairInZ seq n y →
          IsRegularCardZ y ∧ IsInaccessibleZ y ∧ IsMeasurableZ y := fun n => by
      simp only [pF, realize_allJ, Formula.realize_imp, Formula.realize_inf,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isRegCardF (κ := 20) _ (Or.inl (by omega)),
        r_isInaccF (κ := 20) _ (Or.inl (by omega)),
        r_isMeasF (κ := 20) _ (Or.inl (by omega))]
      simp [vs, and_assoc]
    intro n y hnw hny
    refine (hp n).mp (omega_indJ hM hw pF hSafeP vs ?_ ?_ n hnw) y hny
    · intro e he
      refine (hp e).mpr fun y hpy => ?_
      have hew : MemZ e w := by
        rw [ax_ext hM e e0 fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he0 z)⟩]
        exact he0w
      rw [hseq_uniq e y κ₀ hew hpy (hseq0 e he)]
      exact ⟨hκ_reg, hκ_inacc, hκ_meas⟩
    · intro n s hnw hs ih
      refine (hp s).mpr fun y₂ hp₂ => ?_
      obtain ⟨y₁, hp₁⟩ := hseq_tot n hnw
      obtain ⟨hr, hi, hm⟩ := (hp n).mp ih y₁ hp₁
      rw [hseq_step n s y₁ y₂ hnw hs hp₁ hp₂]
      exact ⟨(j_regCard hM y₁).mp hr, (j_inacc hM y₁).mp hi, (j_meas hM y₁).mp hm⟩
  -- Prove `y ∈ j(y)` for every term `y = κ_n`, hence strict monotonicity `κ_n ∈ κ_{n+1}`.
  have hseq_lt_j : ∀ n y : M, MemZ n w → PairInZ seq n y → MemZ y (jApp y) := by
    let ltF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⟹ varMemJ 20 20)
    have hSafeLt : SafeJ ltF :=
      safeJ_allJ (safeJ_imp
        (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (safeJ_varMemJ (Or.inl (by omega)) (Or.inl (by omega))))
    let vs : ℕ → M := Function.update (fun _ => seq) 2 seq
    have hlt : ∀ n : M, Formula.Realize ltF (Function.update vs 0 n) ↔
        ∀ y : M, PairInZ seq n y → MemZ y (jApp y) := fun n => by
      simp only [ltF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        realize_varMemJ,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vs]
    intro n y hnw hny
    refine (hlt n).mp (omega_indJ hM hw ltF hSafeLt vs ?_ ?_ n hnw) y hny
    · intro e he
      refine (hlt e).mpr fun y hpy => ?_
      have hew : MemZ e w := by
        rw [ax_ext hM e e0 fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he0 z)⟩]
        exact he0w
      rw [hseq_uniq e y κ₀ hew hpy (hseq0 e he)]
      exact hκ_lt
    · intro n s hnw hs ih
      refine (hlt s).mpr fun y₂ hp₂ => ?_
      obtain ⟨y₁, hp₁⟩ := hseq_tot n hnw
      rw [hseq_step n s y₁ y₂ hnw hs hp₁ hp₂]
      exact (j_mem hM y₁ (jApp y₁)).mp ((hlt n).mp ih y₁ hp₁)
  have hseq_mono : ∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n →
      PairInZ seq n y₁ → PairInZ seq s y₂ → MemZ y₁ y₂ := by
    intro n s y₁ y₂ hnw hs hp₁ hp₂
    rw [hseq_step n s y₁ y₂ hnw hs hp₁ hp₂]
    exact hseq_lt_j n y₁ hnw hp₁
  -- Collect `Rseq = {y | ∃ n ∈ w, PairInZ seq n y}` and form `lam = ⋃ Rseq`.
  let pairF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hSafePair : SafeJ pairF :=
    safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let vseq : ℕ → M := Function.update (fun _ => seq) 2 seq
  obtain ⟨R₀, hR₀⟩ := ax_collJ hM pairF 0 1 (by omega) (by omega) (by omega) hSafePair w vseq fun n hnw => by
    obtain ⟨y, hp⟩ := hseq_tot n hnw
    have hp' : Formula.Realize pairF (Function.update (Function.update vseq 0 n) 1 y) := by
      simpa [pairF, vseq, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hp
    exact ⟨y, hp'⟩
  let inRanF : SFormulaJ := exJ 20 (memJ 20 3 ⊓ incl.onBoundedFormula (pairIn 2 20 0))
  have hSafeIR : SafeJ inRanF :=
    safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vsw : ℕ → M := Function.update vseq 3 w
  obtain ⟨Rseq, hRseq⟩ := ax_sepJ hM inRanF 0 (by omega) hSafeIR R₀ vsw
  have hRspec : ∀ y : M, MemZ y Rseq ↔ ∃ n : M, MemZ n w ∧ PairInZ seq n y := fun y => by
    rw [hRseq y]
    have h1 : Formula.Realize inRanF (Function.update vsw 0 y) ↔ ∃ n : M, MemZ n w ∧ PairInZ seq n y := by
      simp only [inRanF, realize_exJ, Formula.realize_inf, realize_memJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vsw, vseq]
    rw [h1]
    refine ⟨fun h => h.2, fun ⟨n, hnw, hny⟩ => ⟨?_, n, hnw, hny⟩⟩
    obtain ⟨y', hy'R₀, hp'⟩ := hR₀ n hnw
    have hny' : PairInZ seq n y' := by
      simpa [pairF, vseq, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hp'
    rw [hseq_uniq n y y' hnw hny hny']
    exact hy'R₀
  obtain ⟨lam, hlam⟩ := ax_union hM Rseq
  have hlam_mem : ∀ z : M, MemZ z lam ↔ ∃ n y : M, MemZ n w ∧ PairInZ seq n y ∧ MemZ z y := fun z => by
    rw [hlam z]
    constructor
    · rintro ⟨y, hyR, hzy⟩; obtain ⟨n, hnw, hny⟩ := (hRspec y).mp hyR; exact ⟨n, y, hnw, hny, hzy⟩
    · rintro ⟨n, y, hnw, hny, hzy⟩; exact ⟨y, (hRspec y).mpr ⟨n, hnw, hny⟩, hzy⟩
  have hseq_fun : IsFunZ seq w lam := by
    refine ⟨fun n hnw => ?_, hseq_uniq⟩
    obtain ⟨y, hny⟩ := hseq_tot n hnw
    obtain ⟨s, hs, hsw⟩ := hw.1.2 n hnw
    obtain ⟨y₂, hsy₂⟩ := hseq_tot s hsw
    exact ⟨y, (hlam_mem y).mpr ⟨s, y₂, hsw, hsy₂, hseq_mono n s y y₂ hnw hs hny hsy₂⟩, hny⟩
  have hlam_ord : IsOrdZ lam :=
    ord_union (fun y hyR => by
      obtain ⟨n, hnw, hny⟩ := (hRspec y).mp hyR
      exact (hseq_props n y hnw hny).1.1.1) hlam
  have hlam_card : IsCardZ lam := by
    refine ⟨hlam_ord, fun α hαl hinj => ?_⟩
    obtain ⟨n, y, hnw, hny, hαy⟩ := (hlam_mem α).mp hαl
    have hysub : SubZ y lam := fun z hzy => (hlam_mem z).mpr ⟨n, y, hnw, hny, hzy⟩
    obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := hinj
    exact (hseq_props n y hnw hny).1.1.2 α hαy ⟨f, ⟨fun a ha => hf1 a (hysub a ha),
      fun a b1 b2 ha => hf2 a b1 b2 (hysub a ha)⟩,
      fun a1 a2 b h1 h2 => hf3 a1 a2 b (hysub a1 h1) (hysub a2 h2)⟩
  have hlam_cof : IsCofOmegaZ lam :=
    ⟨⟨e0, (hlam_mem e0).mpr ⟨e0, κ₀, he0w, hseq0 e0 he0, hw_sub_κ e0 he0w⟩⟩,
     w, seq, hw, hseq_fun, fun ξ hξ => (hlam_mem ξ).mp hξ⟩
  -- Prove `j(lam) = lam`.
  have hjlam : jApp lam = lam := by
    let lamDefF : SFormula := all 20 (mem 20 0 ⇔ ex 21 (ex 22 (mem 21 1 ⊓ pairIn 2 21 22 ⊓ mem 20 22)))
    let v : ℕ → M := Function.update (Function.update (fun _ => seq) 0 lam) 1 w
    have hld : ∀ l' w' s' : M,
        Formula.Realize lamDefF (Function.update (Function.update (fun _ => s') 0 l') 1 w') ↔
        ∀ z : M, MemZ z l' ↔ ∃ n y : M, MemZ n w' ∧ PairInZ s' n y ∧ MemZ z y := fun l' w' s' => by
      simp only [lamDefF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [and_assoc]
    have h1 := (ax_elem hM lamDefF v).mp ((hld lam w seq).mpr hlam_mem)
    have hcomp : jApp ∘ v = Function.update (Function.update (fun _ => jApp seq) 0 (jApp lam)) 1 (jApp w) := by
      ext n; by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [v, Function.comp, h0, h1]
    rw [hcomp, hld, j_omega hM hw] at h1
    have hjseq_fun := j_fun hM hseq_fun
    rw [j_omega hM hw] at hjseq_fun
    refine ax_ext hM (jApp lam) lam fun z => ?_
    rw [h1 z, hlam_mem z]
    constructor
    · rintro ⟨n, y', hnw, hp', hzy'⟩
      obtain ⟨s, hs, hsw⟩ := hw.1.2 n hnw
      obtain ⟨y, hny⟩ := hseq_tot n hnw
      obtain ⟨y₂, hsy₂⟩ := hseq_tot s hsw
      have hjny : PairInZ (jApp seq) n (jApp y) := by
        rw [← j_fixes_omega hM hw n hnw]
        exact (j_pairIn hM seq n y).mp hny
      have hy'_eq : y' = jApp y := hjseq_fun.2 n y' (jApp y) hnw hp' hjny
      have hy₂_eq : y₂ = jApp y := hseq_step n s y y₂ hnw hs hny hsy₂
      exact ⟨s, y₂, hsw, hsy₂, hy₂_eq ▸ hy'_eq ▸ hzy'⟩
    · rintro ⟨n, y, hnw, hny, hzy⟩
      have hjny : PairInZ (jApp seq) n (jApp y) := by
        rw [← j_fixes_omega hM hw n hnw]
        exact (j_pairIn hM seq n y).mp hny
      have hylt : MemZ y (jApp y) := hseq_lt_j n y hnw hny
      have hjy_ord : IsOrdZ (jApp y) := (j_ord hM y).mp (hseq_props n y hnw hny).1.1.1
      exact ⟨n, jApp y, hnw, hjny, hjy_ord.1 y hylt z hzy⟩
  -- Prove minimality of `lam` among `j`-fixed ordinals above `κ₀`.
  have hlam_min : ∀ α : M, IsOrdZ α → MemZ κ₀ α → jApp α = α → SubZ lam α := by
    intro α hα hκα hjα
    let ltAF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⟹ memJ 20 3)
    have hSafeLtA : SafeJ ltAF :=
      safeJ_allJ (safeJ_imp
        (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    let vsa : ℕ → M := Function.update (Function.update (fun _ => α) 2 seq) 3 α
    have hlta : ∀ n : M, Formula.Realize ltAF (Function.update vsa 0 n) ↔
        ∀ y : M, PairInZ seq n y → MemZ y α := fun n => by
      simp only [ltAF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula, realize_memJ,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [vsa]
    have hbelow : ∀ n y : M, MemZ n w → PairInZ seq n y → MemZ y α := by
      intro n y hnw hny
      refine (hlta n).mp (omega_indJ hM hw ltAF hSafeLtA vsa ?_ ?_ n hnw) y hny
      · intro e he
        refine (hlta e).mpr fun y hpy => ?_
        have hew : MemZ e w := by
          rw [ax_ext hM e e0 fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he0 z)⟩]
          exact he0w
        rw [hseq_uniq e y κ₀ hew hpy (hseq0 e he)]
        exact hκα
      · intro n s hnw hs ih
        refine (hlta s).mpr fun y₂ hp₂ => ?_
        obtain ⟨y₁, hp₁⟩ := hseq_tot n hnw
        rw [hseq_step n s y₁ y₂ hnw hs hp₁ hp₂]
        exact hjα ▸ (j_mem hM y₁ α).mp ((hlta n).mp ih y₁ hp₁)
    intro z hz
    obtain ⟨n, y, hnw, hny, hzy⟩ := (hlam_mem z).mp hz
    exact hα.1 y (hbelow n y hnw hny) z hzy
  exact ⟨w, seq, κ₀, lam,
    ⟨hw, hκ, hseq_fun, hseq0, hseq_step, hlam_mem⟩,
    hκ_lt,
    j_fixes_V_crit hM hκ,
    hseq_mono,
    hseq_props,
    hlam_card,
    hlam_cof,
    hjlam,
    hlam_min⟩

end Semantics

end KunenZFCritProof

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ KunenZF.reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := KunenZF.incl.reduct M
    ∃ w seq κ₀ lam : M,
      KunenZF.IsCritSeqJ w seq κ₀ lam ∧
      KunenZF.MemZ κ₀ (KunenZF.jApp κ₀) ∧
      (∀ v x : M, KunenZF.IsVAtZ v κ₀ → KunenZF.MemZ x v → KunenZF.jApp x = x) ∧
      (∀ n s y₁ y₂ : M, KunenZF.MemZ n w → KunenZF.IsSuccZ s n →
        KunenZF.PairInZ seq n y₁ → KunenZF.PairInZ seq s y₂ → KunenZF.MemZ y₁ y₂) ∧
      (∀ n y : M, KunenZF.MemZ n w → KunenZF.PairInZ seq n y →
        KunenZF.IsRegularCardZ y ∧ KunenZF.IsInaccessibleZ y ∧ KunenZF.IsMeasurableZ y) ∧
      KunenZF.IsCardZ lam ∧
      KunenZF.IsCofOmegaZ lam ∧
      KunenZF.jApp lam = lam ∧
      (∀ α : M, KunenZF.IsOrdZ α → KunenZF.MemZ κ₀ α → KunenZF.jApp α = α → KunenZF.SubZ lam α) :=
  KunenZFCritProof.main_theorem hM
