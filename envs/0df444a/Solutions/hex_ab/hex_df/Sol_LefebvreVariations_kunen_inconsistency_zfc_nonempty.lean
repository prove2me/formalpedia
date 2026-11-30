-- Prove2me | solution 1 for LefebvreVariations.kunen_inconsistency_zfc_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-27T08:50:33.842074+00:00
-- url     : https://prove2.me/submissions/41dcebde-4041-4937-9128-d8cb49cc2b3d

import Mathlib.ModelTheory.Semantics
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Theorems.hex_b0.hex_79.Thm_KunenZF_nontrivial_moves_ordinal_nonempty
import Theorems.hex_f9.hex_d9.Thm_KunenZF_ulam_stationary_split_succ

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace KunenZFCProof

/-! ### Part 1: Generic `freeVarFinset`, `Safe`/`SafeJ`, and pure/expanded formulas -/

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

private lemma mem_freeVarFinset_jMem {x y v : ℕ}
    (hv : v ∈ (Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2)
      (jTerm x) (Term.var y)).freeVarFinset) : v = x ∨ v = y := by
  simp only [Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨⟨i, hi⟩, hmem⟩ := hv
  match i with
  | 0 =>
    simp [jTerm, Term.relabel, Term.varFinsetLeft] at hmem
    exact Or.inl hmem
  | 1 =>
    simp [Term.relabel, Term.varFinsetLeft] at hmem
    exact Or.inr hmem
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

private lemma safeJ_jMem {x y : ℕ} (hx : SafeVar x) (hy : SafeVar y) :
    SafeJ (Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2)
      (jTerm x) (Term.var y)) :=
  fun _ hv => (mem_freeVarFinset_jMem hv).elim (· ▸ hx) (· ▸ hy)

private lemma safeJ_not {φ : SFormulaJ} (h : SafeJ φ) : SafeJ (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma safeJ_inf {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma safeJ_sup {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma safeJ_imp {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma safeJ_iff {φ ψ : SFormulaJ} (h1 : SafeJ φ) (h2 : SafeJ ψ) : SafeJ (φ ⇔ ψ) :=
  fun _ hv => (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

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

/-! ### Part 2: Pure `{∈}`-formulas needed for elementarity of `j` -/

noncomputable section PureFormulas

def isTransF (t : ℕ) : SFormula := all 2000 (mem 2000 t ⟹ subset 2000 t)
def isOrdF (α : ℕ) : SFormula := isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)
def isUnionF (u x : ℕ) : SFormula :=
  all 2002 (mem 2002 u ⇔ ex 2003 (mem 2003 x ⊓ mem 2002 2003))

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

def isCardF (κ : ℕ) : SFormula :=
  isOrdF κ ⊓ all 2020 (mem 2020 κ ⟹ ∼(injects κ 2020))

def isHartogsF (μ lam : ℕ) : SFormula :=
  isOrdF μ ⊓ ∼(injects μ lam) ⊓ all 2025 (mem 2025 μ ⟹ injects 2025 lam)

def isClubF (E μ : ℕ) : SFormula :=
  subset E μ ⊓
  all 2060 (mem 2060 μ ⟹ ex 2061 (mem 2061 E ⊓ mem 2060 2061)) ⊓
  all 2062 (all 2063 ((subset 2062 E ⊓ ex 2064 (mem 2064 2062) ⊓
    isUnionF 2063 2062 ⊓ mem 2063 μ) ⟹ mem 2063 E))

def isStationaryF (A μ : ℕ) : SFormula :=
  subset A μ ⊓ all 2070 (isClubF 2070 μ ⟹ ex 2071 (mem 2071 A ⊓ mem 2071 2070))

def isCofOmegaF (β : ℕ) : SFormula :=
  ex 2080 (mem 2080 β) ⊓
  ex 2081 (ex 2082 (isOmega 2081 ⊓ isFunF 2082 2081 β ⊓
    all 2083 (mem 2083 β ⟹ ex 2084 (ex 2085 (mem 2084 2081 ⊓ pairIn 2082 2084 2085 ⊓ mem 2083 2085)))))

def isStatPartitionF (S κ μ : ℕ) : SFormula :=
  all 2090 (mem 2090 κ ⟹ ex 2091 (pairIn S 2090 2091)) ⊓
  all 2090 (all 2091 (all 2092 ((mem 2090 κ ⊓ pairIn S 2090 2091 ⊓ pairIn S 2090 2092) ⟹ eq 2091 2092))) ⊓
  all 2090 (all 2091 ((mem 2090 κ ⊓ pairIn S 2090 2091) ⟹
    (isStationaryF 2091 μ ⊓ all 2093 (mem 2093 2091 ⟹ isCofOmegaF 2093)))) ⊓
  all 2090 (all 2094 (all 2091 (all 2092
    ((mem 2090 κ ⊓ mem 2094 κ ⊓ ∼(eq 2090 2094) ⊓ pairIn S 2090 2091 ⊓ pairIn S 2094 2092) ⟹
      all 2093 (∼(mem 2093 2091 ⊓ mem 2093 2092)))))) ⊓
  all 2093 ((mem 2093 μ ⊓ isCofOmegaF 2093) ⟹
    ex 2090 (ex 2091 (mem 2090 κ ⊓ pairIn S 2090 2091 ⊓ mem 2093 2091)))

private lemma safe_isTransF {t : ℕ} (ht : SafeVar t) : Safe (isTransF t) :=
  safe_all (safe_imp (safe_mem (Or.inr (by omega)) ht) (safe_subset (Or.inr (by omega)) ht))

private lemma safe_isOrdF {α : ℕ} (hα : SafeVar α) : Safe (isOrdF α) :=
  safe_inf (safe_isTransF hα)
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hα) (safe_isTransF (Or.inr (by omega)))))

private lemma safe_isCardF {κ : ℕ} (hκ : SafeVar κ) : Safe (isCardF κ) :=
  safe_inf (safe_isOrdF hκ)
    (safe_all (safe_imp (safe_mem (Or.inr (by omega)) hκ)
      (safe_not (safe_injects hκ (Or.inr (by omega))))))

end PureFormulas

/-! ### Part 3: Semantics on `M ⊨ zfcReinhardtTheory` and Woodin's Kunen contradiction -/

section Semantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReduct : setLang.Structure M := incl.reduct M

def jVal (a : M) : M := Structure.funMap (L := setLangJ) JFun.j ![a]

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
    Term.realize v (jTerm x) = jVal (v x) := by
  simp only [jTerm, Term.realize, jVal]
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

private lemma realize_jMem (v : ℕ → M) (x y : ℕ) :
    Formula.Realize (Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2)
      (jTerm x) (Term.var y)) v ↔ MemZ (jVal (v x)) (v y) := by
  rw [Formula.realize_rel₂, realize_jTerm]; rfl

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

private lemma r_isUnionF (v : ℕ → M) {u x : ℕ}
    (hu : u < 1000 ∨ 2004 ≤ u) (hx : x < 1000 ∨ 2004 ≤ x) :
    Formula.Realize (isUnionF u x) v ↔ IsUnionZ (v u) (v x) := by
  simp only [isUnionF, IsUnionZ, realize_all, realize_ex, Formula.realize_iff,
    Formula.realize_inf, realize_mem]
  simp [Function.update_of_ne (by omega : u ≠ 2002),
    Function.update_of_ne (by omega : x ≠ 2002),
    Function.update_of_ne (by omega : x ≠ 2003)]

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

private lemma r_isCardF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000) :
    Formula.Realize (isCardF κ) v ↔ IsCardZ (v κ) := by
  simp only [isCardF, IsCardZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isOrdF (α := κ) _ (Or.inl (by omega)),
    r_injects (x := κ) (y := 2020) _ (Or.inl (by omega)) (Or.inr (by omega))]
  simp [Function.update_of_ne (by omega : κ ≠ 2020)]

private lemma r_isHartogsF (v : ℕ → M) {μ lam : ℕ} (hμ : μ < 1000) (hlam : lam < 1000) :
    Formula.Realize (isHartogsF μ lam) v ↔ IsHartogsZ (v μ) (v lam) := by
  simp only [isHartogsF, IsHartogsZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isOrdF (α := μ) _ (Or.inl (by omega)),
    r_injects (x := μ) (y := lam) _ (Or.inl (by omega)) (Or.inl (by omega)),
    r_injects (x := 2025) (y := lam) _ (Or.inr (by omega)) (Or.inl (by omega))]
  simp [Function.update_of_ne (by omega : μ ≠ 2025), Function.update_of_ne (by omega : lam ≠ 2025),
    and_assoc]

private lemma r_isClubF (v : ℕ → M) {E μ : ℕ}
    (hE : E < 1000 ∨ 2065 ≤ E) (hμ : μ < 1000 ∨ 2065 ≤ μ) :
    Formula.Realize (isClubF E μ) v ↔ IsClubZ (v E) (v μ) := by
  simp only [isClubF, IsClubZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem,
    r_subset (x := E) (y := μ) _ (by omega) (by omega),
    r_subset (x := 2062) (y := E) _ (by omega) (by omega),
    r_isUnionF (u := 2063) (x := 2062) _ (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : E ≠ 2060),
    Function.update_of_ne (by omega : E ≠ 2061),
    Function.update_of_ne (by omega : E ≠ 2062),
    Function.update_of_ne (by omega : E ≠ 2063),
    Function.update_of_ne (by omega : μ ≠ 2060),
    Function.update_of_ne (by omega : μ ≠ 2062),
    Function.update_of_ne (by omega : μ ≠ 2063),
    Function.update_of_ne (by omega : (2060 : ℕ) ≠ 2061),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2063),
    Function.update_of_ne (by omega : (2062 : ℕ) ≠ 2064)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun x u a b c d => h3 x u ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun x u ⟨⟨⟨a, b⟩, c⟩, d⟩ => h3 x u a b c d⟩

private lemma r_isStationaryF (v : ℕ → M) {A μ : ℕ}
    (hA : A < 1000 ∨ 2072 ≤ A) (hμ : μ < 1000 ∨ 2072 ≤ μ) :
    Formula.Realize (isStationaryF A μ) v ↔ IsStationaryZ (v A) (v μ) := by
  simp only [isStationaryF, IsStationaryZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem,
    r_subset (x := A) (y := μ) _ (by omega) (by omega),
    r_isClubF (E := 2070) (μ := μ) _ (Or.inr (by omega)) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : A ≠ 2070),
    Function.update_of_ne (by omega : A ≠ 2071),
    Function.update_of_ne (by omega : μ ≠ 2070),
    Function.update_of_ne (by omega : (2070 : ℕ) ≠ 2071)]

private lemma r_isCofOmegaF (v : ℕ → M) {β : ℕ} (hβ : β < 1000 ∨ 2086 ≤ β) :
    Formula.Realize (isCofOmegaF β) v ↔ IsCofOmegaZ (v β) := by
  simp only [isCofOmegaF, IsCofOmegaZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOmega (w := 2081) _ (Or.inr (by omega)),
    r_isFunF (f := 2082) (A := 2081) (B := β) _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2082) (a := 2084) (b := 2085) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : β ≠ 2080),
    Function.update_of_ne (by omega : β ≠ 2081),
    Function.update_of_ne (by omega : β ≠ 2082),
    Function.update_of_ne (by omega : β ≠ 2083),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2082),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2083),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2081 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2083),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2082 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2083 : ℕ) ≠ 2084),
    Function.update_of_ne (by omega : (2083 : ℕ) ≠ 2085),
    Function.update_of_ne (by omega : (2084 : ℕ) ≠ 2085)]
  refine and_congr_right fun _ => exists_congr fun w => exists_congr fun f => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun ξ hξ => by obtain ⟨n, y, ⟨hn, hp⟩, hξy⟩ := h3 ξ hξ; exact ⟨n, y, hn, hp, hξy⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun ξ hξ => by obtain ⟨n, y, hn, hp, hξy⟩ := h3 ξ hξ; exact ⟨n, y, ⟨hn, hp⟩, hξy⟩⟩

private lemma r_isStatPartitionF (v : ℕ → M) {S κ μ : ℕ}
    (hS : S < 1000) (hκ : κ < 1000) (hμ : μ < 1000) :
    Formula.Realize (isStatPartitionF S κ μ) v ↔ IsStatPartitionZ (v S) (v κ) (v μ) := by
  simp only [isStatPartitionF, IsStatPartitionZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_not, realize_mem, realize_eq,
    r_pairIn (f := S) (a := 2090) (b := 2091) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := S) (a := 2090) (b := 2092) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := S) (a := 2094) (b := 2092) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isStationaryF (A := 2091) (μ := μ) _ (Or.inr (by omega)) (Or.inl (by omega)),
    r_isCofOmegaF (β := 2093) _ (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : S ≠ 2090),
    Function.update_of_ne (by omega : S ≠ 2091),
    Function.update_of_ne (by omega : S ≠ 2092),
    Function.update_of_ne (by omega : S ≠ 2093),
    Function.update_of_ne (by omega : S ≠ 2094),
    Function.update_of_ne (by omega : κ ≠ 2090),
    Function.update_of_ne (by omega : κ ≠ 2091),
    Function.update_of_ne (by omega : κ ≠ 2092),
    Function.update_of_ne (by omega : κ ≠ 2093),
    Function.update_of_ne (by omega : κ ≠ 2094),
    Function.update_of_ne (by omega : μ ≠ 2090),
    Function.update_of_ne (by omega : μ ≠ 2091),
    Function.update_of_ne (by omega : μ ≠ 2093),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2091),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2092),
    Function.update_of_ne (by omega : (2090 : ℕ) ≠ 2094),
    Function.update_of_ne (by omega : (2091 : ℕ) ≠ 2092),
    Function.update_of_ne (by omega : (2091 : ℕ) ≠ 2093),
    Function.update_of_ne (by omega : (2092 : ℕ) ≠ 2093),
    Function.update_of_ne (by omega : (2093 : ℕ) ≠ 2090),
    Function.update_of_ne (by omega : (2093 : ℕ) ≠ 2091),
    Function.update_of_ne (by omega : (2094 : ℕ) ≠ 2091),
    Function.update_of_ne (by omega : (2094 : ℕ) ≠ 2092)]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1,
      fun α A1 A2 hα p1 p2 => h2 α A1 A2 ⟨⟨hα, p1⟩, p2⟩,
      fun α A hα p => h3 α A ⟨hα, p⟩,
      fun α1 α2 A1 A2 h1' h2' hne p1 p2 β => h4 α1 α2 A1 A2 ⟨⟨⟨⟨h1', h2'⟩, hne⟩, p1⟩, p2⟩ β,
      fun β hβ hcof => by
        obtain ⟨α, A, ⟨hα, p⟩, hβA⟩ := h5 β ⟨hβ, hcof⟩
        exact ⟨α, A, hα, p, hβA⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1,
      fun α A1 A2 ⟨⟨hα, p1⟩, p2⟩ => h2 α A1 A2 hα p1 p2⟩,
      fun α A ⟨hα, p⟩ => h3 α A hα p⟩,
      fun α1 α2 A1 A2 ⟨⟨⟨⟨h1', h2'⟩, hne⟩, p1⟩, p2⟩ β => h4 α1 α2 A1 A2 h1' h2' hne p1 p2 β⟩,
      fun β ⟨hβ, hcof⟩ => by
        obtain ⟨α, A, hα, p, hβA⟩ := h5 β hβ hcof
        exact ⟨α, A, ⟨hα, p⟩, hβA⟩⟩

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

/-! #### Axioms extracted from `hM : M ⊨ zfcReinhardtTheory` -/

variable (hM : M ⊨ zfcReinhardtTheory)
include hM

private lemma model_reinhardt : M ⊨ reinhardtTheory :=
  Theory.Model.mono hM Set.subset_union_left

private lemma model_ZFC : (M ⊨ ZFC) := by
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨φ, hφ, rfl⟩ | rfl
  · have hmem : incl.onSentence (close φ) ∈ zfcReinhardtTheory :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨close φ, ⟨φ, hφ, rfl⟩, rfl⟩))))
    have hreal := hM.realize_of_mem _ hmem
    rwa [LHom.realize_onSentence] at hreal
  · have hmem : incl.onSentence acSentence ∈ zfcReinhardtTheory := Or.inr rfl
    have hreal := hM.realize_of_mem _ hmem
    rwa [LHom.realize_onSentence] at hreal

private lemma model_zf_axiom {φ : SFormula} (hφ : φ ∈ ZFAxioms) (v : ℕ → M) :
    Formula.Realize φ v :=
  realize_of_close ((model_ZFC hM).realize_of_mem _ (Or.inl ⟨φ, hφ, rfl⟩)) v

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

private lemma ax_infinity [Nonempty M] : ∃ w : M, IsIndZ w := by
  have h0 := model_zf_axiom (φ := infinity) hM (Or.inl (Or.inl (by simp))) (fun _ => Classical.arbitrary M)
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
  have hmem : closeJ σ ∈ zfcReinhardtTheory :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩))))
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
  have hmem : closeJ σ ∈ zfcReinhardtTheory :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩)))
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
    Formula.Realize φ v ↔ Formula.Realize φ (jVal ∘ v) := by
  have hmem : closeJ (elemFormula φ) ∈ zfcReinhardtTheory :=
    Or.inl (Or.inl (Or.inr ⟨elemFormula φ, ⟨φ, rfl⟩, rfl⟩))
  have hreal := realize_of_closeJ (hM.realize_of_mem _ hmem) v
  simp only [elemFormula, Formula.realize_iff, realize_onBoundedFormula_formula] at hreal
  rw [hreal]
  have hsub : Formula.Realize ((incl.onBoundedFormula φ).subst (fun n => jTerm n)) v ↔
      Formula.Realize (incl.onBoundedFormula φ) (fun n => (jTerm n).realize v) :=
    BoundedFormula.realize_subst
  rw [hsub, realize_onBoundedFormula_formula]
  refine realize_congr_freeVar fun n _ => ?_
  exact realize_jTerm v n

/-! #### Basic set operations and elementarity consequences for `j` -/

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

private lemma kpair_unique {p₁ p₂ a b : M} (h1 : IsPairZ p₁ a b) (h2 : IsPairZ p₂ a b) : p₁ = p₂ :=
  ax_ext hM p₁ p₂ fun w => by rw [h1 w, h2 w]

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
    safeJ_allJ (safeJ_imp (safeJ_of_safe (safe_inf
      (safe_ex (safe_inf (safe_isEmpty (Or.inr (by omega))) (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))))
      (safe_all (safe_imp (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))
        (safe_ex (safe_inf (safe_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
          (safe_mem (Or.inr (by omega)) (Or.inl (by omega)))))))))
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

private lemma j_mem (x y : M) : MemZ x y ↔ MemZ (jVal x) (jVal y) := by
  have h := ax_elem hM (mem 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_mem, Function.comp] using h

private lemma j_inj {x y : M} (h : jVal x = jVal y) : x = y := by
  have hel := ax_elem hM (eq 0 1) (Function.update (fun _ => y) 0 x)
  simpa [realize_eq, Function.comp] using hel.mpr h

private lemma j_emp {e : M} (he : IsEmpZ e) : jVal e = e := by
  have hel := (ax_elem hM (isEmpty 0) (fun _ => e)).mp
  have hje : IsEmpZ (jVal e) := by
    simpa [r_isEmpty (x := 0) _ (by omega), Function.comp] using
      hel (by simpa [r_isEmpty (x := 0) _ (by omega)] using he)
  exact ax_ext hM (jVal e) e fun z => ⟨fun h => absurd h (hje z), fun h => absurd h (he z)⟩

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jVal s) (jVal a) := by
  have hel := (ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)).mp
  simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp] using
    hel (by simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega)] using hs)

private lemma j_omega {w : M} (hw : IsOmegaZ w) : jVal w = w := by
  have hel := (ax_elem hM (isOmega 0) (fun _ => w)).mp
  have hjw : IsOmegaZ (jVal w) := by
    simpa [r_isOmega (w := 0) _ (Or.inl (by omega)), Function.comp] using
      hel (by simpa [r_isOmega (w := 0) _ (Or.inl (by omega))] using hw)
  exact ax_ext hM (jVal w) w fun z => ⟨fun h => hjw.2 w hw.1 z h, fun h => hw.2 (jVal w) hjw.1 z h⟩

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jVal f) (jVal a) (jVal b) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => b) 0 f) 1 a
  have hel := ax_elem hM (pairIn 0 1 2) v
  simpa [v, r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using hel

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jVal α) := by
  have hel := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega)), Function.comp] using hel

private lemma j_card (κ : M) : IsCardZ κ ↔ IsCardZ (jVal κ) := by
  have hel := ax_elem hM (isCardF 0) (fun _ => κ)
  simpa [r_isCardF (κ := 0) _ (by omega), Function.comp] using hel

private lemma j_hartogs {μ lam : M} (h : IsHartogsZ μ lam) : IsHartogsZ (jVal μ) (jVal lam) := by
  let v : ℕ → M := Function.update (fun _ => lam) 0 μ
  have hel := (ax_elem hM (isHartogsF 0 1) v).mp
  simpa [v, r_isHartogsF (μ := 0) (lam := 1) _ (by omega) (by omega), Function.comp] using
    hel (by simpa [v, r_isHartogsF (μ := 0) (lam := 1) _ (by omega) (by omega)] using h)

private lemma j_statPartition {S κ μ : M} (h : IsStatPartitionZ S κ μ) :
    IsStatPartitionZ (jVal S) (jVal κ) (jVal μ) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => μ) 0 S) 1 κ
  have hel := (ax_elem hM (isStatPartitionF 0 1 2) v).mp
  simpa [v, r_isStatPartitionF (S := 0) (κ := 1) (μ := 2) _ (by omega) (by omega) (by omega), Function.comp] using
    hel (by simpa [v, r_isStatPartitionF (S := 0) (κ := 1) (μ := 2) _ (by omega) (by omega) (by omega)] using h)

private lemma j_fixes_omega {w : M} (hw : IsOmegaZ w) : ∀ n : M, MemZ n w → jVal n = n := by
  let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
  have hSafe : SafeJ fixF := safeJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have h := omega_indJ hM hw fixF hSafe (fun _ => w)
    (fun e he => by simpa [fixF, Formula.realize_equal, realize_jTerm] using j_emp hM he)
    (fun n s _ hs ih => by
      have hjn : jVal n = n := by simpa [fixF, Formula.realize_equal, realize_jTerm] using ih
      have hjs : IsSuccZ (jVal s) n := hjn ▸ j_succ hM hs
      have hjeq : jVal s = s := ax_ext hM (jVal s) s fun z => by rw [hjs z, hs z]
      simpa [fixF, Formula.realize_equal, realize_jTerm] using hjeq)
  intro n hnw
  simpa [fixF, Formula.realize_equal, realize_jTerm] using h n hnw

private lemma j_ord_le {α : M} (hα : IsOrdZ α) : MemZ α (jVal α) ∨ α = jVal α := by
  by_contra hno
  have hlt0 : MemZ (jVal α) α := by
    rcases ord_trichotomy hM hα ((j_ord hM α).mp hα) with h | h | h
    · exact absurd (Or.inl h) hno
    · exact absurd (Or.inr h) hno
    · exact h
  obtain ⟨s, hs⟩ := exists_succ hM α
  let downF : SFormulaJ := Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2)
    (jTerm 0) (Term.var 0)
  have hSafe : SafeJ downF := safeJ_jMem (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨B, hB⟩ := ax_sepJ hM downF 0 (by omega) hSafe s (fun _ => α)
  have hBspec : ∀ γ : M, MemZ γ B ↔ MemZ γ s ∧ MemZ (jVal γ) γ := fun γ => by
    rw [hB γ, realize_jMem]; simp
  obtain ⟨γ, hγB, hmin⟩ := ax_found hM B ⟨α, (hBspec α).mpr ⟨(hs α).mpr (Or.inr rfl), hlt0⟩⟩
  obtain ⟨hγs, hjγlt⟩ := (hBspec γ).mp hγB
  have hjγs : MemZ (jVal γ) s := (ord_succ hα hs).1 γ hγs (jVal γ) hjγlt
  exact hmin (jVal γ) ⟨hjγlt, (hBspec (jVal γ)).mpr ⟨hjγs, (j_mem hM (jVal γ) γ).mp hjγlt⟩⟩

/-- `ω`-recursion for `x ↦ jVal x` in `ZF(j)` using `ax_sepJ` + `ax_collJ`. -/
private lemma j_iter_seq {w : M} (hw : IsOmegaZ w) (a₀ : M) :
    ∃ f : M,
      (∀ n : M, MemZ n w → ∃ y : M, PairInZ f n y) ∧
      (∀ n y₁ y₂ : M, MemZ n w → PairInZ f n y₁ → PairInZ f n y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ f e a₀) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n → PairInZ f n y₁ → PairInZ f s y₂ → y₂ = jVal y₁) := by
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
      (∀ i i' y₁ y₂ : M, MemZ i n → IsSuccZ i' i → PairInZ g i y₁ → PairInZ g i' y₂ → jVal y₁ = y₂)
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
  -- Agreement lemma by `omega_indJ`!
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
  -- Existence by `omega_indJ`!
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
      obtain ⟨p_new, hp_new⟩ := exists_kpair hM s (jVal yn)
      obtain ⟨sp, hsp⟩ := exists_sing hM p_new
      obtain ⟨g', hg'⟩ := exists_bunion hM g sp
      obtain ⟨ss, hss⟩ := exists_succ hM s
      have hne_s : ∀ i : M, MemZ i s → i ≠ s := fun i his h => mem_irrefl hM s (h ▸ his)
      refine (hexF s).mpr ⟨g', ss, hss, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hpsp
        · obtain ⟨i, his, y, hp⟩ := hdom p hpg
          exact ⟨i, (hss i).mpr (Or.inl his), y, hp⟩
        · rw [(hsp p).mp hpsp]; exact ⟨s, (hss s).mpr (Or.inr rfl), jVal yn, hp_new⟩
      · intro i hiss
        rcases (hss i).mp hiss with his | rfl
        · obtain ⟨y, p, hp, hpg⟩ := htot i his
          exact ⟨y, p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨jVal yn, p_new, hp_new, (hg' p_new).mpr (Or.inr ((hsp p_new).mpr rfl))⟩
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
          have hy2 : y₂ = jVal yn := by
            rcases (hg' p2).mp h2 with h2g | h2s
            · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
              exact absurd (kpair_inj hM hp2 hp2').1.symm (hne_s i2 hi2s)
            · rw [(hsp p2).mp h2s] at hp2
              exact (kpair_inj hM hp2 hp_new).2
          rw [hy1, hy2]
  -- Collect approximations with `ax_collJ`, filter to genuine approximations with `ax_sepJ`, and union!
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
                  obtain ⟨hd', hne10⟩ := mem_freeVarFinset_all hd'
                  rcases mem_freeVarFinset_iff hd' with ha' | hb'
                  · rcases mem_freeVarFinset_mem ha' with h' | h' <;> omega
                  · rcases mem_freeVarFinset_sup hb' with hs | hd''
                    · obtain ⟨hs, hne8⟩ := mem_freeVarFinset_all hs
                      rcases mem_freeVarFinset_iff hs with x1 | x2
                      · rcases mem_freeVarFinset_mem x1 with h' | h' <;> omega
                      · rcases mem_freeVarFinset_eq x2 with h' | h' <;> omega
                    · obtain ⟨hd'', hne9⟩ := mem_freeVarFinset_all hd''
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

/-! #### Main proof of Kunen's inconsistency in `ZFC(j)` -/

private lemma kunen_zfc_contradiction [Nonempty M] : False := by
  -- 1. Obtain critical point `κ` using Base Camp 0 (`KunenZF.nontrivial_moves_ordinal_nonempty`)!
  have hnot_fix : ¬ (M ⊨ closeJ fixesOrdinalsFormula) := by
    intro hfix
    refine KunenZF.nontrivial_moves_ordinal_nonempty (M := M) ⟨fun σ hσ => ?_⟩
    rcases hσ with h | rfl
    · exact (model_reinhardt hM).realize_of_mem σ h
    · exact hfix
  have hex_moved : ∃ α : M, IsOrdZ α ∧ jVal α ≠ α := by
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
  have hMspec : ∀ α : M, MemZ α Mset ↔ MemZ α sα₀ ∧ jVal α ≠ α := fun α => by
    rw [hMset α]; simp [movedF, Formula.realize_equal, realize_jTerm]
  obtain ⟨κ, hκM, hκ_min⟩ := ax_found hM Mset ⟨α₀, (hMspec α₀).mpr ⟨(hsα₀ α₀).mpr (Or.inr rfl), hα₀_ne⟩⟩
  obtain ⟨hκsα₀, hjκ_ne⟩ := (hMspec κ).mp hκM
  have hκ_ord : IsOrdZ κ := ord_mem (ord_succ hα₀_ord hsα₀) hκsα₀
  have hκ_fix_below : ∀ α : M, MemZ α κ → jVal α = α := fun α hακ => by
    by_contra hne
    exact hκ_min α ⟨hακ, (hMspec α).mpr ⟨(ord_succ hα₀_ord hsα₀).1 κ hκsα₀ α hακ, hne⟩⟩
  have hκ_lt_jκ : MemZ κ (jVal κ) := (j_ord_le hM hκ_ord).resolve_right (Ne.symm hjκ_ne)
  -- 2. Prove `ω ⊆ κ` and `IsCardZ κ`!
  obtain ⟨w, hw⟩ := exists_omega hM
  have hw_ord : IsOrdZ w := omega_ord hM hw
  have hw_sub_κ : SubZ w κ := by
    rcases ord_trichotomy hM hw_ord hκ_ord with hlt | rfl | hgt
    · exact hκ_ord.1 w hlt
    · exact fun _ hx => hx
    · exact absurd (j_fixes_omega hM hw κ hgt) hjκ_ne
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  have hκ_ne : ∃ z : M, MemZ z κ := ⟨e0, hw_sub_κ e0 he0w⟩
  have hκ_card : IsCardZ κ := by
    refine ⟨hκ_ord, fun α hακ ⟨f, hf⟩ => ?_⟩
    have hjf : IsInjZ (jVal f) (jVal κ) (jVal α) := by
      let v : ℕ → M := Function.update (Function.update (fun _ => α) 0 f) 1 κ
      have h0 : Formula.Realize (isInjection 0 1 2) v := by
        rw [r_isInjection (f := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
        simpa [v] using hf
      have h1 := (ax_elem hM (isInjection 0 1 2) v).mp h0
      rw [r_isInjection (f := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h1
      simpa [v, Function.comp] using h1
    rw [hκ_fix_below α hακ] at hjf
    obtain ⟨β, hβα, hβp⟩ := hjf.1.1 κ hκ_lt_jκ
    have hβκ : MemZ β κ := hκ_ord.1 α hακ β hβα
    have hjβ : jVal β = β := hκ_fix_below β hβκ
    -- By elementarity on `∃ ξ ∈ κ, pairIn f ξ β`:
    let hitF : SFormula := ex 20 (mem 20 1 ⊓ pairIn 0 20 2)
    let v : ℕ → M := Function.update (Function.update (fun _ => β) 0 f) 1 κ
    have hhit : (∃ ξ : M, MemZ ξ κ ∧ PairInZ f ξ β) ↔
        (∃ ξ : M, MemZ ξ (jVal κ) ∧ PairInZ (jVal f) ξ (jVal β)) := by
      have hel := ax_elem hM hitF v
      simpa [hitF, v, realize_ex, Formula.realize_inf, realize_mem,
        r_pairIn (f := 0) (a := 20) (b := 2) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using hel
    obtain ⟨ξ₀, hξ₀κ, hfξ₀β⟩ := hhit.mpr ⟨κ, hκ_lt_jκ, hjβ.symm ▸ hβp⟩
    have hjξ₀β : PairInZ (jVal f) ξ₀ β := by
      rw [← hκ_fix_below ξ₀ hξ₀κ, ← hjβ]
      exact (j_pairIn hM f ξ₀ β).mp hfξ₀β
    have hξ₀_eq : ξ₀ = κ := hjf.2 ξ₀ κ β (((j_ord hM κ).mp hκ_ord).1 κ hκ_lt_jκ ξ₀ hξ₀κ)
      hκ_lt_jκ hjξ₀β hβp
    exact mem_irrefl hM κ (hξ₀_eq ▸ hξ₀κ)
  -- 3. Iterate `j` from `κ`: `seq(0) = κ`, `seq(n+1) = j(seq(n))`, `lam = ⋃ ran(seq)`!
  obtain ⟨seq, hseq_tot, hseq_uniq, hseq0, hseq_step⟩ := j_iter_seq hM hw κ
  have hseq_card : ∀ n y : M, MemZ n w → PairInZ seq n y → IsCardZ y := by
    let cF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⟹ incl.onBoundedFormula (isCardF 20))
    have hSafeC : SafeJ cF :=
      safeJ_allJ (safeJ_imp (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (safeJ_of_safe (safe_isCardF (Or.inl (by omega)))))
    let vs : ℕ → M := Function.update (fun _ => seq) 2 seq
    have hc : ∀ n : M, Formula.Realize cF (Function.update vs 0 n) ↔
        ∀ y : M, PairInZ seq n y → IsCardZ y := fun n => by
      simp only [cF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isCardF (κ := 20) _ (by omega)]
      simp [vs]
    intro n y hnw hp
    refine (hc n).mp (omega_indJ hM hw cF hSafeC vs ?_ ?_ n hnw) y hp
    · intro e he
      refine (hc e).mpr fun y hpy => ?_
      have hew : MemZ e w := by
        rw [ax_ext hM e e0 (fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he0 z)⟩)]; exact he0w
      rw [hseq_uniq e y κ hew hpy (hseq0 e he)]
      exact hκ_card
    · intro n s hnw hs ih
      refine (hc s).mpr fun y₂ hp₂ => ?_
      obtain ⟨y₁, hp₁⟩ := hseq_tot n hnw
      rw [hseq_step n s y₁ y₂ hnw hs hp₁ hp₂]
      exact (j_card hM y₁).mp ((hc n).mp ih y₁ hp₁)
  -- Collect `Rseq = {y | ∃ n ∈ w, PairInZ seq n y}` via `ax_collJ` + `ax_sepJ` and take `lam = ⋃ Rseq`!
  let pF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hSafeP : SafeJ pF :=
    safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let vseq : ℕ → M := Function.update (fun _ => seq) 2 seq
  obtain ⟨R₀, hR₀⟩ := ax_collJ hM pF 0 1 (by omega) (by omega) (by omega) hSafeP w vseq fun n hnw => by
    obtain ⟨y, hp⟩ := hseq_tot n hnw
    have hp' : Formula.Realize pF (Function.update (Function.update vseq 0 n) 1 y) := by
      simpa [pF, vseq, realize_onBoundedFormula_formula,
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
      simpa [pF, vseq, realize_onBoundedFormula_formula,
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
  have hlam_ord : IsOrdZ lam :=
    ord_union (fun y hyR => by obtain ⟨n, hnw, hny⟩ := (hRspec y).mp hyR; exact (hseq_card n y hnw hny).1) hlam
  have hlam_card : IsCardZ lam := by
    refine ⟨hlam_ord, fun α hαl hinj => ?_⟩
    obtain ⟨n, y, hnw, hny, hαy⟩ := (hlam_mem α).mp hαl
    have hysub : SubZ y lam := fun z hzy => (hlam_mem z).mpr ⟨n, y, hnw, hny, hzy⟩
    obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := hinj
    exact (hseq_card n y hnw hny).2 α hαy ⟨f, ⟨fun a ha => hf1 a (hysub a ha),
      fun a b1 b2 ha => hf2 a b1 b2 (hysub a ha)⟩,
      fun a1 a2 b h1 h2 => hf3 a1 a2 b (hysub a1 h1) (hysub a2 h2)⟩
  have hκ_sub_lam : SubZ κ lam := fun z hzκ => (hlam_mem z).mpr ⟨e0, κ, he0w, hseq0 e0 he0, hzκ⟩
  have hw_sub_lam : SubZ w lam := fun z hzw => hκ_sub_lam z (hw_sub_κ z hzw)
  -- Prove `jVal lam = lam`!
  have hjlam : jVal lam = lam := by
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
    have hcomp : jVal ∘ v = Function.update (Function.update (fun _ => jVal seq) 0 (jVal lam)) 1 (jVal w) := by
      ext n; by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [v, Function.comp, h0, h1]
    rw [hcomp, hld, j_omega hM hw] at h1
    refine ax_ext hM (jVal lam) lam fun z => ?_
    rw [h1 z, hlam_mem z]
    constructor
    · rintro ⟨n, y', hnw, hp', hzy'⟩
      obtain ⟨s, hs, hsw⟩ := hw.1.2 n hnw
      obtain ⟨y, hny⟩ := hseq_tot n hnw
      obtain ⟨y₂, hsy₂⟩ := hseq_tot s hsw
      -- Single-valuedness of `j(seq)` on `w` by elementarity!
      have hjseq_uniq : ∀ k a b : M, MemZ k w → PairInZ (jVal seq) k a → PairInZ (jVal seq) k b → a = b := by
        let uF : SFormula := all 20 (all 21 (all 22 ((mem 20 1 ⊓ pairIn 0 20 21 ⊓ pairIn 0 20 22) ⟹ eq 21 22)))
        let vu : ℕ → M := Function.update (fun _ => w) 0 seq
        have hu := (ax_elem hM uF vu).mp (by
          simp only [uF, vu, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem, realize_eq,
            r_pairIn (f := 0) (a := 20) (b := 21) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 0) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
          intro k a b ⟨⟨hkw, p1⟩, p2⟩
          exact hseq_uniq k a b hkw (by simpa using p1) (by simpa using p2))
        simp only [uF, vu, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem, realize_eq,
          r_pairIn (f := 0) (a := 20) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 0) (a := 20) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hu
        intro k a b hkw p1 p2
        exact hu k a b ⟨⟨by simpa [j_omega hM hw] using hkw, by simpa using p1⟩, by simpa using p2⟩
      have hjny : PairInZ (jVal seq) n (jVal y) := by
        rw [← j_fixes_omega hM hw n hnw]
        exact (j_pairIn hM seq n y).mp hny
      have hy'_eq : y' = jVal y := hjseq_uniq n y' (jVal y) hnw hp' hjny
      have hy₂_eq : y₂ = jVal y := hseq_step n s y y₂ hnw hs hny hsy₂
      exact ⟨s, y₂, hsw, hsy₂, hy₂_eq ▸ hy'_eq ▸ hzy'⟩
    · rintro ⟨n, y, hnw, hny, hzy⟩
      have hjny : PairInZ (jVal seq) n (jVal y) := by
        rw [← j_fixes_omega hM hw n hnw]
        exact (j_pairIn hM seq n y).mp hny
      have hy_le : MemZ y (jVal y) ∨ y = jVal y := j_ord_le hM (hseq_card n y hnw hny).1
      refine ⟨n, jVal y, hnw, hjny, ?_⟩
      rcases hy_le with hlt | heq
      · exact ((j_ord hM y).mp (hseq_card n y hnw hny).1).1 y hlt z hzy
      · exact heq ▸ hzy
  -- 4. Call Child Theorem `KunenZF.ulam_stationary_split_succ`!
  obtain ⟨μ, S, hμ, hcf, hS⟩ :=
    KunenZF.ulam_stationary_split_succ (model_ZFC hM) w lam κ hw hlam_card hw_sub_lam hκ_ord hκ_ne hκ_sub_lam
  -- 5. Deduce `jVal μ = μ` from `IsHartogsZ (jVal μ) (jVal lam)`!
  have hjμ : jVal μ = μ := by
    have hjh : IsHartogsZ (jVal μ) lam := hjlam ▸ j_hartogs hM hμ
    rcases ord_trichotomy hM hjh.1 hμ.1 with hlt | heq | hgt
    · exact absurd (hμ.2.2 (jVal μ) hlt) hjh.2.1
    · exact heq
    · exact absurd (hjh.2.2 μ hgt) hμ.2.1
  -- 6. Build the `{∈, j}`-definable club `C = {β ∈ μ | ∀ α ∈ β, jVal α ∈ β}`!
  let closedF : SFormulaJ := allJ 20 (memJ 20 0 ⟹
    Relations.formula₂ (ContinuumHypothesis.SetRel.mem : setLangJ.Relations 2) (jTerm 20) (Term.var 0))
  have hSafeClosed : SafeJ closedF :=
    safeJ_allJ (safeJ_imp (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (safeJ_jMem (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨C, hC⟩ := ax_sepJ hM closedF 0 (by omega) hSafeClosed μ (fun _ => μ)
  have hCspec : ∀ β : M, MemZ β C ↔ MemZ β μ ∧ ∀ α : M, MemZ α β → MemZ (jVal α) β := fun β => by
    rw [hC β]
    simp only [closedF, realize_allJ, Formula.realize_imp, realize_memJ, realize_jMem]
    simp
  have hC_club : IsClubZ C μ := by
    refine ⟨fun β hβ => ((hCspec β).mp hβ).1, ?_, ?_⟩
    · -- Unboundedness of `C`!
      intro γ hγμ
      -- First find `γ₀ ∈ μ` with `γ ∈ γ₀` via `hcf` applied to the constant function `lam ↦ γ`!
      let pairγF : SFormulaJ := incl.onBoundedFormula (isPair 1 0 2)
      have hSafePγ : SafeJ pairγF :=
        safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      let vγ : ℕ → M := Function.update (fun _ => γ) 2 γ
      obtain ⟨G₀, hG₀⟩ := ax_collJ hM pairγF 0 1 (by omega) (by omega) (by omega) hSafePγ lam vγ fun α _ => by
        obtain ⟨p, hp⟩ := exists_kpair hM α γ
        have hp' : Formula.Realize pairγF (Function.update (Function.update vγ 0 α) 1 p) := by
          simpa [pairγF, vγ, realize_onBoundedFormula_formula,
            r_isPair (z := 1) (a := 0) (b := 2) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] using hp
        exact ⟨p, hp'⟩
      let isConstPF : SFormulaJ := exJ 20 (memJ 20 3 ⊓ incl.onBoundedFormula (isPair 0 20 2))
      have hSafeCP : SafeJ isConstPF :=
        safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      obtain ⟨gConst, hgC⟩ := ax_sepJ hM isConstPF 0 (by omega) hSafeCP G₀ (Function.update vγ 3 lam)
      have hgConst_pair : ∀ α y : M, MemZ α lam → (PairInZ gConst α y ↔ y = γ) := fun α y hαl => by
        constructor
        · rintro ⟨p, hp, hpg⟩
          have h1 := ((hgC p).mp hpg).2
          simp only [isConstPF, realize_exJ, Formula.realize_inf, realize_memJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 2) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at h1
          simp [vγ] at h1
          obtain ⟨α', _, hp'⟩ := h1
          exact (kpair_inj hM hp hp').2
        · intro hy
          rw [hy]
          obtain ⟨p, hpG₀, hpp⟩ := hG₀ α hαl
          have hp : IsPairZ p α γ := by
            simpa [pairγF, vγ, realize_onBoundedFormula_formula,
              r_isPair (z := 1) (a := 0) (b := 2) _ (by omega)
                ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] using hpp
          refine ⟨p, hp, (hgC p).mpr ⟨hpG₀, ?_⟩⟩
          simp only [isConstPF, realize_exJ, Formula.realize_inf, realize_memJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 2) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
          exact ⟨α, by simp [vγ, hαl, hp]⟩
      have hgConst_fun : IsFunZ gConst lam μ :=
        ⟨fun α hαl => ⟨γ, hγμ, (hgConst_pair α γ hαl).mpr rfl⟩,
          fun α y1 y2 hαl p1 p2 => ((hgConst_pair α y1 hαl).mp p1).trans ((hgConst_pair α y2 hαl).mp p2).symm⟩
      obtain ⟨γ₀, hγ₀μ, hγ₀b⟩ := hcf gConst hgConst_fun
      have hγγ₀ : MemZ γ γ₀ := hγ₀b e0 γ (hw_sub_lam e0 he0w) ((hgConst_pair e0 γ (hw_sub_lam e0 he0w)).mpr rfl)
      -- Now iterate `j` starting at `γ₀`: `f(0) = γ₀`, `f(n+1) = j(f(n))`!
      obtain ⟨f, hftot, hfuniq, hf0, hfstep⟩ := j_iter_seq hM hw γ₀
      have hf_in_μ : ∀ n y : M, MemZ n w → PairInZ f n y → MemZ y μ := by
        let inμF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⟹ memJ 20 3)
        have hSafeInμ : SafeJ inμF :=
          safeJ_allJ (safeJ_imp (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        let vfμ : ℕ → M := Function.update (Function.update (fun _ => f) 2 f) 3 μ
        have hinμ : ∀ n : M, Formula.Realize inμF (Function.update vfμ 0 n) ↔
            ∀ y : M, PairInZ f n y → MemZ y μ := fun n => by
          simp only [inμF, realize_allJ, Formula.realize_imp, realize_memJ,
            realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
          simp [vfμ]
        intro n y hnw hny
        refine (hinμ n).mp (omega_indJ hM hw inμF hSafeInμ vfμ ?_ ?_ n hnw) y hny
        · intro e he
          refine (hinμ e).mpr fun y hpy => ?_
          have hew : MemZ e w := by
            rw [ax_ext hM e e0 (fun z => ⟨fun h => absurd h (he z), fun h => absurd h (he0 z)⟩)]; exact he0w
          rw [hfuniq e y γ₀ hew hpy (hf0 e he)]
          exact hγ₀μ
        · intro n s hnw hs ih
          refine (hinμ s).mpr fun y₂ hp₂ => ?_
          obtain ⟨y₁, hp₁⟩ := hftot n hnw
          rw [hfstep n s y₁ y₂ hnw hs hp₁ hp₂, ← hjμ]
          exact (j_mem hM y₁ μ).mp ((hinμ n).mp ih y₁ hp₁)
      -- Extend `f` to `lam → μ` by `γ₀` outside `w`, and bound it via `hcf`!
      let extF : SFormulaJ :=
        (memJ 0 2 ⊓ exJ 20 (incl.onBoundedFormula (pairIn 3 0 20) ⊓ incl.onBoundedFormula (isPair 1 0 20))) ⊔
        (∼(memJ 0 2) ⊓ incl.onBoundedFormula (isPair 1 0 4))
      have hSafeExt : SafeJ extF :=
        safeJ_sup
          (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (safeJ_exJ (safeJ_inf
              (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
              (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
          (safeJ_inf (safeJ_not (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      let vext : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 2 w) 3 f) 4 γ₀
      have hext_iff : ∀ a p : M, Formula.Realize extF (Function.update (Function.update vext 0 a) 1 p) ↔
          (MemZ a w ∧ ∃ y : M, PairInZ f a y ∧ IsPairZ p a y) ∨ (¬ MemZ a w ∧ IsPairZ p a γ₀) := fun a p => by
        simp only [extF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          realize_exJ, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_isPair (z := 1) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isPair (z := 1) (a := 0) (b := 4) _ (by omega)
            ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        simp [vext]
      obtain ⟨G1, hG1⟩ := ax_collJ hM extF 0 1 (by omega) (by omega) (by omega) hSafeExt lam vext fun a _ => by
        by_cases haw : MemZ a w
        · obtain ⟨y, hfy⟩ := hftot a haw
          obtain ⟨p, hp⟩ := exists_kpair hM a y
          exact ⟨p, (hext_iff a p).mpr (Or.inl ⟨haw, y, hfy, hp⟩)⟩
        · obtain ⟨p, hp⟩ := exists_kpair hM a γ₀
          exact ⟨p, (hext_iff a p).mpr (Or.inr ⟨haw, hp⟩)⟩
      let isExtPF : SFormulaJ := exJ 21 (memJ 21 5 ⊓
        ((memJ 21 2 ⊓ exJ 20 (incl.onBoundedFormula (pairIn 3 21 20) ⊓ incl.onBoundedFormula (isPair 0 21 20))) ⊔
         (∼(memJ 21 2) ⊓ incl.onBoundedFormula (isPair 0 21 4))))
      have hSafeEP : SafeJ isExtPF :=
        safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (safeJ_sup
            (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (safeJ_exJ (safeJ_inf
                (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
                (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
            (safeJ_inf (safeJ_not (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
              (safeJ_of_safe (safe_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
      obtain ⟨gExt, hgExt⟩ := ax_sepJ hM isExtPF 0 (by omega) hSafeEP G1 (Function.update vext 5 lam)
      have hgExt_pair : ∀ a y : M, MemZ a lam →
          (PairInZ gExt a y ↔ (MemZ a w ∧ PairInZ f a y) ∨ (¬ MemZ a w ∧ y = γ₀)) := fun a y hal => by
        constructor
        · rintro ⟨p, hp, hpg⟩
          have h1 := ((hgExt p).mp hpg).2
          simp only [isExtPF, realize_exJ, Formula.realize_inf, Formula.realize_sup,
            Formula.realize_not, realize_memJ, realize_onBoundedFormula_formula,
            r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_isPair (z := 0) (a := 21) (b := 20) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_isPair (z := 0) (a := 21) (b := 4) _ (by omega)
              ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at h1
          simp [vext] at h1
          obtain ⟨a', _, ⟨ha'w, y', hfa'y', hp'⟩ | ⟨hna'w, hp'⟩⟩ := h1
          · obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
            exact Or.inl ⟨ha'w, hfa'y'⟩
          · obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
            exact Or.inr ⟨hna'w, rfl⟩
        · intro hcond
          obtain ⟨p, hpG1, hpp⟩ := hG1 a hal
          rcases hcond with ⟨haw, hfay⟩ | ⟨hnaw, rfl⟩
          · rcases (hext_iff a p).mp hpp with ⟨_, y', hfy', hp'⟩ | ⟨hnot, _⟩
            · rw [hfuniq a y' y haw hfy' hfay] at hp'
              refine ⟨p, hp', (hgExt p).mpr ⟨hpG1, ?_⟩⟩
              simp only [isExtPF, realize_exJ, Formula.realize_inf, Formula.realize_sup,
                Formula.realize_not, realize_memJ, realize_onBoundedFormula_formula,
                r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
                  ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
                r_isPair (z := 0) (a := 21) (b := 20) _ (by omega)
                  ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
                r_isPair (z := 0) (a := 21) (b := 4) _ (by omega)
                  ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
              exact ⟨a, by simp [vext, hal, haw]; exact ⟨y, hfay, hp'⟩⟩
            · exact absurd haw hnot
          · rcases (hext_iff a p).mp hpp with ⟨haw, _⟩ | ⟨_, hp'⟩
            · exact absurd haw hnaw
            · refine ⟨p, hp', (hgExt p).mpr ⟨hpG1, ?_⟩⟩
              simp only [isExtPF, realize_exJ, Formula.realize_inf, Formula.realize_sup,
                Formula.realize_not, realize_memJ, realize_onBoundedFormula_formula,
                r_pairIn (f := 3) (a := 21) (b := 20) _ (by omega)
                  ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
                r_isPair (z := 0) (a := 21) (b := 20) _ (by omega)
                  ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
                r_isPair (z := 0) (a := 21) (b := 4) _ (by omega)
                  ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
              exact ⟨a, by simp [vext, hal, hnaw, hp']⟩
      have hgExt_fun : IsFunZ gExt lam μ := by
        refine ⟨fun a hal => ?_, fun a y1 y2 hal p1 p2 => ?_⟩
        · by_cases haw : MemZ a w
          · obtain ⟨y, hfay⟩ := hftot a haw
            exact ⟨y, hf_in_μ a y haw hfay, (hgExt_pair a y hal).mpr (Or.inl ⟨haw, hfay⟩)⟩
          · exact ⟨γ₀, hγ₀μ, (hgExt_pair a γ₀ hal).mpr (Or.inr ⟨haw, rfl⟩)⟩
        · rcases (hgExt_pair a y1 hal).mp p1 with ⟨h1, hf1⟩ | ⟨h1, rfl⟩
          · rcases (hgExt_pair a y2 hal).mp p2 with ⟨_, hf2⟩ | ⟨h2, _⟩
            · exact hfuniq a y1 y2 h1 hf1 hf2
            · exact absurd h1 h2
          · rcases (hgExt_pair a y2 hal).mp p2 with ⟨h2, _⟩ | ⟨_, rfl⟩
            · exact absurd h2 h1
            · rfl
      obtain ⟨δb, hδbμ, hδb⟩ := hcf gExt hgExt_fun
      -- Form `Xf = {y ∈ δb | ∃ n ∈ w, PairInZ f n y}` and `β = ⋃ Xf`!
      let ranFF : SFormulaJ := exJ 20 (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0))
      have hSafeRF : SafeJ ranFF :=
        safeJ_exJ (safeJ_inf (safeJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (safeJ_of_safe (safe_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      obtain ⟨Xf, hXf⟩ := ax_sepJ hM ranFF 0 (by omega) hSafeRF δb vext
      have hXfspec : ∀ y : M, MemZ y Xf ↔ ∃ n : M, MemZ n w ∧ PairInZ f n y := fun y => by
        rw [hXf y]
        have h1 : Formula.Realize ranFF (Function.update vext 0 y) ↔ ∃ n : M, MemZ n w ∧ PairInZ f n y := by
          simp only [ranFF, realize_exJ, Formula.realize_inf, realize_memJ,
            realize_onBoundedFormula_formula,
            r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
          simp [vext]
        rw [h1]
        exact ⟨fun h => h.2, fun ⟨n, hnw, hfny⟩ =>
          ⟨hδb n y (hw_sub_lam n hnw) ((hgExt_pair n y (hw_sub_lam n hnw)).mpr (Or.inl ⟨hnw, hfny⟩)),
            n, hnw, hfny⟩⟩
      obtain ⟨β, hβ⟩ := ax_union hM Xf
      have hβ_ord : IsOrdZ β :=
        ord_union (fun y hy => ord_mem hμ.1 (by
          obtain ⟨n, hnw, hny⟩ := (hXfspec y).mp hy; exact hf_in_μ n y hnw hny)) hβ
      have hβ_sub_δb : SubZ β δb := fun z hz => by
        obtain ⟨y, hyX, hzy⟩ := (hβ z).mp hz
        obtain ⟨n, hnw, hny⟩ := (hXfspec y).mp hyX
        exact (ord_mem hμ.1 hδbμ).1 y
          (hδb n y (hw_sub_lam n hnw) ((hgExt_pair n y (hw_sub_lam n hnw)).mpr (Or.inl ⟨hnw, hny⟩))) z hzy
      have hβμ : MemZ β μ := by
        rcases ord_trichotomy hM hβ_ord (ord_mem hμ.1 hδbμ) with hlt | heq | hgt
        · exact hμ.1.1 δb hδbμ β hlt
        · exact heq ▸ hδbμ
        · exact absurd (hβ_sub_δb δb hgt) (mem_irrefl hM δb)
      have hβC : MemZ β C := (hCspec β).mpr ⟨hβμ, fun α hαβ => by
        obtain ⟨y, hyX, hαy⟩ := (hβ α).mp hαβ
        obtain ⟨n, hnw, hfny⟩ := (hXfspec y).mp hyX
        obtain ⟨s, hs, hsw⟩ := hw.1.2 n hnw
        obtain ⟨y₂, hfsy₂⟩ := hftot s hsw
        have hy₂_eq : y₂ = jVal y := hfstep n s y y₂ hnw hs hfny hfsy₂
        exact (hβ (jVal α)).mpr ⟨y₂, (hXfspec y₂).mpr ⟨s, hsw, hfsy₂⟩, hy₂_eq ▸ (j_mem hM α y).mp hαy⟩⟩
      have hγβ : MemZ γ β := (hβ γ).mpr ⟨γ₀, (hXfspec γ₀).mpr ⟨e0, he0w, hf0 e0 he0⟩, hγγ₀⟩
      exact ⟨β, hβC, hγβ⟩
    · -- Closedness of `C`!
      intro x u hxsub _ hu huμ
      refine (hCspec u).mpr ⟨huμ, fun α hαu => ?_⟩
      obtain ⟨β, hβx, hαβ⟩ := (hu α).mp hαu
      exact (hu (jVal α)).mpr ⟨β, hβx, ((hCspec β).mp (hxsub β hβx)).2 α hαβ⟩
  -- 7. Every `β ∈ Cof_ω(μ) ∩ C` satisfies `jVal β = β`!
  have hfix_cof_C : ∀ β : M, MemZ β μ → IsCofOmegaZ β → MemZ β C → jVal β = β := by
    intro β hβμ ⟨_, w', f, hw', hf_fun, hfcof⟩ hβC
    have hw'eq : w' = w := ax_ext hM w' w fun z => ⟨fun h => hw'.2 w hw.1 z h, fun h => hw.2 w' hw'.1 z h⟩
    rw [hw'eq] at hf_fun hfcof
    -- Transport cofinality and functionhood of `f : w → β` via `ax_elem`!
    let cofF : SFormula :=
      isFunF 0 1 2 ⊓ all 20 (mem 20 2 ⟹ ex 21 (ex 22 (mem 21 1 ⊓ pairIn 0 21 22 ⊓ mem 20 22)))
    let vc : ℕ → M := Function.update (Function.update (fun _ => β) 0 f) 1 w
    have hcof_r : ∀ f' w' β' : M,
        Formula.Realize cofF (Function.update (Function.update (fun _ => β') 0 f') 1 w') ↔
        IsFunZ f' w' β' ∧ ∀ ξ : M, MemZ ξ β' → ∃ n y : M, MemZ n w' ∧ PairInZ f' n y ∧ MemZ ξ y := fun f' w' β' => by
      simp only [cofF, Formula.realize_inf, realize_all, realize_ex, Formula.realize_imp, realize_mem,
        r_isFunF (f := 0) (A := 1) (B := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 0) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [and_assoc]
    have h1 := (ax_elem hM cofF vc).mp ((hcof_r f w β).mpr ⟨hf_fun, hfcof⟩)
    have hcomp : jVal ∘ vc = Function.update (Function.update (fun _ => jVal β) 0 (jVal f)) 1 (jVal w) := by
      ext n; by_cases h1 : n = 1 <;> by_cases h0 : n = 0 <;> simp [vc, Function.comp, h0, h1]
    rw [hcomp, hcof_r, j_omega hM hw] at h1
    obtain ⟨hjf_fun, hjfcof⟩ := h1
    have hjβ_sub_β : SubZ (jVal β) β := fun ξ hξjβ => by
      obtain ⟨n, y, hnw, hjfny, hξy⟩ := hjfcof ξ hξjβ
      obtain ⟨y₀, hy₀β, hfny₀⟩ := hf_fun.1 n hnw
      have hjfny₀ : PairInZ (jVal f) n (jVal y₀) := by
        rw [← j_fixes_omega hM hw n hnw]
        exact (j_pairIn hM f n y₀).mp hfny₀
      have hy_eq : y = jVal y₀ := hjf_fun.2 n y (jVal y₀) hnw hjfny hjfny₀
      have hjy₀β : MemZ (jVal y₀) β := ((hCspec β).mp hβC).2 y₀ hy₀β
      exact (ord_mem hμ.1 hβμ).1 (jVal y₀) hjy₀β ξ (hy_eq ▸ hξy)
    have hβ_ord : IsOrdZ β := ord_mem hμ.1 hβμ
    rcases j_ord_le hM hβ_ord with hlt | heq
    · exact absurd (hjβ_sub_β β hlt) (mem_irrefl hM β)
    · exact heq.symm
  -- 8. The 5-line contradiction on `j(S)(κ)`!
  have hjS : IsStatPartitionZ (jVal S) (jVal κ) μ := hjμ ▸ j_statPartition hM hS
  obtain ⟨Sstar, hSstar_p⟩ := hjS.1 κ hκ_lt_jκ
  obtain ⟨hSstar_stat, hSstar_cof⟩ := hjS.2.2.1 κ Sstar hκ_lt_jκ hSstar_p
  obtain ⟨β, hβSstar, hβC⟩ := hSstar_stat.2 C hC_club
  have hβμ : MemZ β μ := hSstar_stat.1 β hβSstar
  have hβcof : IsCofOmegaZ β := hSstar_cof β hβSstar
  have hjβ : jVal β = β := hfix_cof_C β hβμ hβcof hβC
  obtain ⟨α, A, hακ, hSαA, hβA⟩ := hS.2.2.2.2 β hβμ hβcof
  have hβjA : MemZ β (jVal A) := hjβ ▸ (j_mem hM β A).mp hβA
  have hjSαA : PairInZ (jVal S) α (jVal A) := hκ_fix_below α hακ ▸ (j_pairIn hM S α A).mp hSαA
  have hα_jκ : MemZ α (jVal κ) := ((j_ord hM κ).mp hκ_ord).1 κ hκ_lt_jκ α hακ
  have hα_ne_κ : α ≠ κ := fun heq => mem_irrefl hM κ (heq ▸ hακ)
  exact hjS.2.2.2.1 α κ (jVal A) Sstar hα_jκ hκ_lt_jκ hα_ne_κ hjSαA hSstar_p β ⟨hβjA, hβSstar⟩

end Semantics

end KunenZFCProof

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M] :
    ¬ (M ⊨ KunenZF.zfcReinhardtTheory) :=
  fun hM => KunenZFCProof.kunen_zfc_contradiction hM
