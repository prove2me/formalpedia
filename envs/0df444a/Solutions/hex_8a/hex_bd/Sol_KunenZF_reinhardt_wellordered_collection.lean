-- Prove2me | solution 1 for KunenZF.reinhardt_wellordered_collection
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-12-17T06:28:39.050555+00:00
-- url     : https://prove2.me/submissions/45e261a5-4cb6-49e4-a405-3f82881477ac

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical
import Theorems.hex_4d.hex_62.Thm_KunenZF_reinhardt_critical_seq_measurable

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace GoldbergWellorderedCollProof

/-! ### Part 1: Variable hygiene, pure `{∈}`-formulas, and `ZF(j)` axiom extractors -/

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

def BandVar (B n : ℕ) : Prop := n < B ∨ 1000 ≤ n
def Band (B : ℕ) (φ : SFormula) : Prop := ∀ v ∈ φ.freeVarFinset, BandVar B v
def BandJ (B : ℕ) (φ : SFormulaJ) : Prop := ∀ v ∈ φ.freeVarFinset, BandVar B v

abbrev SafeVar (n : ℕ) : Prop := BandVar 500 n
abbrev Safe (φ : SFormula) : Prop := Band 500 φ
abbrev SafeJ (φ : SFormulaJ) : Prop := BandJ 500 φ
abbrev StepSafeJ (φ : SFormulaJ) : Prop := BandJ 100 φ

private lemma band_mono {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) {φ : SFormula} (h : Band B₁ φ) : Band B₂ φ :=
  fun v hv => (h v hv).elim (fun h1 => Or.inl (lt_of_lt_of_le h1 hle)) Or.inr

private lemma bandJ_mono {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) {φ : SFormulaJ} (h : BandJ B₁ φ) : BandJ B₂ φ :=
  fun v hv => (h v hv).elim (fun h1 => Or.inl (lt_of_lt_of_le h1 hle)) Or.inr

private lemma bandJ_not_mem {B : ℕ} {φ : SFormulaJ} (h : BandJ B φ) {k : ℕ}
    (hk1 : B ≤ k) (hk2 : k < 1000) : k ∉ φ.freeVarFinset := fun hmem => by
  rcases h k hmem with h1 | h2 <;> omega

private lemma band_mem {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : Band B (mem x y) :=
  fun _ hv => (mem_freeVarFinset_mem hv).elim (· ▸ hx) (· ▸ hy)

private lemma band_eq {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : Band B (eq x y) :=
  fun _ hv => (mem_freeVarFinset_eq hv).elim (· ▸ hx) (· ▸ hy)

private lemma band_not {B : ℕ} {φ : SFormula} (h : Band B φ) : Band B (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma band_inf {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma band_sup {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma band_imp {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma band_iff {B : ℕ} {φ ψ : SFormula} (h1 : Band B φ) (h2 : Band B ψ) : Band B (φ ⇔ ψ) :=
  fun _ hv => (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

private lemma band_all {B x : ℕ} {φ : SFormula} (h : Band B φ) : Band B (all x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_all hv).1

private lemma band_ex {B x : ℕ} {φ : SFormula} (h : Band B φ) : Band B (ex x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_ex hv).1

private lemma bandJ_of_band {B : ℕ} {φ : SFormula} (h : Band B φ) :
    BandJ B (incl.onBoundedFormula φ) :=
  fun v hv => h v (mem_freeVarFinset_onBoundedFormula incl φ hv)

private lemma bandJ_memJ {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : BandJ B (memJ x y) :=
  fun _ hv => (mem_freeVarFinset_memJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_eqJ {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) : BandJ B (eqJ x y) :=
  fun _ hv => (mem_freeVarFinset_eqJ hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_jEq {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    BandJ B (Term.equal (jTerm x) (Term.var y)) :=
  fun _ hv => (mem_freeVarFinset_jEq hv).elim (· ▸ hx) (· ▸ hy)

private lemma bandJ_not {B : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (∼φ) :=
  fun _ hv => h _ (mem_freeVarFinset_not hv)

private lemma bandJ_inf {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⊓ ψ) :=
  fun _ hv => (mem_freeVarFinset_inf hv).elim (h1 _) (h2 _)

private lemma bandJ_sup {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⊔ ψ) :=
  fun _ hv => (mem_freeVarFinset_sup hv).elim (h1 _) (h2 _)

private lemma bandJ_imp {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⟹ ψ) :=
  fun _ hv => (mem_freeVarFinset_imp hv).elim (h1 _) (h2 _)

private lemma bandJ_iff {B : ℕ} {φ ψ : SFormulaJ} (h1 : BandJ B φ) (h2 : BandJ B ψ) :
    BandJ B (φ ⇔ ψ) :=
  fun _ hv => (mem_freeVarFinset_iff hv).elim (h1 _) (h2 _)

private lemma bandJ_allJ {B x : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (allJ x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_allJ hv).1

private lemma bandJ_exJ {B x : ℕ} {φ : SFormulaJ} (h : BandJ B φ) : BandJ B (exJ x φ) :=
  fun _ hv => h _ (mem_freeVarFinset_exJ hv).1

private lemma band_subset {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    Band B (subset x y) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) hx) (band_mem (Or.inr (by omega)) hy))

private lemma band_isEmpty {B x : ℕ} (hx : BandVar B x) : Band B (isEmpty x) :=
  band_all (band_not (band_mem (Or.inr (by omega)) hx))

private lemma band_isSucc {B s z : ℕ} (hs : BandVar B s) (hz : BandVar B z) :
    Band B (isSucc s z) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hs)
    (band_sup (band_mem (Or.inr (by omega)) hz) (band_eq (Or.inr (by omega)) hz)))

private lemma band_isPowerset {B p x : ℕ} (hp : BandVar B p) (hx : BandVar B x) :
    Band B (isPowerset p x) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hp) (band_subset (Or.inr (by omega)) hx))

private lemma band_isSingleton {B t a : ℕ} (ht : BandVar B t) (ha : BandVar B a) :
    Band B (isSingleton t a) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) ht) (band_eq (Or.inr (by omega)) ha))

private lemma band_isDoubleton {B t a b : ℕ} (ht : BandVar B t) (ha : BandVar B a)
    (hb : BandVar B b) : Band B (isDoubleton t a b) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) ht)
    (band_sup (band_eq (Or.inr (by omega)) ha) (band_eq (Or.inr (by omega)) hb)))

private lemma band_isPair {B z a b : ℕ} (hz : BandVar B z) (ha : BandVar B a) (hb : BandVar B b) :
    Band B (isPair z a b) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hz)
    (band_sup (band_isSingleton (Or.inr (by omega)) ha)
      (band_isDoubleton (Or.inr (by omega)) ha hb)))

private lemma band_pairIn {B f a b : ℕ} (hf : BandVar B f) (ha : BandVar B a) (hb : BandVar B b) :
    Band B (pairIn f a b) :=
  band_ex (band_inf (band_isPair (Or.inr (by omega)) ha hb) (band_mem (Or.inr (by omega)) hf))

/-! ### Pure `{∈}`-formulas for ordinals, `V_α`, partial surjections, PWOs, and `IsGoodEmb` -/

noncomputable section PureFormulas

def isTransF (t : ℕ) : SFormula := all 2000 (mem 2000 t ⟹ subset 2000 t)

def isOrdF (α : ℕ) : SFormula := isTransF α ⊓ all 2001 (mem 2001 α ⟹ isTransF 2001)

def isLimOrdF (η : ℕ) : SFormula :=
  isOrdF η ⊓ ex 2002 (mem 2002 η) ⊓
  all 2003 (mem 2003 η ⟹ ex 2004 (isSucc 2004 2003 ⊓ mem 2004 η))


def isUnionF (a x : ℕ) : SFormula :=
  all 2005 (mem 2005 a ⇔ ex 2006 (mem 2006 x ⊓ mem 2005 2006))

def isFunF (f A B : ℕ) : SFormula :=
  all 2010 (mem 2010 A ⟹ ex 2011 (mem 2011 B ⊓ pairIn f 2010 2011)) ⊓
  all 2010 (all 2011 (all 2012
    ((mem 2010 A ⊓ pairIn f 2010 2011 ⊓ pairIn f 2010 2012) ⟹ eq 2011 2012)))

/-- `q` is a partial surjection from `X` onto `β`: single-valued on `X`, every `ξ ∈ β` has `x ∈ X` with `⟨x, ξ⟩ ∈ q`. -/
def isPartSurjF (q X β : ℕ) : SFormula :=
  all 2013 (all 2014 (all 2015
    ((mem 2013 X ⊓ pairIn q 2013 2014 ⊓ pairIn q 2013 2015) ⟹ eq 2014 2015))) ⊓
  all 2016 (mem 2016 β ⟹ ex 2017 (mem 2017 X ⊓ pairIn q 2017 2016))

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
  isOrdF α ⊓ ex 2028 (isVSeqF 2028 α ⊓ pairIn 2028 α v)

/-- Basic preservation clauses of `IsGoodEmb h ν ν'` on `u = V_ν`, `u' = V_{ν'}` (bound vars `2200..2205`). -/
def goodEmbBasicF (h u u' : ℕ) : SFormula :=
  isFunF h u u' ⊓
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2203) ⟹
      (mem 2200 2201 ⇔ mem 2202 2203))))) ⊓
  all 2200 (all 2201 (all 2202
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2202) ⟹ eq 2200 2201))) ⊓
  all 2200 (all 2202 ((mem 2200 u ⊓ pairIn h 2200 2202 ⊓ isOrdF 2200) ⟹ isOrdF 2202)) ⊓
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2203 ⊓ subset 2200 2201) ⟹
      subset 2202 2203)))) ⊓
  all 2200 (all 2202 ((mem 2200 u ⊓ pairIn h 2200 2202 ⊓ isEmpty 2200) ⟹ isEmpty 2202)) ⊓
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 u ⊓ mem 2201 u ⊓ pairIn h 2200 2202 ⊓ pairIn h 2201 2203 ⊓ isPowerset 2201 2200) ⟹
      isPowerset 2203 2202))))

/-- Filter preservation clauses of `IsGoodEmb`: binary intersections and principal fine sets (`2210..2216`). -/
def goodEmbFilterF (h u : ℕ) : SFormula :=
  all 2210 (all 2211 (all 2212 (all 2213 (all 2214 (all 2215
    ((mem 2210 u ⊓ mem 2211 u ⊓ mem 2212 u ⊓
      pairIn h 2210 2213 ⊓ pairIn h 2211 2214 ⊓ pairIn h 2212 2215 ⊓
      all 2216 (mem 2216 2212 ⇔ (mem 2216 2210 ⊓ mem 2216 2211))) ⟹
      all 2216 (mem 2216 2215 ⇔ (mem 2216 2213 ⊓ mem 2216 2214)))))))) ⊓
  all 2210 (all 2211 (all 2212 (all 2213 (all 2214 (all 2215
    ((mem 2210 u ⊓ mem 2211 u ⊓ mem 2212 u ⊓
      pairIn h 2210 2213 ⊓ pairIn h 2211 2214 ⊓ pairIn h 2212 2215 ⊓
      all 2216 (mem 2216 2212 ⇔ (subset 2216 2210 ⊓ mem 2211 2216))) ⟹
      all 2216 (mem 2216 2215 ⇔ (subset 2216 2213 ⊓ mem 2214 2216))))))))

/-- Sequence & intersection preservation clauses of `IsGoodEmb` (`2230..2243`). -/
def goodEmbSeqF (h u : ℕ) : SFormula :=
  all 2230 (all 2231 (all 2232 (all 2233 (all 2234 (all 2235
    ((mem 2230 u ⊓ mem 2231 u ⊓ mem 2232 u ⊓
      pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ pairIn h 2232 2235 ⊓ pairIn 2230 2231 2232) ⟹
      pairIn 2233 2234 2235)))))) ⊓
  all 2230 (all 2231 (all 2232 (all 2233 (all 2234 (all 2235
    ((mem 2230 u ⊓ mem 2231 u ⊓ mem 2232 u ⊓
      pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ pairIn h 2232 2235 ⊓ isFunF 2230 2231 2232) ⟹
      isFunF 2233 2234 2235)))))) ⊓
  all 2230 (all 2231 (all 2233 (all 2234
    ((mem 2230 u ⊓ mem 2231 u ⊓ pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ isOrdF 2230 ⊓
      all 2236 (all 2237 (all 2238 (all 2239
        ((mem 2236 2230 ⊓ mem 2237 2230 ⊓ mem 2236 2237 ⊓
          pairIn 2231 2236 2238 ⊓ pairIn 2231 2237 2239) ⟹ subset 2239 2238))))) ⟹
      all 2236 (all 2237 (all 2238 (all 2239
        ((mem 2236 2233 ⊓ mem 2237 2233 ⊓ mem 2236 2237 ⊓
          pairIn 2234 2236 2238 ⊓ pairIn 2234 2237 2239) ⟹ subset 2239 2238)))))))) ⊓
  all 2230 (all 2231 (all 2232 (all 2240 (all 2233 (all 2234 (all 2235 (all 2241
    ((mem 2230 u ⊓ mem 2231 u ⊓ mem 2232 u ⊓ mem 2240 u ⊓
      pairIn h 2230 2233 ⊓ pairIn h 2231 2234 ⊓ pairIn h 2232 2235 ⊓ pairIn h 2240 2241 ⊓
      all 2242 (mem 2242 2240 ⇔ (mem 2242 2232 ⊓
        all 2236 (all 2238 ((mem 2236 2230 ⊓ pairIn 2231 2236 2238) ⟹ mem 2242 2238))))) ⟹
      all 2242 (mem 2242 2241 ⇔ (mem 2242 2235 ⊓
        all 2236 (all 2238 ((mem 2236 2233 ⊓ pairIn 2234 2236 2238) ⟹ mem 2242 2238))))))))))))

/-- Collection preservation clauses of `IsGoodEmb`: `IsLimOrdZ`, `IsVAtZ`, `IsPartSurjZ`, `Λ`, and `C` (`2250..2257`). -/
def goodEmbCollF (h u : ℕ) : SFormula :=
  all 2250 (all 2251 ((mem 2250 u ⊓ pairIn h 2250 2251 ⊓ isLimOrdF 2250) ⟹ isLimOrdF 2251)) ⊓
  all 2250 (all 2251 (all 2252 (all 2253
    ((mem 2250 u ⊓ mem 2251 u ⊓ pairIn h 2250 2252 ⊓ pairIn h 2251 2253 ⊓ isVAtF 2250 2251) ⟹
      isVAtF 2252 2253)))) ⊓
  all 2250 (all 2251 (all 2252 (all 2253 (all 2254 (all 2255
    ((mem 2250 u ⊓ mem 2251 u ⊓ mem 2252 u ⊓
      pairIn h 2250 2253 ⊓ pairIn h 2251 2254 ⊓ pairIn h 2252 2255 ⊓ isPartSurjF 2250 2251 2252) ⟹
      isPartSurjF 2253 2254 2255)))))) ⊓
  all 2250 (all 2251 (all 2252 (all 2253 (all 2254 (all 2255
    ((mem 2250 u ⊓ mem 2251 u ⊓ mem 2252 u ⊓
      pairIn h 2250 2253 ⊓ pairIn h 2251 2254 ⊓ pairIn h 2252 2255 ⊓
      all 2256 (mem 2256 2252 ⇔ (subset 2256 2250 ⊓ ex 2257 (isPartSurjF 2257 2251 2256)))) ⟹
      all 2256 (mem 2256 2255 ⇔ (subset 2256 2253 ⊓ ex 2257 (isPartSurjF 2257 2254 2256))))))))) ⊓
  all 2250 (all 2251 (all 2252 (all 2253
    ((mem 2250 u ⊓ mem 2251 u ⊓ pairIn h 2250 2252 ⊓ pairIn h 2251 2253 ⊓
      all 2254 (mem 2254 2251 ⇔ (subset 2254 2250 ⊓ ex 2255 (isUnionF 2255 2254 ⊓ mem 2255 2250)))) ⟹
      all 2254 (mem 2254 2253 ⇔ (subset 2254 2252 ⊓ ex 2255 (isUnionF 2255 2254 ⊓ mem 2255 2252)))))))

/-- Pure `{∈}`-formula `isGoodEmbF h ν ν'` (`2270..2271`). -/
def isGoodEmbF (h ν ν' : ℕ) : SFormula :=
  isOrdF ν ⊓ isOrdF ν' ⊓
  ex 2270 (ex 2271 (isVAtF 2270 ν ⊓ isVAtF 2271 ν' ⊓
    goodEmbBasicF h 2270 2271 ⊓ goodEmbFilterF h 2270 ⊓ goodEmbSeqF h 2270 ⊓ goodEmbCollF h 2270))

/-- Pure `{∈}`-formula `isGammaExtF γ η`: `η` is a `(γ, ∞)`-good-extendible ordinal (`2275..2278`). -/
def isGammaExtF (γ η : ℕ) : SFormula :=
  isOrdF η ⊓ mem γ η ⊓
  all 2275 ((isOrdF 2275 ⊓ mem η 2275) ⟹
    ex 2276 (ex 2277 (isGoodEmbF 2277 2275 2276 ⊓ pairIn 2277 γ γ ⊓
      ex 2278 (pairIn 2277 η 2278 ⊓ mem 2275 2278))))

/-- Pure `{∈}`-formula `isExtSeqF e γ θ`: transfinite counterexample sequence on `succ θ` (`2280..2291`). -/
def isExtSeqF (e γ θ : ℕ) : SFormula :=
  isOrdF θ ⊓
  ex 2280 (isSucc 2280 θ ⊓
    all 2281 (mem 2281 e ⟹ ex 2282 (mem 2282 2280 ⊓ ex 2283 (isPair 2281 2282 2283))) ⊓
    all 2282 (mem 2282 2280 ⟹ ex 2283 (isOrdF 2283 ⊓ pairIn e 2282 2283)) ⊓
    all 2282 (all 2283 (all 2284 ((pairIn e 2282 2283 ⊓ pairIn e 2282 2284) ⟹ eq 2283 2284))) ⊓
    all 2285 (all 2283 ((isEmpty 2285 ⊓ isSucc 2283 γ) ⟹ pairIn e 2285 2283)) ⊓
    all 2282 (all 2286 (all 2283 (all 2284
      ((mem 2282 θ ⊓ isSucc 2286 2282 ⊓ pairIn e 2282 2283 ⊓ pairIn e 2286 2284) ⟹
        (isOrdF 2284 ⊓ mem 2283 2284 ⊓
          ∼(ex 2276 (ex 2277 (isGoodEmbF 2277 2284 2276 ⊓ pairIn 2277 γ γ ⊓
            ex 2278 (pairIn 2277 2283 2278 ⊓ mem 2284 2278)))) ⊓
          all 2287 ((mem 2287 2284 ⊓ mem 2283 2287) ⟹
            ex 2276 (ex 2277 (isGoodEmbF 2277 2287 2276 ⊓ pairIn 2277 γ γ ⊓
              ex 2278 (pairIn 2277 2283 2278 ⊓ mem 2287 2278))))))))) ⊓
    all 2288 (all 2283 ((mem 2288 2280 ⊓ isLimOrdF 2288 ⊓ pairIn e 2288 2283) ⟹
      all 2289 (mem 2289 2283 ⇔ ex 2290 (ex 2291 (mem 2290 2288 ⊓ pairIn e 2290 2291 ⊓ mem 2289 2291))))))

private lemma band_isTransF {B t : ℕ} (ht : BandVar B t) : Band B (isTransF t) :=
  band_all (band_imp (band_mem (Or.inr (by omega)) ht) (band_subset (Or.inr (by omega)) ht))

private lemma band_isOrdF {B α : ℕ} (hα : BandVar B α) : Band B (isOrdF α) :=
  band_inf (band_isTransF hα)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα) (band_isTransF (Or.inr (by omega)))))

private lemma band_isLimOrdF {B η : ℕ} (hη : BandVar B η) : Band B (isLimOrdF η) :=
  band_inf (band_inf (band_isOrdF hη) (band_ex (band_mem (Or.inr (by omega)) hη)))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hη)
      (band_ex (band_inf (band_isSucc (Or.inr (by omega)) (Or.inr (by omega)))
        (band_mem (Or.inr (by omega)) hη)))))

private lemma band_isFunF {B f A B' : ℕ} (hf : BandVar B f) (hA : BandVar B A) (hB : BandVar B B') :
    Band B (isFunF f A B') :=
  band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hA)
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hB)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isPartSurjF {B q X β : ℕ} (hq : BandVar B q) (hX : BandVar B X) (hβ : BandVar B β) :
    Band B (isPartSurjF q X β) :=
  band_inf
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hq (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hq (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hβ)
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isVSeqF {B s α : ℕ} (hs : BandVar B s) (hα : BandVar B α) : Band B (isVSeqF s α) :=
  band_inf (band_isOrdF hα)
    (band_ex (band_inf (band_inf (band_inf (band_inf
      (band_isSucc (Or.inr (by omega)) hα)
      (band_all (band_imp (band_mem (Or.inr (by omega)) hs)
        (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_imp
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_ex (band_inf (band_pairIn hs (Or.inr (by omega)) (Or.inr (by omega)))
              (band_subset (Or.inr (by omega)) (Or.inr (by omega))))))))))))))

private lemma band_isVAtF {B v α : ℕ} (hv : BandVar B v) (hα : BandVar B α) : Band B (isVAtF v α) :=
  band_inf (band_isOrdF hα)
    (band_ex (band_inf (band_isVSeqF (Or.inr (by omega)) hα)
      (band_pairIn (Or.inr (by omega)) hα hv)))


private lemma band_isUnionF {B a x : ℕ} (ha : BandVar B a) (hx : BandVar B x) : Band B (isUnionF a x) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) ha)
    (band_ex (band_inf (band_mem (Or.inr (by omega)) hx) (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))

private lemma band_goodEmbBasicF {B h u u' : ℕ} (hh : BandVar B h) (hu : BandVar B u) (hu' : BandVar B u') :
    Band B (goodEmbBasicF h u u') :=
  band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
    (band_isFunF hh hu hu')
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isOrdF (Or.inr (by omega))))
      (band_isOrdF (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_subset (Or.inr (by omega)) (Or.inr (by omega))))
      (band_subset (Or.inr (by omega)) (Or.inr (by omega)))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isEmpty (Or.inr (by omega))))
      (band_isEmpty (Or.inr (by omega)))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu)
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isPowerset (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isPowerset (Or.inr (by omega)) (Or.inr (by omega))))))))

private lemma band_goodEmbFilterF {B h u : ℕ} (hh : BandVar B h) (hu : BandVar B u) :
    Band B (goodEmbFilterF h u) :=
  band_inf
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

private lemma band_goodEmbSeqF {B h u : ℕ} (hh : BandVar B h) (hu : BandVar B u) :
    Band B (goodEmbSeqF h u) :=
  band_inf (band_inf (band_inf
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isFunF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isOrdF (Or.inr (by omega))))
        (band_all (band_all (band_all (band_all (band_imp
          (band_inf (band_inf (band_inf (band_inf
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
            (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
            (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (band_subset (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_inf
          (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_subset (Or.inr (by omega)) (Or.inr (by omega))))))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu)) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_all (band_all (band_imp
              (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
                (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
              (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_all (band_all (band_imp
            (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
              (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))))))))))

private lemma band_goodEmbCollF {B h u : ℕ} (hh : BandVar B h) (hu : BandVar B u) :
    Band B (goodEmbCollF h u) :=
  band_inf (band_inf (band_inf (band_inf
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isLimOrdF (Or.inr (by omega))))
      (band_isLimOrdF (Or.inr (by omega))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isVAtF (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isVAtF (Or.inr (by omega)) (Or.inr (by omega)))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_isPartSurjF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isPartSurjF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))
    (band_all (band_all (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
            (band_ex (band_isPartSurjF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_isPartSurjF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hu) (band_mem (Or.inr (by omega)) hu))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hh (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
            (band_ex (band_inf (band_isUnionF (Or.inr (by omega)) (Or.inr (by omega)))
              (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_inf (band_subset (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_inf (band_isUnionF (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

private lemma band_isGoodEmbF {B h ν ν' : ℕ} (hh : BandVar B h) (hν : BandVar B ν) (hν' : BandVar B ν') :
    Band B (isGoodEmbF h ν ν') :=
  band_inf (band_inf (band_isOrdF hν) (band_isOrdF hν'))
    (band_ex (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_isVAtF (Or.inr (by omega)) hν)
      (band_isVAtF (Or.inr (by omega)) hν'))
      (band_goodEmbBasicF hh (Or.inr (by omega)) (Or.inr (by omega))))
      (band_goodEmbFilterF hh (Or.inr (by omega))))
      (band_goodEmbSeqF hh (Or.inr (by omega))))
      (band_goodEmbCollF hh (Or.inr (by omega))))))

private lemma band_isGammaExtF {B γ η : ℕ} (hγ : BandVar B γ) (hη : BandVar B η) :
    Band B (isGammaExtF γ η) :=
  band_inf (band_inf (band_isOrdF hη) (band_mem hγ hη))
    (band_all (band_imp (band_inf (band_isOrdF (Or.inr (by omega))) (band_mem hη (Or.inr (by omega))))
      (band_ex (band_ex (band_inf (band_inf
        (band_isGoodEmbF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn (Or.inr (by omega)) hγ hγ))
        (band_ex (band_inf (band_pairIn (Or.inr (by omega)) hη (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isExtSeqF {B e γ θ : ℕ} (he : BandVar B e) (hγ : BandVar B γ) (hθ : BandVar B θ) :
    Band B (isExtSeqF e γ θ) :=
  band_inf (band_isOrdF hθ)
    (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
      (band_isSucc (Or.inr (by omega)) hθ)
      (band_all (band_imp (band_mem (Or.inr (by omega)) he)
        (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))
      (band_all (band_imp (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_isOrdF (Or.inr (by omega)))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_all (band_imp
        (band_inf (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
        (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
      (band_all (band_all (band_imp
        (band_inf (band_isEmpty (Or.inr (by omega))) (band_isSucc (Or.inr (by omega)) hγ))
        (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega)))))))
      (band_all (band_all (band_all (band_all (band_imp
        (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hθ)
          (band_isSucc (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
        (band_inf (band_inf (band_inf (band_isOrdF (Or.inr (by omega)))
          (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
          (band_not (band_ex (band_ex (band_inf (band_inf
            (band_isGoodEmbF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
            (band_pairIn (Or.inr (by omega)) hγ hγ))
            (band_ex (band_inf (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
              (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
          (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
            (band_ex (band_ex (band_inf (band_inf
              (band_isGoodEmbF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
              (band_pairIn (Or.inr (by omega)) hγ hγ))
              (band_ex (band_inf (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
                (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))))))
      (band_all (band_all (band_imp
        (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_isLimOrdF (Or.inr (by omega))))
          (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
        (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
            (band_pairIn he (Or.inr (by omega)) (Or.inr (by omega))))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

end PureFormulas

/-! ### Part 2: Semantics, realization lemmas, `ZF(j)` axioms, and `V_α` hierarchy -/

section Semantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReduct : setLang.Structure M := incl.reduct M

def IsLimOrdZ (η : M) : Prop :=
  IsOrdZ η ∧ (∃ z : M, MemZ z η) ∧ ∀ τ : M, MemZ τ η → ∃ s : M, IsSuccZ s τ ∧ MemZ s η

def IsPartSurjZ (q X β : M) : Prop :=
  (∀ x y₁ y₂ : M, MemZ x X → PairInZ q x y₁ → PairInZ q x y₂ → y₁ = y₂) ∧
  (∀ ξ : M, MemZ ξ β → ∃ x : M, MemZ x X ∧ PairInZ q x ξ)

def GoodEmbBasic (h u u' : M) : Prop :=
  IsFunZ h u u' ∧
  (∀ x y hx hy : M, MemZ x u → MemZ y u → PairInZ h x hx → PairInZ h y hy →
    (MemZ x y ↔ MemZ hx hy)) ∧
  (∀ x y z : M, MemZ x u → MemZ y u → PairInZ h x z → PairInZ h y z → x = y) ∧
  (∀ x hx : M, MemZ x u → PairInZ h x hx → IsOrdZ x → IsOrdZ hx) ∧
  (∀ x y hx hy : M, MemZ x u → MemZ y u → PairInZ h x hx → PairInZ h y hy →
    SubZ x y → SubZ hx hy) ∧
  (∀ x hx : M, MemZ x u → PairInZ h x hx → IsEmpZ x → IsEmpZ hx) ∧
  (∀ x p hx hp : M, MemZ x u → MemZ p u → PairInZ h x hx → PairInZ h p hp →
    IsPowZ p x → IsPowZ hp hx)

def GoodEmbFilter (h u : M) : Prop :=
  (∀ a b c ha hb hc : M, MemZ a u → MemZ b u → MemZ c u →
    PairInZ h a ha → PairInZ h b hb → PairInZ h c hc →
    (∀ z : M, MemZ z c ↔ MemZ z a ∧ MemZ z b) →
    (∀ z : M, MemZ z hc ↔ MemZ z ha ∧ MemZ z hb)) ∧
  (∀ Y x A hY hx hA : M, MemZ Y u → MemZ x u → MemZ A u →
    PairInZ h Y hY → PairInZ h x hx → PairInZ h A hA →
    (∀ σ : M, MemZ σ A ↔ SubZ σ Y ∧ MemZ x σ) →
    (∀ σ : M, MemZ σ hA ↔ SubZ σ hY ∧ MemZ hx σ))

def GoodEmbSeq (h u : M) : Prop :=
  (∀ F a b hF ha hb : M, MemZ F u → MemZ a u → MemZ b u →
    PairInZ h F hF → PairInZ h a ha → PairInZ h b hb →
    PairInZ F a b → PairInZ hF ha hb) ∧
  (∀ F A B hF hA hB : M, MemZ F u → MemZ A u → MemZ B u →
    PairInZ h F hF → PairInZ h A hA → PairInZ h B hB →
    IsFunZ F A B → IsFunZ hF hA hB) ∧
  (∀ γ F hγ hF : M, MemZ γ u → MemZ F u → PairInZ h γ hγ → PairInZ h F hF → IsOrdZ γ →
    (∀ ξ₁ ξ₂ A₁ A₂ : M, MemZ ξ₁ γ → MemZ ξ₂ γ → MemZ ξ₁ ξ₂ →
      PairInZ F ξ₁ A₁ → PairInZ F ξ₂ A₂ → SubZ A₂ A₁) →
    (∀ ξ₁ ξ₂ A₁ A₂ : M, MemZ ξ₁ hγ → MemZ ξ₂ hγ → MemZ ξ₁ ξ₂ →
      PairInZ hF ξ₁ A₁ → PairInZ hF ξ₂ A₂ → SubZ A₂ A₁)) ∧
  (∀ γ F B I hγ hF hB hI : M, MemZ γ u → MemZ F u → MemZ B u → MemZ I u →
    PairInZ h γ hγ → PairInZ h F hF → PairInZ h B hB → PairInZ h I hI →
    (∀ z : M, MemZ z I ↔ MemZ z B ∧ ∀ ξ A : M, MemZ ξ γ → PairInZ F ξ A → MemZ z A) →
    (∀ z : M, MemZ z hI ↔ MemZ z hB ∧ ∀ ξ A : M, MemZ ξ hγ → PairInZ hF ξ A → MemZ z A))

def GoodEmbColl (h u : M) : Prop :=
  (∀ α hα : M, MemZ α u → PairInZ h α hα → IsLimOrdZ α → IsLimOrdZ hα) ∧
  (∀ v α hv hα : M, MemZ v u → MemZ α u → PairInZ h v hv → PairInZ h α hα →
    IsVAtZ v α → IsVAtZ hv hα) ∧
  (∀ g v τ hg hv hτ : M, MemZ g u → MemZ v u → MemZ τ u →
    PairInZ h g hg → PairInZ h v hv → PairInZ h τ hτ →
    IsPartSurjZ g v τ → IsPartSurjZ hg hv hτ) ∧
  (∀ X v L hX hv hL : M, MemZ X u → MemZ v u → MemZ L u →
    PairInZ h X hX → PairInZ h v hv → PairInZ h L hL →
    (∀ τ : M, MemZ τ L ↔ SubZ τ X ∧ ∃ g : M, IsPartSurjZ g v τ) →
    (∀ τ : M, MemZ τ hL ↔ SubZ τ hX ∧ ∃ g : M, IsPartSurjZ g hv τ)) ∧
  (∀ L C hL hC : M, MemZ L u → MemZ C u → PairInZ h L hL → PairInZ h C hC →
    (∀ σ : M, MemZ σ C ↔ SubZ σ L ∧ ∃ a : M, IsUnionZ a σ ∧ MemZ a L) →
    (∀ σ : M, MemZ σ hC ↔ SubZ σ hL ∧ ∃ a : M, IsUnionZ a σ ∧ MemZ a hL))

def IsGoodEmb (h ν ν' : M) : Prop :=
  IsOrdZ ν ∧ IsOrdZ ν' ∧
  ∃ u u' : M, IsVAtZ u ν ∧ IsVAtZ u' ν' ∧
    GoodEmbBasic h u u' ∧ GoodEmbFilter h u ∧ GoodEmbSeq h u ∧ GoodEmbColl h u

def IsGammaExt (γ η : M) : Prop :=
  IsOrdZ η ∧ MemZ γ η ∧
  ∀ ν : M, IsOrdZ ν → MemZ η ν →
    ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h η η' ∧ MemZ ν η'

def IsExtSeq (e γ θ : M) : Prop :=
  IsOrdZ θ ∧
  ∃ a : M, IsSuccZ a θ ∧
    (∀ p : M, MemZ p e → ∃ ξ : M, MemZ ξ a ∧ ∃ v : M, IsPairZ p ξ v) ∧
    (∀ ξ : M, MemZ ξ a → ∃ v : M, IsOrdZ v ∧ PairInZ e ξ v) ∧
    (∀ ξ v₁ v₂ : M, PairInZ e ξ v₁ → PairInZ e ξ v₂ → v₁ = v₂) ∧
    (∀ z sγ : M, IsEmpZ z → IsSuccZ sγ γ → PairInZ e z sγ) ∧
    (∀ ξ ξ' v w : M, MemZ ξ θ → IsSuccZ ξ' ξ → PairInZ e ξ v → PairInZ e ξ' w →
      IsOrdZ w ∧ MemZ v w ∧
      (¬ ∃ ν' h : M, IsGoodEmb h w ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ w η') ∧
      ∀ ν : M, MemZ ν w → MemZ v ν →
        ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν η') ∧
    (∀ lam v : M, MemZ lam a → IsLimOrdZ lam → PairInZ e lam v →
      ∀ z : M, MemZ z v ↔ ∃ τ u : M, MemZ τ lam ∧ PairInZ e τ u ∧ MemZ z u)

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
  · intro h a; convert h (fun _ => a) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i; convert h (i ()) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_ex (v : ℕ → M) (x : ℕ) (φ : SFormula) :
    Formula.Realize (ex x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [ex, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩; refine ⟨i (), ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩; refine ⟨fun _ => a, ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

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

private lemma realize_allJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (allJ x φ) v ↔ ∀ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [allJ, Formula.realize_iAlls, Formula.realize_relabel]
  constructor
  · intro h a; convert h (fun _ => a) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · intro h i; convert h (i ()) using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

private lemma realize_exJ (v : ℕ → M) (x : ℕ) (φ : SFormulaJ) :
    Formula.Realize (exJ x φ) v ↔ ∃ a : M, Formula.Realize φ (Function.update v x a) := by
  simp only [exJ, Formula.realize_iExs, Formula.realize_relabel]
  constructor
  · rintro ⟨i, h⟩; refine ⟨i (), ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]
  · rintro ⟨a, h⟩; refine ⟨fun _ => a, ?_⟩; convert h using 2; ext n; by_cases hn : n = x <;> simp [hn, Function.update]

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

private lemma realize_onBoundedFormula_formula (φ : SFormula) (v : ℕ → M) :
    Formula.Realize (incl.onBoundedFormula φ) v ↔ Formula.Realize φ v :=
  LHom.realize_onFormula incl φ

/-! #### Realization lemmas `r_*` -/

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

private lemma r_isPowerset (v : ℕ → M) {p x : ℕ} (hp : p ≠ 1007) (hx : x ≠ 1007 ∧ x ≠ 1000) :
    Formula.Realize (isPowerset p x) v ↔ IsPowZ (v p) (v x) := by
  simp [isPowerset, IsPowZ, realize_all, realize_mem,
    r_subset (x := 1007) (y := x) _ (by omega) hx.2,
    Function.update_of_ne hp, Function.update_of_ne hx.1]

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
  simp only [isPair, IsPairZ, realize_all, Formula.realize_iff, realize_mem, Formula.realize_sup,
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

private lemma r_isLimOrdF (v : ℕ → M) {η : ℕ} (hη : η < 1000 ∨ 2005 ≤ η) :
    Formula.Realize (isLimOrdF η) v ↔ IsLimOrdZ (v η) := by
  simp only [isLimOrdF, IsLimOrdZ, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := η) _ (by omega),
    r_isSucc (s := 2004) (z := 2003) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : η ≠ 2002),
    Function.update_of_ne (by omega : η ≠ 2003),
    Function.update_of_ne (by omega : η ≠ 2004),
    Function.update_of_ne (by omega : (2003 : ℕ) ≠ 2004),
    and_assoc]


private lemma r_isUnionF (v : ℕ → M) {a x : ℕ}
    (ha : a < 1000 ∨ 2007 ≤ a) (hx : x < 1000 ∨ 2007 ≤ x) :
    Formula.Realize (isUnionF a x) v ↔ IsUnionZ (v a) (v x) := by
  simp only [isUnionF, IsUnionZ, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : a ≠ 2005), Function.update_of_ne (by omega : x ≠ 2005),
    Function.update_of_ne (by omega : x ≠ 2006), Function.update_of_ne (by omega : (2005 : ℕ) ≠ 2006)]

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

private lemma r_isPartSurjF (v : ℕ → M) {q X β : ℕ}
    (hq : q < 1000 ∨ 2018 ≤ q) (hX : X < 1000 ∨ 2018 ≤ X) (hβ : β < 1000 ∨ 2018 ≤ β) :
    Formula.Realize (isPartSurjF q X β) v ↔ IsPartSurjZ (v q) (v X) (v β) := by
  simp only [isPartSurjF, IsPartSurjZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem, realize_eq,
    r_pairIn (f := q) (a := 2013) (b := 2014) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := q) (a := 2013) (b := 2015) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := q) (a := 2017) (b := 2016) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : q ≠ 2013),
    Function.update_of_ne (by omega : q ≠ 2014),
    Function.update_of_ne (by omega : q ≠ 2015),
    Function.update_of_ne (by omega : q ≠ 2016),
    Function.update_of_ne (by omega : q ≠ 2017),
    Function.update_of_ne (by omega : X ≠ 2013),
    Function.update_of_ne (by omega : X ≠ 2014),
    Function.update_of_ne (by omega : X ≠ 2015),
    Function.update_of_ne (by omega : X ≠ 2016),
    Function.update_of_ne (by omega : X ≠ 2017),
    Function.update_of_ne (by omega : β ≠ 2016),
    Function.update_of_ne (by omega : (2013 : ℕ) ≠ 2014),
    Function.update_of_ne (by omega : (2013 : ℕ) ≠ 2015),
    Function.update_of_ne (by omega : (2014 : ℕ) ≠ 2015),
    Function.update_of_ne (by omega : (2016 : ℕ) ≠ 2017)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun x y₁ y₂ hx p1 p2 => h1 x y₁ y₂ ⟨⟨hx, p1⟩, p2⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun x y₁ y₂ ⟨⟨hx, p1⟩, p2⟩ => h1 x y₁ y₂ hx p1 p2, h2⟩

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
    exact ⟨h1, h2, h3, fun g v1 v2 p1 p2 => h4 g v1 v2 ⟨p1, p2⟩,
      fun g u hg hu z => h5 g u ⟨hg, hu⟩ z⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun g v1 v2 ⟨p1, p2⟩ => h4 g v1 v2 p1 p2⟩,
      fun g u ⟨hg, hu⟩ z => h5 g u hg hu z⟩

private lemma r_isVAtF (v : ℕ → M) {u α : ℕ}
    (hu : u < 1000 ∨ 2029 ≤ u) (hα : α < 1000 ∨ 2029 ≤ α) :
    Formula.Realize (isVAtF u α) v ↔ IsVAtZ (v u) (v α) := by
  simp only [isVAtF, IsVAtZ, Formula.realize_inf, realize_ex,
    r_isOrdF (α := α) _ (by omega),
    r_isVSeqF (s := 2028) (α := α) _ (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2028) (a := α) (b := u) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp [Function.update_of_ne (by omega : u ≠ 2028), Function.update_of_ne (by omega : α ≠ 2028)]

private lemma r_goodEmbBasicF (v : ℕ → M) {h u u' : ℕ}
    (hh : h < 1000 ∨ 2206 ≤ h) (hu : u < 1000 ∨ 2206 ≤ u) (hu' : u' < 1000 ∨ 2206 ≤ u') :
    Formula.Realize (goodEmbBasicF h u u') v ↔ GoodEmbBasic (v h) (v u) (v u') := by
  simp only [goodEmbBasicF, GoodEmbBasic, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem, realize_eq,
    r_isFunF (f := h) (A := u) (B := u') _ (by omega) (by omega) (by omega),
    r_pairIn (f := h) (a := 2200) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2201) (b := 2203) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2201) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isOrdF (α := 2200) _ (Or.inr (by omega)),
    r_isOrdF (α := 2202) _ (Or.inr (by omega)),
    r_subset (x := 2200) (y := 2201) _ (by omega) (by omega),
    r_subset (x := 2202) (y := 2203) _ (by omega) (by omega),
    r_isEmpty (x := 2200) _ (by omega),
    r_isEmpty (x := 2202) _ (by omega),
    r_isPowerset (p := 2201) (x := 2200) _ (by omega) ⟨by omega, by omega⟩,
    r_isPowerset (p := 2203) (x := 2202) _ (by omega) ⟨by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2200), Function.update_of_ne (by omega : h ≠ 2201),
    Function.update_of_ne (by omega : h ≠ 2202), Function.update_of_ne (by omega : h ≠ 2203),
    Function.update_of_ne (by omega : u ≠ 2200), Function.update_of_ne (by omega : u ≠ 2201),
    Function.update_of_ne (by omega : u ≠ 2202), Function.update_of_ne (by omega : u ≠ 2203),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2201), Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2203), Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2203), Function.update_of_ne (by omega : (2202 : ℕ) ≠ 2203)]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1,
      fun x y hx hy a b c d => h2 x y hx hy ⟨⟨⟨a, b⟩, c⟩, d⟩,
      fun x y z a b c d => h3 x y z ⟨⟨⟨a, b⟩, c⟩, d⟩,
      fun x hx a b c => h4 x hx ⟨⟨a, b⟩, c⟩,
      fun x y hx hy a b c d e => h5 x y hx hy ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩,
      fun x hx a b c => h6 x hx ⟨⟨a, b⟩, c⟩,
      fun x p hx hp a b c d e => h7 x p hx hp ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1,
      fun x y hx hy ⟨⟨⟨a, b⟩, c⟩, d⟩ => h2 x y hx hy a b c d⟩,
      fun x y z ⟨⟨⟨a, b⟩, c⟩, d⟩ => h3 x y z a b c d⟩,
      fun x hx ⟨⟨a, b⟩, c⟩ => h4 x hx a b c⟩,
      fun x y hx hy ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => h5 x y hx hy a b c d e⟩,
      fun x hx ⟨⟨a, b⟩, c⟩ => h6 x hx a b c⟩,
      fun x p hx hp ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => h7 x p hx hp a b c d e⟩

private lemma r_goodEmbFilterF (v : ℕ → M) {h u : ℕ}
    (hh : h < 1000 ∨ 2217 ≤ h) (hu : u < 1000 ∨ 2217 ≤ u) :
    Formula.Realize (goodEmbFilterF h u) v ↔ GoodEmbFilter (v h) (v u) := by
  simp only [goodEmbFilterF, GoodEmbFilter, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem,
    r_pairIn (f := h) (a := 2210) (b := 2213) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2211) (b := 2214) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2212) (b := 2215) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_subset (x := 2216) (y := 2210) _ (by omega) (by omega),
    r_subset (x := 2216) (y := 2213) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2210), Function.update_of_ne (by omega : h ≠ 2211),
    Function.update_of_ne (by omega : h ≠ 2212), Function.update_of_ne (by omega : h ≠ 2213),
    Function.update_of_ne (by omega : h ≠ 2214), Function.update_of_ne (by omega : h ≠ 2215),
    Function.update_of_ne (by omega : u ≠ 2210), Function.update_of_ne (by omega : u ≠ 2211),
    Function.update_of_ne (by omega : u ≠ 2212), Function.update_of_ne (by omega : u ≠ 2213),
    Function.update_of_ne (by omega : u ≠ 2214), Function.update_of_ne (by omega : u ≠ 2215),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2211), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2212),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2213), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2214),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2215), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2212), Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2214), Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2215),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2216), Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2214), Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2215),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2216), Function.update_of_ne (by omega : (2213 : ℕ) ≠ 2214),
    Function.update_of_ne (by omega : (2213 : ℕ) ≠ 2215), Function.update_of_ne (by omega : (2213 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2214 : ℕ) ≠ 2215), Function.update_of_ne (by omega : (2214 : ℕ) ≠ 2216),
    Function.update_of_ne (by omega : (2215 : ℕ) ≠ 2216)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c ha hb hc p1 p2 p3 p4 p5 p6 p7 => h1 a b c ha hb hc ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩,
      fun Y x A hY hx hA p1 p2 p3 p4 p5 p6 p7 => h2 Y x A hY hx hA ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c ha hb hc ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h1 a b c ha hb hc p1 p2 p3 p4 p5 p6 p7,
      fun Y x A hY hx hA ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h2 Y x A hY hx hA p1 p2 p3 p4 p5 p6 p7⟩

private lemma r_goodEmbSeqF (v : ℕ → M) {h u : ℕ}
    (hh : h < 1000 ∨ 2243 ≤ h) (hu : u < 1000 ∨ 2243 ≤ u) :
    Formula.Realize (goodEmbSeqF h u) v ↔ GoodEmbSeq (v h) (v u) := by
  simp only [goodEmbSeqF, GoodEmbSeq, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_mem,
    r_pairIn (f := h) (a := 2230) (b := 2233) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2231) (b := 2234) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2232) (b := 2235) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2240) (b := 2241) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2230) (a := 2231) (b := 2232) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2233) (a := 2234) (b := 2235) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isFunF (f := 2230) (A := 2231) (B := 2232) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isFunF (f := 2233) (A := 2234) (B := 2235) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isOrdF (α := 2230) _ (Or.inr (by omega)),
    r_pairIn (f := 2231) (a := 2236) (b := 2238) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2231) (a := 2237) (b := 2239) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2234) (a := 2236) (b := 2238) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2234) (a := 2237) (b := 2239) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_subset (x := 2239) (y := 2238) _ (by omega) (by omega)]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2230), Function.update_of_ne (by omega : h ≠ 2231),
    Function.update_of_ne (by omega : h ≠ 2232), Function.update_of_ne (by omega : h ≠ 2233),
    Function.update_of_ne (by omega : h ≠ 2234), Function.update_of_ne (by omega : h ≠ 2235),
    Function.update_of_ne (by omega : h ≠ 2240), Function.update_of_ne (by omega : h ≠ 2241),
    Function.update_of_ne (by omega : u ≠ 2230), Function.update_of_ne (by omega : u ≠ 2231),
    Function.update_of_ne (by omega : u ≠ 2232), Function.update_of_ne (by omega : u ≠ 2233),
    Function.update_of_ne (by omega : u ≠ 2234), Function.update_of_ne (by omega : u ≠ 2235),
    Function.update_of_ne (by omega : u ≠ 2240), Function.update_of_ne (by omega : u ≠ 2241),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2231), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2232),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2233), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2234),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2236),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2237), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2238),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2240),
    Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2241), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2232), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2233),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2234), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2235),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2236), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2237),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2238), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2239),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2240), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2233),
    Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2234), Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2235),
    Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2240), Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2232 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2234),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2236),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2237), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2238),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2233),
    Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2241), Function.update_of_ne (by omega : (2233 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2236),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2237), Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2238),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2234),
    Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2241), Function.update_of_ne (by omega : (2234 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2235), Function.update_of_ne (by omega : (2235 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2235 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2236 : ℕ) ≠ 2237),
    Function.update_of_ne (by omega : (2236 : ℕ) ≠ 2238), Function.update_of_ne (by omega : (2236 : ℕ) ≠ 2239),
    Function.update_of_ne (by omega : (2237 : ℕ) ≠ 2238), Function.update_of_ne (by omega : (2237 : ℕ) ≠ 2239),
    Function.update_of_ne (by omega : (2238 : ℕ) ≠ 2239), Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2241),
    Function.update_of_ne (by omega : (2240 : ℕ) ≠ 2242), Function.update_of_ne (by omega : (2241 : ℕ) ≠ 2242),
    Function.update_of_ne (by omega : (2242 : ℕ) ≠ 2236), Function.update_of_ne (by omega : (2242 : ℕ) ≠ 2238)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun F a b hF ha hb p1 p2 p3 p4 p5 p6 p7 => h1 F a b hF ha hb ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩,
      fun F A B hF hA hB p1 p2 p3 p4 p5 p6 p7 => h2 F A B hF hA hB ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩,
      fun γ F hγ hF p1 p2 p3 p4 p5 p6 ξ₁ ξ₂ A₁ A₂ a1 a2 a3 a4 a5 =>
        h3 γ F hγ hF ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, fun x1 x2 y1 y2 ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ => p6 x1 x2 y1 y2 b1 b2 b3 b4 b5⟩
          ξ₁ ξ₂ A₁ A₂ ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩,
      fun γ F B I hγ hF hB hI p1 p2 p3 p4 p5 p6 p7 p8 p9 z => ?_⟩
    have h4' := h4 γ F B I hγ hF hB hI ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, fun w => by
      rw [p9 w]; exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
        ⟨fun h ⟨a1, a2⟩ => h a1 a2, fun h a1 a2 => h ⟨a1, a2⟩⟩⟩ z
    rw [h4']
    exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
      ⟨fun h a1 a2 => h ⟨a1, a2⟩, fun h ⟨a1, a2⟩ => h a1 a2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨fun F a b hF ha hb ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h1 F a b hF ha hb p1 p2 p3 p4 p5 p6 p7,
      fun F A B hF hA hB ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ => h2 F A B hF hA hB p1 p2 p3 p4 p5 p6 p7⟩,
      fun γ F hγ hF ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ ξ₁ ξ₂ A₁ A₂ ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ =>
        h3 γ F hγ hF p1 p2 p3 p4 p5 (fun x1 x2 y1 y2 b1 b2 b3 b4 b5 => p6 x1 x2 y1 y2 ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩)
          ξ₁ ξ₂ A₁ A₂ a1 a2 a3 a4 a5⟩,
      fun γ F B I hγ hF hB hI ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, p9⟩ z => ?_⟩
    have h4' := h4 γ F B I hγ hF hB hI p1 p2 p3 p4 p5 p6 p7 p8 (fun w => by
      rw [p9 w]; exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
        ⟨fun h a1 a2 => h ⟨a1, a2⟩, fun h ⟨a1, a2⟩ => h a1 a2⟩) z
    rw [h4']
    exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
      ⟨fun h ⟨a1, a2⟩ => h a1 a2, fun h a1 a2 => h ⟨a1, a2⟩⟩

private lemma r_goodEmbCollF (v : ℕ → M) {h u : ℕ}
    (hh : h < 1000 ∨ 2258 ≤ h) (hu : u < 1000 ∨ 2258 ≤ u) :
    Formula.Realize (goodEmbCollF h u) v ↔ GoodEmbColl (v h) (v u) := by
  simp only [goodEmbCollF, GoodEmbColl, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem,
    r_pairIn (f := h) (a := 2250) (b := 2251) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2250) (b := 2252) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2251) (b := 2253) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2250) (b := 2253) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2251) (b := 2254) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := h) (a := 2252) (b := 2255) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isLimOrdF (η := 2250) _ (Or.inr (by omega)),
    r_isLimOrdF (η := 2251) _ (Or.inr (by omega)),
    r_isVAtF (u := 2250) (α := 2251) _ (Or.inr (by omega)) (Or.inr (by omega)),
    r_isVAtF (u := 2252) (α := 2253) _ (Or.inr (by omega)) (Or.inr (by omega)),
    r_isPartSurjF (q := 2250) (X := 2251) (β := 2252) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isPartSurjF (q := 2253) (X := 2254) (β := 2255) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isPartSurjF (q := 2257) (X := 2251) (β := 2256) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isPartSurjF (q := 2257) (X := 2254) (β := 2256) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_subset (x := 2256) (y := 2250) _ (by omega) (by omega),
    r_subset (x := 2256) (y := 2253) _ (by omega) (by omega),
    r_subset (x := 2254) (y := 2250) _ (by omega) (by omega),
    r_subset (x := 2254) (y := 2252) _ (by omega) (by omega),
    r_isUnionF (a := 2255) (x := 2254) _ (Or.inr (by omega)) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2250), Function.update_of_ne (by omega : h ≠ 2251),
    Function.update_of_ne (by omega : h ≠ 2252), Function.update_of_ne (by omega : h ≠ 2253),
    Function.update_of_ne (by omega : h ≠ 2254), Function.update_of_ne (by omega : h ≠ 2255),
    Function.update_of_ne (by omega : u ≠ 2250), Function.update_of_ne (by omega : u ≠ 2251),
    Function.update_of_ne (by omega : u ≠ 2252), Function.update_of_ne (by omega : u ≠ 2253),
    Function.update_of_ne (by omega : u ≠ 2254), Function.update_of_ne (by omega : u ≠ 2255),
    Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2251), Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2252),
    Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2253), Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2254),
    Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2255), Function.update_of_ne (by omega : (2250 : ℕ) ≠ 2256),
    Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2252), Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2253),
    Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2254), Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2255),
    Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2251 : ℕ) ≠ 2257),
    Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2253), Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2254),
    Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2255), Function.update_of_ne (by omega : (2252 : ℕ) ≠ 2256),
    Function.update_of_ne (by omega : (2253 : ℕ) ≠ 2254), Function.update_of_ne (by omega : (2253 : ℕ) ≠ 2255),
    Function.update_of_ne (by omega : (2253 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2254 : ℕ) ≠ 2255),
    Function.update_of_ne (by omega : (2254 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2254 : ℕ) ≠ 2257),
    Function.update_of_ne (by omega : (2255 : ℕ) ≠ 2256), Function.update_of_ne (by omega : (2256 : ℕ) ≠ 2257)]
  simp [and_imp, and_assoc]

private lemma r_isGoodEmbF (v : ℕ → M) {h ν ν' : ℕ}
    (hh : h < 1000 ∨ 2272 ≤ h) (hν : ν < 1000 ∨ 2272 ≤ ν) (hν' : ν' < 1000 ∨ 2272 ≤ ν') :
    Formula.Realize (isGoodEmbF h ν ν') v ↔ IsGoodEmb (v h) (v ν) (v ν') := by
  simp only [isGoodEmbF, IsGoodEmb, Formula.realize_inf, realize_ex,
    r_isOrdF (α := ν) _ (by omega), r_isOrdF (α := ν') _ (by omega),
    r_isVAtF (u := 2270) (α := ν) _ (Or.inr (by omega)) (by omega),
    r_isVAtF (u := 2271) (α := ν') _ (Or.inr (by omega)) (by omega),
    r_goodEmbBasicF (h := h) (u := 2270) (u' := 2271) _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    r_goodEmbFilterF (h := h) (u := 2270) _ (by omega) (Or.inr (by omega)),
    r_goodEmbSeqF (h := h) (u := 2270) _ (by omega) (Or.inr (by omega)),
    r_goodEmbCollF (h := h) (u := 2270) _ (by omega) (Or.inr (by omega))]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : h ≠ 2270), Function.update_of_ne (by omega : h ≠ 2271),
    Function.update_of_ne (by omega : ν ≠ 2270), Function.update_of_ne (by omega : ν ≠ 2271),
    Function.update_of_ne (by omega : ν' ≠ 2270), Function.update_of_ne (by omega : ν' ≠ 2271),
    Function.update_of_ne (by omega : (2270 : ℕ) ≠ 2271), and_assoc]

private lemma r_isGammaExtF (v : ℕ → M) {γ η : ℕ}
    (hγ : γ < 1000 ∨ 2279 ≤ γ) (hη : η < 1000 ∨ 2279 ≤ η) :
    Formula.Realize (isGammaExtF γ η) v ↔ IsGammaExt (v γ) (v η) := by
  simp only [isGammaExtF, IsGammaExt, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := η) _ (by omega), r_isOrdF (α := 2275) _ (Or.inr (by omega)),
    r_isGoodEmbF (h := 2277) (ν := 2275) (ν' := 2276) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_pairIn (f := 2277) (a := γ) (b := γ) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2277) (a := η) (b := 2278) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : γ ≠ 2275), Function.update_of_ne (by omega : γ ≠ 2276),
    Function.update_of_ne (by omega : γ ≠ 2277),
    Function.update_of_ne (by omega : η ≠ 2275), Function.update_of_ne (by omega : η ≠ 2276),
    Function.update_of_ne (by omega : η ≠ 2277), Function.update_of_ne (by omega : η ≠ 2278),
    Function.update_of_ne (by omega : (2275 : ℕ) ≠ 2276), Function.update_of_ne (by omega : (2275 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2275 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2276 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2277 : ℕ) ≠ 2278), and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun ν => ?_
  exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩

private lemma r_isExtSeqF (v : ℕ → M) {e γ θ : ℕ}
    (he : e < 1000) (hγ : γ < 1000) (hθ : θ < 1000) :
    Formula.Realize (isExtSeqF e γ θ) v ↔ IsExtSeq (v e) (v γ) (v θ) := by
  simp only [isExtSeqF, IsExtSeq, Formula.realize_inf, realize_ex, realize_all,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_not, realize_mem, realize_eq,
    r_isOrdF (α := θ) _ (Or.inl (by omega)),
    r_isSucc (s := 2280) (z := θ) _ (by omega) (by omega),
    r_isPair (z := 2281) (a := 2282) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_isOrdF (α := 2283) _ (Or.inr (by omega)),
    r_isOrdF (α := 2284) _ (Or.inr (by omega)),
    r_pairIn (f := e) (a := 2282) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := e) (a := 2282) (b := 2284) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isEmpty (x := 2285) _ (by omega),
    r_isSucc (s := 2283) (z := γ) _ (by omega) (by omega),
    r_pairIn (f := e) (a := 2285) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isSucc (s := 2286) (z := 2282) _ (by omega) (by omega),
    r_pairIn (f := e) (a := 2286) (b := 2284) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isGoodEmbF (h := 2277) (ν := 2284) (ν' := 2276) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_isGoodEmbF (h := 2277) (ν := 2287) (ν' := 2276) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_pairIn (f := 2277) (a := γ) (b := γ) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2277) (a := 2283) (b := 2278) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isLimOrdF (η := 2288) _ (Or.inr (by omega)),
    r_pairIn (f := e) (a := 2288) (b := 2283) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := e) (a := 2290) (b := 2291) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : e ≠ 2280), Function.update_of_ne (by omega : e ≠ 2281),
    Function.update_of_ne (by omega : e ≠ 2282), Function.update_of_ne (by omega : e ≠ 2283),
    Function.update_of_ne (by omega : e ≠ 2284), Function.update_of_ne (by omega : e ≠ 2285),
    Function.update_of_ne (by omega : e ≠ 2286), Function.update_of_ne (by omega : e ≠ 2288),
    Function.update_of_ne (by omega : e ≠ 2289), Function.update_of_ne (by omega : e ≠ 2290),
    Function.update_of_ne (by omega : e ≠ 2291),
    Function.update_of_ne (by omega : γ ≠ 2276), Function.update_of_ne (by omega : γ ≠ 2277),
    Function.update_of_ne (by omega : γ ≠ 2280), Function.update_of_ne (by omega : γ ≠ 2282),
    Function.update_of_ne (by omega : γ ≠ 2283), Function.update_of_ne (by omega : γ ≠ 2284),
    Function.update_of_ne (by omega : γ ≠ 2285), Function.update_of_ne (by omega : γ ≠ 2286),
    Function.update_of_ne (by omega : γ ≠ 2287),
    Function.update_of_ne (by omega : θ ≠ 2280), Function.update_of_ne (by omega : θ ≠ 2282),
    Function.update_of_ne (by omega : θ ≠ 2283), Function.update_of_ne (by omega : θ ≠ 2284),
    Function.update_of_ne (by omega : θ ≠ 2286),
    Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2281), Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2282),
    Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2283), Function.update_of_ne (by omega : (2280 : ℕ) ≠ 2288),
    Function.update_of_ne (by omega : (2281 : ℕ) ≠ 2282), Function.update_of_ne (by omega : (2281 : ℕ) ≠ 2283),
    Function.update_of_ne (by omega : (2282 : ℕ) ≠ 2283), Function.update_of_ne (by omega : (2282 : ℕ) ≠ 2284),
    Function.update_of_ne (by omega : (2282 : ℕ) ≠ 2286), Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2284),
    Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2287), Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2276),
    Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2277), Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2278),
    Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2287),
    Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2276), Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2284 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2285 : ℕ) ≠ 2283),
    Function.update_of_ne (by omega : (2286 : ℕ) ≠ 2283), Function.update_of_ne (by omega : (2286 : ℕ) ≠ 2284),
    Function.update_of_ne (by omega : (2287 : ℕ) ≠ 2276), Function.update_of_ne (by omega : (2287 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2287 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2276 : ℕ) ≠ 2277),
    Function.update_of_ne (by omega : (2277 : ℕ) ≠ 2278), Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2283),
    Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2289), Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2290),
    Function.update_of_ne (by omega : (2288 : ℕ) ≠ 2291), Function.update_of_ne (by omega : (2289 : ℕ) ≠ 2290),
    Function.update_of_ne (by omega : (2289 : ℕ) ≠ 2291), Function.update_of_ne (by omega : (2290 : ℕ) ≠ 2291),
    Function.update_of_ne (by omega : (2283 : ℕ) ≠ 2289)]
  refine and_congr_right fun _ => exists_congr fun a => ?_
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, fun ξ v₁ v₂ p1 p2 => h4 ξ v₁ v₂ ⟨p1, p2⟩,
      fun z sγ p1 p2 => h5 z sγ ⟨p1, p2⟩,
      fun ξ ξ' u w a1 a2 a3 a4 => ?_,
      fun lam u a1 a2 a3 z => by simpa [and_assoc] using h7 lam u ⟨⟨a1, a2⟩, a3⟩ z⟩
    obtain ⟨⟨⟨hwO, huv⟩, hno⟩, hmin⟩ := h6 ξ ξ' u w ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    exact ⟨hwO, huv, by simpa [and_assoc] using hno,
      fun ν h1' h2' => by simpa [and_assoc] using hmin ν ⟨h1', h2'⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun ξ v₁ v₂ ⟨p1, p2⟩ => h4 ξ v₁ v₂ p1 p2⟩,
      fun z sγ ⟨p1, p2⟩ => h5 z sγ p1 p2⟩,
      fun ξ ξ' u w ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ => ?_⟩,
      fun lam u ⟨⟨a1, a2⟩, a3⟩ z => by simpa [and_assoc] using h7 lam u a1 a2 a3 z⟩
    obtain ⟨hwO, huv, hno, hmin⟩ := h6 ξ ξ' u w a1 a2 a3 a4
    exact ⟨⟨⟨hwO, huv⟩, by simpa [and_assoc] using hno⟩,
      fun ν ⟨h1', h2'⟩ => by simpa [and_assoc] using hmin ν h1' h2'⟩

/-! #### Basic `ZF(j)` axioms and set/ordinal utilities -/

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

private lemma ax_sepJ (φ : SFormulaJ) (x : ℕ) (hx : x < 500) (hSafe : SafeJ φ)
    (A : M) (v : ℕ → M) :
    ∃ B : M, ∀ z : M, MemZ z B ↔ MemZ z A ∧ Formula.Realize φ (Function.update v x z) := by
  let a : ℕ := 500
  let b : ℕ := 501
  have hb : b ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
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
  have hb : b ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
  have ha : a ∉ φ.freeVarFinset := bandJ_not_mem hSafe (by omega) (by omega)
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
  exact realize_congr_freeVar fun n _ => realize_jTerm v n

/-- Exact replacement image `{w | ∃ u ∈ A, φ(u, w)}` for a `StepSafeJ` formula (`0` = input, `1` = output). -/
private lemma ax_repl_exactJ (φ : SFormulaJ) (hStep : StepSafeJ φ) (A : M) (v : ℕ → M)
    (hfun : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w') → w' = w) :
    ∃ B : M, ∀ w : M, MemZ w B ↔
      ∃ u : M, MemZ u A ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := by
  obtain ⟨B₀, hB₀⟩ := ax_collJ hM φ 0 1 (by omega) (by omega) (by omega)
    (bandJ_mono (by omega) hStep) A v (fun u hu => let ⟨w, hw, _⟩ := hfun u hu; ⟨w, hw⟩)
  let imgF : SFormulaJ := exJ 0 (memJ 0 100 ⊓ φ)
  have hSafeImg : SafeJ imgF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_mono (by omega) hStep))
  let vA : ℕ → M := Function.update v 100 A
  obtain ⟨B, hB⟩ := ax_sepJ hM imgF 1 (by omega) hSafeImg B₀ vA
  have himg_r : ∀ w : M, Formula.Realize imgF (Function.update vA 1 w) ↔
      ∃ u : M, MemZ u A ∧ Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := fun w => by
    simp only [imgF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun u => ?_
    have h100 : Function.update (Function.update vA 1 w) 0 u 100 = A := by simp [vA]
    rw [Function.update_self, h100]
    refine and_congr_right fun _ => realize_congr_freeVar fun r hr => ?_
    have hbr := hStep r hr
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h0 : r = 0
      · subst h0; simp [h1]
      · have hne100 : r ≠ 100 := by rcases hbr with h | h <;> omega
        simp [vA, h1, h0, hne100]
  refine ⟨B, fun w => ?_⟩
  rw [hB w, himg_r w]
  refine ⟨fun h => h.2, fun ⟨u, huA, hφ⟩ => ⟨?_, u, huA, hφ⟩⟩
  obtain ⟨w₀, hw₀B₀, hw₀φ⟩ := hB₀ u huA
  obtain ⟨w₁, _, huniq⟩ := hfun u huA
  have heq : w = w₀ := (huniq w hφ).trans (huniq w₀ hw₀φ).symm
  exact heq ▸ hw₀B₀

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

private lemma emp_uniq {e₁ e₂ : M} (h1 : IsEmpZ e₁) (h2 : IsEmpZ e₂) : e₁ = e₂ :=
  ax_ext hM e₁ e₂ fun z => ⟨fun h => absurd h (h1 z), fun h => absurd h (h2 z)⟩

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

private lemma kpair_uniq {p₁ p₂ a b : M} (h1 : IsPairZ p₁ a b) (h2 : IsPairZ p₂ a b) : p₁ = p₂ :=
  ax_ext hM p₁ p₂ fun w => (h1 w).trans (h2 w).symm

/-- Graph set `{⟨u, w⟩ | u ∈ A ∧ φ(u, w)}` for a functional `StepSafeJ` formula (`0` = input, `1` = output). -/
private lemma ax_graphJ (φ : SFormulaJ) (hStep : StepSafeJ φ) (A : M) (v : ℕ → M)
    (hfun : ∀ u : M, MemZ u A →
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧
        ∀ w' : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w') → w' = w) :
    ∃ G : M,
      (∀ p : M, MemZ p G ↔ ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w)) ∧
      (∀ u w : M, PairInZ G u w ↔ MemZ u A ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w)) := by
  let pairφ : SFormulaJ := exJ 1 (φ ⊓ incl.onBoundedFormula (isPair 101 0 1))
  have hSafeP : SafeJ pairφ :=
    bandJ_exJ (bandJ_inf (bandJ_mono (by omega) hStep)
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  have hpair_r : ∀ u p : M, Formula.Realize pairφ (Function.update (Function.update v 0 u) 101 p) ↔
      ∃ w : M, Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) ∧ IsPairZ p u w := fun u p => by
    simp only [pairφ, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isPair (z := 101) (a := 0) (b := 1) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    refine exists_congr fun w => ?_
    simp only [Function.update_self, Function.update_of_ne (by omega : (101 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 101)]
    refine and_congr_left fun _ => realize_congr_freeVar fun r hr => ?_
    have hbr := hStep r hr
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases h0 : r = 0
      · subst h0; simp [h1]
      · have hne101 : r ≠ 101 := by rcases hbr with h | h <;> omega
        simp [h1, h0, hne101]
  obtain ⟨G₀, hG₀⟩ := ax_collJ hM pairφ 0 101 (by omega) (by omega) (by omega) hSafeP A v (fun u hu => by
    obtain ⟨w, hw, _⟩ := hfun u hu
    obtain ⟨p, hp⟩ := exists_kpair hM u w
    exact ⟨p, (hpair_r u p).mpr ⟨w, hw, hp⟩⟩)
  let keepF : SFormulaJ := exJ 0 (memJ 0 100 ⊓ pairφ)
  have hSafeK : SafeJ keepF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeP)
  let vA : ℕ → M := Function.update v 100 A
  obtain ⟨G, hG⟩ := ax_sepJ hM keepF 101 (by omega) hSafeK G₀ vA
  have hkeep_r : ∀ p : M, Formula.Realize keepF (Function.update vA 101 p) ↔
      ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
        Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := fun p => by
    simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ]
    refine exists_congr fun u => ?_
    have h100 : Function.update (Function.update vA 101 p) 0 u 100 = A := by simp [vA]
    rw [Function.update_self, h100]
    have hcomm : Function.update (Function.update vA 101 p) 0 u =
        Function.update (Function.update vA 0 u) 101 p := Function.update_comm (by omega) _ _ _
    rw [hcomm]
    have hcongr : Formula.Realize pairφ (Function.update (Function.update vA 0 u) 101 p) ↔
        Formula.Realize pairφ (Function.update (Function.update v 0 u) 101 p) := by
      refine realize_congr_freeVar fun r hr => ?_
      have hne100 : r ≠ 100 := by
        obtain ⟨hr', hne1⟩ := mem_freeVarFinset_exJ hr
        rcases mem_freeVarFinset_inf hr' with h1 | h2
        · rcases hStep r h1 with h | h <;> omega
        · have h2' := mem_freeVarFinset_onBoundedFormula incl _ h2
          rcases band_isPair (B := 102) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) r h2' with h | h
          · by_contra h100; subst h100
            have h100' : (100 : ℕ) ∈ (isPair 101 0 1).freeVarFinset := h2'
            have : False := by
              -- 100 is not among 101, 0, 1
              rcases mem_freeVarFinset_all h100' with ⟨ha, _⟩
              rcases mem_freeVarFinset_iff ha with hb | hc
              · rcases mem_freeVarFinset_mem hb with h | h <;> omega
              · rcases mem_freeVarFinset_sup hc with hd | he
                · rcases mem_freeVarFinset_all hd with ⟨hf, _⟩
                  rcases mem_freeVarFinset_iff hf with hg | hh
                  · rcases mem_freeVarFinset_mem hg with h | h <;> omega
                  · rcases mem_freeVarFinset_eq hh with h | h <;> omega
                · rcases mem_freeVarFinset_all he with ⟨hf, _⟩
                  rcases mem_freeVarFinset_iff hf with hg | hh
                  · rcases mem_freeVarFinset_mem hg with h | h <;> omega
                  · rcases mem_freeVarFinset_sup hh with hi | hj
                    · rcases mem_freeVarFinset_eq hi with h | h <;> omega
                    · rcases mem_freeVarFinset_eq hj with h | h <;> omega
            exact this
          · omega
      by_cases h101 : r = 101
      · subst h101; simp
      · by_cases h0 : r = 0
        · subst h0; simp [h101]
        · simp [vA, h101, h0, hne100]
    rw [hcongr, hpair_r u p]
    constructor
    · rintro ⟨huA, w, hφ, hp⟩; exact ⟨w, huA, hp, hφ⟩
    · rintro ⟨w, huA, hp, hφ⟩; exact ⟨huA, w, hφ, hp⟩
  have hG_mem : ∀ p : M, MemZ p G ↔ ∃ u w : M, MemZ u A ∧ IsPairZ p u w ∧
      Formula.Realize φ (Function.update (Function.update v 0 u) 1 w) := fun p => by
    rw [hG p, hkeep_r p]
    refine ⟨fun h => h.2, fun ⟨u, w, huA, hp, hφ⟩ => ⟨?_, u, w, huA, hp, hφ⟩⟩
    obtain ⟨p₀, hp₀G₀, hp₀r⟩ := hG₀ u huA
    obtain ⟨w₀, hw₀φ, hp₀⟩ := (hpair_r u p₀).mp hp₀r
    obtain ⟨w₁, _, huniq⟩ := hfun u huA
    have hweq : w = w₀ := (huniq w hφ).trans (huniq w₀ hw₀φ).symm
    have hpeq : p = p₀ := kpair_uniq hM (hweq ▸ hp) hp₀
    exact hpeq ▸ hp₀G₀
  refine ⟨G, hG_mem, fun u w => ?_⟩
  constructor
  · rintro ⟨p, hp, hpG⟩
    obtain ⟨u', w', hu'A, hp', hφ⟩ := (hG_mem p).mp hpG
    obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
    exact ⟨hu'A, hφ⟩
  · rintro ⟨huA, hφ⟩
    obtain ⟨p, hp⟩ := exists_kpair hM u w
    exact ⟨p, hp, (hG_mem p).mpr ⟨u, w, huA, hp, hφ⟩⟩

/-- Cartesian product `A × B` in pure `ZF`. -/
private lemma exists_cart (A B : M) :
    ∃ P : M, ∀ p : M, MemZ p P ↔ ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
  obtain ⟨U, hU⟩ := exists_bunion hM A B
  obtain ⟨P1, hP1⟩ := ax_pow hM U
  obtain ⟨P2, hP2⟩ := ax_pow hM P1
  let prodF : SFormulaJ := exJ 20 (exJ 21 (memJ 20 1 ⊓ memJ 21 2 ⊓ incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ prodF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => A) 1 A) 2 B
  obtain ⟨P, hP⟩ := ax_sepJ hM prodF 0 (by omega) hSafe P2 env
  refine ⟨P, fun p => ?_⟩
  rw [hP p]
  have hpr : Formula.Realize prodF (Function.update env 0 p) ↔
      ∃ a b : M, MemZ a A ∧ MemZ b B ∧ IsPairZ p a b := by
    simp only [prodF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩, env]
    simp [and_assoc]
  rw [hpr]
  refine ⟨fun h => h.2, fun ⟨a, b, haA, hbB, hp⟩ => ⟨?_, a, b, haA, hbB, hp⟩⟩
  refine (hP2 p).mpr fun w hwp => (hP1 w).mpr fun z hzw => ?_
  rcases (hp w).mp hwp with hs | hd
  · rw [(hs z).mp hzw]; exact (hU a).mpr (Or.inl haA)
  · rcases (hd z).mp hzw with hza | hzb
    · rw [hza]; exact (hU a).mpr (Or.inl haA)
    · rw [hzb]; exact (hU b).mpr (Or.inr hbB)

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
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_not (bandJ_sup (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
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
      bandJ_not (bandJ_sup (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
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

private lemma ord_zero_or_succ_or_lim {ξ : M} (hξ : IsOrdZ ξ) :
    IsEmpZ ξ ∨ (∃ τ : M, IsSuccZ ξ τ) ∨ IsLimOrdZ ξ := by
  by_cases hemp : ∃ z : M, MemZ z ξ
  · by_cases hlim : ∀ τ : M, MemZ τ ξ → ∃ s : M, IsSuccZ s τ ∧ MemZ s ξ
    · exact Or.inr (Or.inr ⟨hξ, hemp, hlim⟩)
    · push Not at hlim
      obtain ⟨τ, hτξ, hno⟩ := hlim
      obtain ⟨s, hs⟩ := exists_succ hM τ
      have hs_ord : IsOrdZ s := ord_succ (ord_mem hξ hτξ) hs
      rcases ord_trichotomy hM hs_ord hξ with hlt | rfl | hgt
      · exact absurd hlt (hno s hs)
      · exact Or.inr (Or.inl ⟨τ, hs⟩)
      · rcases (hs ξ).mp hgt with hξτ | rfl
        · exact absurd hξτ (fun h => mem_asymm hM hτξ h)
        · exact absurd hτξ (mem_irrefl hM ξ)
  · push Not at hemp
    exact Or.inl hemp

private lemma ord_le_of_sub {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hsub : SubZ α β) :
    MemZ α β ∨ α = β := by
  rcases ord_trichotomy hM hα hβ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (hsub β h) (mem_irrefl hM β)

private lemma ord_succ_le_of_lt {α β s : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) (hs : IsSuccZ s α)
    (hlt : MemZ α β) : MemZ s β ∨ s = β :=
  ord_le_of_sub hM (ord_succ hα hs) hβ fun z hz => by
    rcases (hs z).mp hz with hza | rfl
    · exact hβ.1 α hlt z hza
    · exact hlt

private lemma ord_bunion {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    ∃ γ : M, IsOrdZ γ ∧ (MemZ α γ ∨ α = γ) ∧ (MemZ β γ ∨ β = γ) := by
  rcases ord_trichotomy hM hα hβ with hlt | rfl | hgt
  · exact ⟨β, hβ, Or.inl hlt, Or.inr rfl⟩
  · exact ⟨α, hα, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨α, hα, Or.inr rfl, Or.inl hgt⟩

private lemma omega_indJ {w : M} (hw : IsOmegaZ w) (φ : SFormulaJ) (x : ℕ) (hx : x < 500)
    (hSafe : SafeJ φ) (v : ℕ → M)
    (h0 : ∀ e : M, IsEmpZ e → Formula.Realize φ (Function.update v x e))
    (hstep : ∀ n s : M, MemZ n w → IsSuccZ s n →
      Formula.Realize φ (Function.update v x n) → Formula.Realize φ (Function.update v x s)) :
    ∀ n : M, MemZ n w → Formula.Realize φ (Function.update v x n) := by
  obtain ⟨B, hB⟩ := ax_sepJ hM φ x hx hSafe w v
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
    have hSafe := bandJ_of_band (band_isOrdF (B := 500) (α := 0) (Or.inl (by omega)))
    have h := omega_indJ hM hw (incl.onBoundedFormula (isOrdF 0)) 0 (by omega) hSafe (fun _ => w)
      (fun e he => by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_emp he)
      (fun n s _ hs ih => by
        have ihn : IsOrdZ n := by simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ih
        simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using ord_succ ihn hs)
    intro n hnw
    simpa [realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))] using h n hnw
  have hsub : ∀ n : M, MemZ n w → SubZ n w := by
    have hSafe := bandJ_of_band (band_subset (B := 500) (x := 0) (y := 1) (Or.inl (by omega)) (Or.inl (by omega)))
    let vw : ℕ → M := Function.update (fun _ => w) 1 w
    have h := omega_indJ hM hw (incl.onBoundedFormula (subset 0 1)) 0 (by omega) hSafe vw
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

private lemma j_sub (x y : M) : SubZ x y ↔ SubZ (jApp x) (jApp y) := by
  have h := ax_elem hM (subset 0 1) (Function.update (fun _ => y) 0 x)
  simpa [r_subset (x := 0) (y := 1) _ (by omega) (by omega), Function.comp] using h

private lemma j_emp {e : M} (he : IsEmpZ e) : IsEmpZ (jApp e) := by
  have h := (ax_elem hM (isEmpty 0) (fun _ => e)).mp
  simpa [r_isEmpty (x := 0) _ (by omega), Function.comp] using
    h (by simpa [r_isEmpty (x := 0) _ (by omega)] using he)

private lemma j_succ {s a : M} (hs : IsSuccZ s a) : IsSuccZ (jApp s) (jApp a) := by
  have h := (ax_elem hM (isSucc 0 1) (Function.update (fun _ => a) 0 s)).mp
  simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega), Function.comp] using
    h (by simpa [r_isSucc (s := 0) (z := 1) _ (by omega) (by omega)] using hs)

private lemma j_pow {p x : M} (hp : IsPowZ p x) : IsPowZ (jApp p) (jApp x) := by
  have h := (ax_elem hM (isPowerset 0 1) (Function.update (fun _ => x) 0 p)).mp
  simpa [r_isPowerset (p := 0) (x := 1) _ (by omega) ⟨by omega, by omega⟩, Function.comp] using
    h (by simpa [r_isPowerset (p := 0) (x := 1) _ (by omega) ⟨by omega, by omega⟩] using hp)

private lemma j_ord (α : M) : IsOrdZ α ↔ IsOrdZ (jApp α) := by
  have h := ax_elem hM (isOrdF 0) (fun _ => α)
  simpa [r_isOrdF (α := 0) _ (Or.inl (by omega)), Function.comp] using h

private lemma j_pairIn (f a b : M) : PairInZ f a b ↔ PairInZ (jApp f) (jApp a) (jApp b) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => b) 0 f) 1 a
  have h := ax_elem hM (pairIn 0 1 2) v
  simpa [v, r_pairIn (f := 0) (a := 1) (b := 2) _ (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, Function.comp] using h

private lemma j_fun (f A B : M) : IsFunZ f A B ↔ IsFunZ (jApp f) (jApp A) (jApp B) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => B) 0 f) 1 A
  have h := ax_elem hM (isFunF 0 1 2) v
  have h1 := r_isFunF (M := M) v (f := 0) (A := 1) (B := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have h2 := r_isFunF (M := M) (jApp ∘ v) (f := 0) (A := 1) (B := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  rw [h1, h2] at h
  simpa [v, Function.comp] using h

private lemma j_vat (u α : M) : IsVAtZ u α ↔ IsVAtZ (jApp u) (jApp α) := by
  let v : ℕ → M := Function.update (fun _ => α) 0 u
  have h := ax_elem hM (isVAtF 0 1) v
  have h1 := r_isVAtF (M := M) v (u := 0) (α := 1) (Or.inl (by omega)) (Or.inl (by omega))
  have h2 := r_isVAtF (M := M) (jApp ∘ v) (u := 0) (α := 1) (Or.inl (by omega)) (Or.inl (by omega))
  rw [h1, h2] at h
  simpa [v, Function.comp] using h

private lemma j_inj {x y : M} (h : jApp x = jApp y) : x = y := by
  have he := ax_elem hM (eq 0 1) (Function.update (fun _ => y) 0 x)
  exact he.mpr (by simpa [realize_eq, Function.comp] using h)

private lemma crit_limOrd {w κ : M} (hw : IsOmegaZ w) (hκ : IsCritPointJ κ) : IsLimOrdZ κ := by
  have hwκ : MemZ w κ := by
    have hfixes : ∀ n : M, MemZ n w → jApp n = n := by
      let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
      have hSafe : SafeJ fixF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
      have h := omega_indJ hM hw fixF 0 (by omega) hSafe (fun _ => w)
        (fun e he => by simpa [fixF, Formula.realize_equal, realize_jTerm] using emp_uniq hM (j_emp hM he) he)
        (fun n s _ hs ih => by
          have hjn : jApp n = n := by simpa [fixF, Formula.realize_equal, realize_jTerm] using ih
          have hjeq : jApp s = s := succ_uniq hM (hjn ▸ j_succ hM hs) hs
          simpa [fixF, Formula.realize_equal, realize_jTerm] using hjeq)
      intro n hnw; simpa [fixF, Formula.realize_equal, realize_jTerm] using h n hnw
    rcases ord_trichotomy hM (omega_ord hM hw) hκ.1 with hlt | rfl | hgt
    · exact hlt
    · exfalso
      apply hκ.2.1
      have h0 : jApp w = w := by
        apply ax_ext hM (jApp w) w
        intro z
        have hjind : IsIndZ (jApp w) := by
          obtain ⟨e, he, hew⟩ := hw.1.1
          refine ⟨⟨jApp e, j_emp hM he, (j_mem hM e w).mp hew⟩, fun a ha => ?_⟩
          let hstepF : SFormula := all 20 (mem 20 0 ⟹ ex 21 (isSucc 21 20 ⊓ mem 21 0))
          have hreal : Formula.Realize hstepF (fun _ => w) := by
            simp only [hstepF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
              realize_mem, r_isSucc (s := 21) (z := 20) _ (by omega) (by omega)]
            simpa using hw.1.2
          have hreal' := (ax_elem hM hstepF (fun _ => w)).mp hreal
          simp only [hstepF, realize_all, realize_ex, Formula.realize_imp, Formula.realize_inf,
            realize_mem, r_isSucc (s := 21) (z := 20) _ (by omega) (by omega)] at hreal'
          simpa using hreal' a ha
        have hsub1 : SubZ w (jApp w) := hw.2 (jApp w) hjind
        have hsub2 : SubZ (jApp w) w := by
          intro z hzw
          let hminF : SFormula := all 20 (isInductive 20 ⟹ subset 0 20)
          have hminW : Formula.Realize hminF (fun _ => w) := by
            simp only [hminF, realize_all, Formula.realize_imp,
              r_subset (x := 0) (y := 20) _ (by omega) (by omega)]
            intro u hu
            have huI : IsIndZ u := by
              simp only [isInductive, Formula.realize_inf, realize_ex, realize_all,
                Formula.realize_imp, realize_mem,
                r_isEmpty (x := 1003) _ (by omega),
                r_isSucc (s := 1005) (z := 1004) _ (by omega) (by omega)] at hu
              simpa [IsIndZ, Function.update_of_ne (by omega : (20 : ℕ) ≠ 1003),
                Function.update_of_ne (by omega : (20 : ℕ) ≠ 1004),
                Function.update_of_ne (by omega : (20 : ℕ) ≠ 1005),
                Function.update_of_ne (by omega : (1004 : ℕ) ≠ 1005)] using hu
            exact hw.2 u huI
          have hminJ := (ax_elem hM hminF (fun _ => w)).mp hminW
          simp only [hminF, realize_all, Formula.realize_imp,
            r_subset (x := 0) (y := 20) _ (by omega) (by omega)] at hminJ
          have hwI : Formula.Realize (isInductive 20) (Function.update (fun _ => jApp w) 20 w) := by
            simp only [isInductive, Formula.realize_inf, realize_ex, realize_all,
              Formula.realize_imp, realize_mem,
              r_isEmpty (x := 1003) _ (by omega),
              r_isSucc (s := 1005) (z := 1004) _ (by omega) (by omega)]
            simpa [IsIndZ, Function.update_of_ne (by omega : (20 : ℕ) ≠ 1003),
              Function.update_of_ne (by omega : (20 : ℕ) ≠ 1004),
              Function.update_of_ne (by omega : (20 : ℕ) ≠ 1005),
              Function.update_of_ne (by omega : (1004 : ℕ) ≠ 1005)] using hw.1
          exact hminJ w hwI z hzw
        exact ⟨hsub2 z, hsub1 z⟩
      exact h0
    · exact absurd (hfixes κ hgt) hκ.2.1
  refine ⟨hκ.1, ⟨w, hwκ⟩, fun τ hτκ => ?_⟩
  obtain ⟨s, hs⟩ := exists_succ hM τ
  rcases ord_succ_le_of_lt hM (ord_mem hκ.1 hτκ) hκ.1 hs hτκ with hlt | rfl
  · exact ⟨s, hs, hlt⟩
  · exact absurd (succ_uniq hM (hκ.2.2 τ hτκ ▸ j_succ hM hs) hs) hκ.2.1

/-! #### Von Neumann hierarchy `V_α` and rank-closure lemmas -/

private lemma vseq_restrict {s α β a : M} (hs : IsVSeqZ s α) (ha : IsSuccZ a α) (hβa : MemZ β a) :
    ∃ r : M, IsVSeqZ r β ∧ ∀ γ v : M, PairInZ r γ v ↔ ∃ b : M, IsSuccZ b β ∧ MemZ γ b ∧ PairInZ s γ v := by
  obtain ⟨hαOrd, a', ha', hs_p, hs_d, hs_f, hs_r⟩ := hs
  rw [succ_uniq hM ha' ha] at hs_p hs_d hs_r
  have haOrd : IsOrdZ a := ord_succ hαOrd ha
  have hβOrd : IsOrdZ β := ord_mem haOrd hβa
  obtain ⟨b, hb⟩ := exists_succ hM β
  have hbOrd : IsOrdZ b := ord_succ hβOrd hb
  have hb_sub_a : SubZ b a := fun γ hγb => by
    rcases (hb γ).mp hγb with hγβ | rfl
    · exact haOrd.1 β hβa γ hγβ
    · exact hβa
  let φ : SFormulaJ := exJ 20 (memJ 20 1 ⊓ exJ 21 (incl.onBoundedFormula (isPair 0 20 21)))
  have hSafe : SafeJ φ :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨r, hr⟩ := ax_sepJ hM φ 0 (by omega) hSafe s (Function.update (fun _ => s) 1 b)
  have hr_mem : ∀ p : M, MemZ p r ↔ MemZ p s ∧ ∃ γ : M, MemZ γ b ∧ ∃ v : M, IsPairZ p γ v := fun p => by
    rw [hr p]
    refine and_congr_right fun _ => ?_
    simp [φ, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hr_pair : ∀ γ v : M, PairInZ r γ v ↔ MemZ γ b ∧ PairInZ s γ v := fun γ v => by
    constructor
    · rintro ⟨p, hp, hpr⟩
      obtain ⟨hps, γ', hγ'b, _, hp'⟩ := (hr_mem p).mp hpr
      have hγeq : γ = γ' := (kpair_inj hM hp hp').1
      exact ⟨hγeq ▸ hγ'b, p, hp, hps⟩
    · rintro ⟨hγb, p, hp, hps⟩
      exact ⟨p, hp, (hr_mem p).mpr ⟨hps, γ, hγb, v, hp⟩⟩
  refine ⟨r, ⟨hβOrd, b, hb, ?_, ?_, ?_, ?_⟩, fun γ v => ?_⟩
  · intro p hpr; exact ((hr_mem p).mp hpr).2
  · intro γ hγb
    obtain ⟨v, hv⟩ := hs_d γ (hb_sub_a γ hγb)
    exact ⟨v, (hr_pair γ v).mpr ⟨hγb, hv⟩⟩
  · intro γ v₁ v₂ h1 h2
    exact hs_f γ v₁ v₂ ((hr_pair γ v₁).mp h1).2 ((hr_pair γ v₂).mp h2).2
  · intro γ v hγb hv z
    rw [hs_r γ v (hb_sub_a γ hγb) ((hr_pair γ v).mp hv).2 z]
    constructor
    · rintro ⟨δ, hδγ, u, hδu, hzu⟩
      exact ⟨δ, hδγ, u, (hr_pair δ u).mpr ⟨hbOrd.1 γ hγb δ hδγ, hδu⟩, hzu⟩
    · rintro ⟨δ, hδγ, u, hδu, hzu⟩
      exact ⟨δ, hδγ, u, ((hr_pair δ u).mp hδu).2, hzu⟩
  · rw [hr_pair]
    exact ⟨fun ⟨h1, h2⟩ => ⟨b, hb, h1, h2⟩, fun ⟨b', hb', h1, h2⟩ => ⟨succ_uniq hM hb' hb ▸ h1, h2⟩⟩

private lemma vseq_uniq {s₁ s₂ α : M} (h1 : IsVSeqZ s₁ α) (h2 : IsVSeqZ s₂ α) : s₁ = s₂ := by
  obtain ⟨hαOrd, a, ha, h1_p, h1_d, h1_f, h1_r⟩ := h1
  obtain ⟨_, a₂, ha₂, h2_p, h2_d, h2_f, h2_r⟩ := h2
  rw [succ_uniq hM ha₂ ha] at h2_p h2_d h2_r
  have haOrd : IsOrdZ a := ord_succ hαOrd ha
  let φ : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ φ :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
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
    refine hne (ax_ext hM v₁ v₂ fun z => ?_)
    rw [h1_r γ v₁ hγa hv₁ z, h2_r γ v₂ hγa hv₂ z]
    constructor
    · rintro ⟨δ, hδγ, u₁, hu₁, hzu⟩
      obtain ⟨u₂, hu₂⟩ := h2_d δ (haOrd.1 γ hγa δ hδγ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin δ ⟨hδγ, (hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨δ, hδγ, u₂, hu₂, hueq ▸ hzu⟩
    · rintro ⟨δ, hδγ, u₂, hu₂, hzu⟩
      obtain ⟨u₁, hu₁⟩ := h1_d δ (haOrd.1 γ hγa δ hδγ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin δ ⟨hδγ, (hD_mem δ).mpr ⟨haOrd.1 γ hγa δ hδγ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨δ, hδγ, u₁, hu₁, hueq.symm ▸ hzu⟩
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
    exact kpair_uniq hM hpv₁ hp₂ ▸ hp₂s2
  · intro hp2
    obtain ⟨γ, hγa, v₂, hpv₂⟩ := h2_p p hp2
    obtain ⟨v₁, p₁, hp₁, hp₁s1⟩ := h1_d γ hγa
    have hvEq : v₁ = v₂ := by
      by_contra hne
      exact hD_emp γ ((hD_mem γ).mpr ⟨hγa, v₁, v₂, ⟨p₁, hp₁, hp₁s1⟩, ⟨p, hpv₂, hp2⟩, hne⟩)
    subst hvEq
    exact kpair_uniq hM hpv₂ hp₁ ▸ hp₁s1

private lemma vseq_agree {s₁ s₂ α₁ α₂ γ v₁ v₂ : M}
    (h1 : IsVSeqZ s₁ α₁) (h2 : IsVSeqZ s₂ α₂) (hp1 : PairInZ s₁ γ v₁) (hp2 : PairInZ s₂ γ v₂) :
    v₁ = v₂ := by
  have ⟨_, a₁, ha₁, h1_p, _, _, _⟩ := h1
  have ⟨_, a₂, ha₂, h2_p, _, _, _⟩ := h2
  have hγa1 : MemZ γ a₁ := by
    obtain ⟨p, hp, hps⟩ := hp1
    obtain ⟨γ', hγ', _, hp'⟩ := h1_p p hps
    rwa [(kpair_inj hM hp hp').1]
  have hγa2 : MemZ γ a₂ := by
    obtain ⟨p, hp, hps⟩ := hp2
    obtain ⟨γ', hγ', _, hp'⟩ := h2_p p hps
    rwa [(kpair_inj hM hp hp').1]
  obtain ⟨r₁, hr₁, hr₁_p⟩ := vseq_restrict hM h1 ha₁ hγa1
  obtain ⟨r₂, hr₂, hr₂_p⟩ := vseq_restrict hM h2 ha₂ hγa2
  have hrEq : r₁ = r₂ := vseq_uniq hM hr₁ hr₂
  subst hrEq
  obtain ⟨b, hb⟩ := exists_succ hM γ
  have hp1' : PairInZ r₁ γ v₁ := (hr₁_p γ v₁).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hp1⟩
  have hp2' : PairInZ r₁ γ v₂ := (hr₂_p γ v₂).mpr ⟨b, hb, (hb γ).mpr (Or.inr rfl), hp2⟩
  exact hr₁.2.choose_spec.2.2.2.1 γ v₁ v₂ hp1' hp2'

private lemma vseq_ex {α : M} (hα : IsOrdZ α) : ∃ s : M, IsVSeqZ s α := by
  by_contra hno
  obtain ⟨a, ha⟩ := exists_succ hM α
  have haOrd : IsOrdZ a := ord_succ hα ha
  let badF : SFormulaJ := ∼(exJ 1 (incl.onBoundedFormula (isVSeqF 1 0)))
  have hSafeBad : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isVSeqF (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad a (fun _ => a)
  have hB_mem : ∀ γ : M, MemZ γ B ↔ MemZ γ a ∧ ¬ ∃ s : M, IsVSeqZ s γ := fun γ => by
    rw [hB γ]
    refine and_congr_right fun _ => ?_
    simp [badF, realize_exJ, realize_onBoundedFormula_formula,
      r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨γ₀, hγ₀B, hmin⟩ := ax_found hM B ⟨α, (hB_mem α).mpr ⟨(ha α).mpr (Or.inr rfl), hno⟩⟩
  obtain ⟨hγ₀a, hγ₀no⟩ := (hB_mem γ₀).mp hγ₀B
  have hγ₀Ord : IsOrdZ γ₀ := ord_mem haOrd hγ₀a
  have hprev_ex : ∀ δ : M, MemZ δ γ₀ → ∃ s : M, IsVSeqZ s δ := by
    intro δ hδγ₀
    by_contra hδno
    exact hmin δ ⟨hδγ₀, (hB_mem δ).mpr ⟨haOrd.1 γ₀ hγ₀a δ hδγ₀, hδno⟩⟩
  let vsF : SFormulaJ := incl.onBoundedFormula (isVSeqF 1 0)
  have hStepVs : StepSafeJ vsF := bandJ_of_band (band_isVSeqF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨C, hC⟩ := ax_repl_exactJ hM vsF hStepVs γ₀ (fun _ => γ₀) (fun δ hδ => by
    obtain ⟨s, hs⟩ := hprev_ex δ hδ
    refine ⟨s, ?_, fun s' hs' => ?_⟩
    · simpa [vsF, realize_onBoundedFormula_formula,
        r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))] using hs
    · have hs'' : IsVSeqZ s' δ := by
        simpa [vsF, realize_onBoundedFormula_formula,
          r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))] using hs'
      exact vseq_uniq hM hs'' hs)
  have hC_mem : ∀ s : M, MemZ s C ↔ ∃ δ : M, MemZ δ γ₀ ∧ IsVSeqZ s δ := fun s => by
    rw [hC s]
    refine exists_congr fun δ => and_congr_right fun _ => ?_
    simp [vsF, realize_onBoundedFormula_formula,
      r_isVSeqF (s := 1) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨s_prev, hs_prev⟩ := ax_union hM C
  have hs_prev_pair : ∀ δ u : M, PairInZ s_prev δ u →
      ∃ η s : M, MemZ η γ₀ ∧ IsVSeqZ s η ∧ PairInZ s δ u := by
    rintro δ u ⟨p, hp, hpsp⟩
    obtain ⟨s, hsC, hps⟩ := (hs_prev p).mp hpsp
    obtain ⟨η, hηγ₀, hsη⟩ := (hC_mem s).mp hsC
    exact ⟨η, s, hηγ₀, hsη, p, hp, hps⟩
  have hs_prev_dom : ∀ δ : M, MemZ δ γ₀ → ∃ u : M, PairInZ s_prev δ u := by
    intro δ hδγ₀
    obtain ⟨s, hs⟩ := hprev_ex δ hδγ₀
    have hsC : MemZ s C := (hC_mem s).mpr ⟨δ, hδγ₀, hs⟩
    obtain ⟨_, d, hd, _, hs_d, _, _⟩ := hs
    obtain ⟨u, p, hp, hps⟩ := hs_d δ ((hd δ).mpr (Or.inr rfl))
    exact ⟨u, p, hp, (hs_prev p).mpr ⟨s, hsC, hps⟩⟩
  have hs_prev_fun : ∀ δ u₁ u₂ : M, PairInZ s_prev δ u₁ → PairInZ s_prev δ u₂ → u₁ = u₂ := by
    intro δ u₁ u₂ h1 h2
    obtain ⟨_, s₁, _, hs₁, hp₁⟩ := hs_prev_pair δ u₁ h1
    obtain ⟨_, s₂, _, hs₂, hp₂⟩ := hs_prev_pair δ u₂ h2
    exact vseq_agree hM hs₁ hs₂ hp₁ hp₂
  have hs_prev_mem : ∀ p : M, MemZ p s_prev → ∃ δ : M, MemZ δ γ₀ ∧ ∃ u : M, IsPairZ p δ u := by
    intro p hpsp
    obtain ⟨s, hsC, hps⟩ := (hs_prev p).mp hpsp
    obtain ⟨η, hηγ₀, _, d, hd, hs_p, _, _, _⟩ := (hC_mem s).mp hsC
    obtain ⟨δ, hδd, u, hp⟩ := hs_p p hps
    have hδγ₀ : MemZ δ γ₀ := by
      rcases (hd δ).mp hδd with hδη | rfl
      · exact hγ₀Ord.1 η hηγ₀ δ hδη
      · exact hηγ₀
    exact ⟨δ, hδγ₀, u, hp⟩
  let powF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (isPowerset 1 20))
  have hStepPow : StepSafeJ powF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isPowerset (Or.inl (by omega)) (Or.inl (by omega)))))
  let vPow : ℕ → M := Function.update (fun _ => s_prev) 2 s_prev
  have hpow_r : ∀ δ p : M, Formula.Realize powF (Function.update (Function.update vPow 0 δ) 1 p) ↔
      ∃ u : M, PairInZ s_prev δ u ∧ IsPowZ p u := fun δ p => by
    simp only [powF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isPowerset (p := 1) (x := 20) _ (by omega) ⟨by omega, by omega⟩, vPow]
    simp
  obtain ⟨P, hP⟩ := ax_repl_exactJ hM powF hStepPow γ₀ vPow (fun δ hδ => by
    obtain ⟨u, hu⟩ := hs_prev_dom δ hδ
    obtain ⟨p, hp⟩ := ax_pow hM u
    refine ⟨p, (hpow_r δ p).mpr ⟨u, hu, hp⟩, fun p' hp' => ?_⟩
    obtain ⟨u', hu', hp'u⟩ := (hpow_r δ p').mp hp'
    rw [hs_prev_fun δ u' u hu' hu] at hp'u
    exact ax_ext hM p' p fun z => (hp'u z).trans (hp z).symm)
  obtain ⟨V0, hV0⟩ := ax_union hM P
  have hV0_mem : ∀ z : M, MemZ z V0 ↔ ∃ δ : M, MemZ δ γ₀ ∧ ∃ u : M, PairInZ s_prev δ u ∧ SubZ z u := fun z => by
    rw [hV0 z]
    constructor
    · rintro ⟨p, hpP, hzp⟩
      obtain ⟨δ, hδγ₀, hpr⟩ := (hP p).mp hpP
      obtain ⟨u, hδu, hpu⟩ := (hpow_r δ p).mp hpr
      exact ⟨δ, hδγ₀, u, hδu, (hpu z).mp hzp⟩
    · rintro ⟨δ, hδγ₀, u, hδu, hzu⟩
      obtain ⟨p, hp⟩ := ax_pow hM u
      exact ⟨p, (hP p).mpr ⟨δ, hδγ₀, (hpow_r δ p).mpr ⟨u, hδu, hp⟩⟩, (hp z).mpr hzu⟩
  obtain ⟨a₀, ha₀⟩ := exists_succ hM γ₀
  obtain ⟨q0, hq0⟩ := exists_kpair hM γ₀ V0
  obtain ⟨sq0, hsq0⟩ := exists_sing hM q0
  obtain ⟨s_new, hs_new⟩ := exists_bunion hM s_prev sq0
  have hs_new_pair : ∀ γ v : M, PairInZ s_new γ v ↔ PairInZ s_prev γ v ∨ (γ = γ₀ ∧ v = V0) := fun γ v => by
    constructor
    · rintro ⟨q, hq, hqs⟩
      rcases (hs_new q).mp hqs with hqp | hqs0
      · exact Or.inl ⟨q, hq, hqp⟩
      · rw [(hsq0 q).mp hqs0] at hq; exact Or.inr (kpair_inj hM hq hq0)
    · rintro (⟨q, hq, hqp⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, (hs_new q).mpr (Or.inl hqp)⟩
      · exact ⟨q0, hq0, (hs_new q0).mpr (Or.inr ((hsq0 q0).mpr rfl))⟩
  have hγ₀_not_prev : ∀ v : M, ¬ PairInZ s_prev γ₀ v := by
    rintro v ⟨q, hq, hqp⟩
    obtain ⟨δ, hδγ₀, _, hqu⟩ := hs_prev_mem q hqp
    exact mem_irrefl hM γ₀ ((kpair_inj hM hq hqu).1 ▸ hδγ₀)
  apply hγ₀no
  refine ⟨s_new, hγ₀Ord, a₀, ha₀, ?_, ?_, ?_, ?_⟩
  · intro q hqs
    rcases (hs_new q).mp hqs with hqp | hqs0
    · obtain ⟨δ, hδγ₀, u, hqu⟩ := hs_prev_mem q hqp
      exact ⟨δ, (ha₀ δ).mpr (Or.inl hδγ₀), u, hqu⟩
    · rw [(hsq0 q).mp hqs0]
      exact ⟨γ₀, (ha₀ γ₀).mpr (Or.inr rfl), V0, hq0⟩
  · intro γ hγa₀
    rcases (ha₀ γ).mp hγa₀ with hγγ₀ | hγeq
    · obtain ⟨u, hu⟩ := hs_prev_dom γ hγγ₀
      exact ⟨u, (hs_new_pair γ u).mpr (Or.inl hu)⟩
    · exact ⟨V0, (hs_new_pair γ V0).mpr (Or.inr ⟨hγeq, rfl⟩)⟩
  · intro γ v₁ v₂ h1 h2
    rcases (hs_new_pair γ v₁).mp h1 with h1p | ⟨hγeq, hv1⟩
    · rcases (hs_new_pair γ v₂).mp h2 with h2p | ⟨hγeq2, _⟩
      · exact hs_prev_fun γ v₁ v₂ h1p h2p
      · rw [hγeq2] at h1p; exact absurd h1p (hγ₀_not_prev v₁)
    · rw [hγeq] at h2
      rcases (hs_new_pair γ₀ v₂).mp h2 with h2p | ⟨_, hv2⟩
      · exact absurd h2p (hγ₀_not_prev v₂)
      · exact hv1.trans hv2.symm
  · intro γ v hγa₀ hγv z
    rcases (ha₀ γ).mp hγa₀ with hγγ₀ | hγeq
    · have hγne : γ ≠ γ₀ := fun h => mem_irrefl hM γ₀ (h ▸ hγγ₀)
      have hγvp : PairInZ s_prev γ v := by
        rcases (hs_new_pair γ v).mp hγv with h | ⟨h, _⟩
        · exact h
        · exact absurd h hγne
      obtain ⟨η, sη, hηγ₀, hsη, hγvs⟩ := hs_prev_pair γ v hγvp
      have ⟨_, dη, hdη, hsη_p, hsη_d, _, hsη_r⟩ := hsη
      have hγdη : MemZ γ dη := by
        obtain ⟨q, hq, hqs⟩ := hγvs
        obtain ⟨γ', hγ', _, hq'⟩ := hsη_p q hqs
        rwa [(kpair_inj hM hq hq').1]
      rw [hsη_r γ v hγdη hγvs z]
      constructor
      · rintro ⟨δ, hδγ, u, hδu, hzu⟩
        have hδγ₀ : MemZ δ γ₀ := hγ₀Ord.1 γ hγγ₀ δ hδγ
        obtain ⟨u', hδu'⟩ := hs_prev_dom δ hδγ₀
        obtain ⟨_, sη', _, hsη', hδu's⟩ := hs_prev_pair δ u' hδu'
        have huEq : u' = u := vseq_agree hM hsη' hsη hδu's hδu
        exact ⟨δ, hδγ, u', (hs_new_pair δ u').mpr (Or.inl hδu'), huEq ▸ hzu⟩
      · rintro ⟨δ, hδγ, u, hδu, hzu⟩
        have hδγ₀ : MemZ δ γ₀ := hγ₀Ord.1 γ hγγ₀ δ hδγ
        have hδne : δ ≠ γ₀ := fun h => mem_irrefl hM γ₀ (h ▸ hδγ₀)
        have hδup : PairInZ s_prev δ u := by
          rcases (hs_new_pair δ u).mp hδu with h | ⟨h, _⟩
          · exact h
          · exact absurd h hδne
        obtain ⟨_, sη', _, hsη', hδus'⟩ := hs_prev_pair δ u hδup
        have hdηOrd : IsOrdZ dη := ord_succ (ord_mem hγ₀Ord hηγ₀) hdη
        obtain ⟨u', hδu'⟩ := hsη_d δ (hdηOrd.1 γ hγdη δ hδγ)
        have huEq : u' = u := vseq_agree hM hsη hsη' hδu' hδus'
        exact ⟨δ, hδγ, u', hδu', huEq ▸ hzu⟩
    · rw [hγeq] at hγv
      have hvEq : v = V0 := by
        rcases (hs_new_pair γ₀ v).mp hγv with h | ⟨_, rfl⟩
        · exact absurd h (hγ₀_not_prev v)
        · rfl
      subst hvEq
      rw [hγeq, hV0_mem z]
      constructor
      · rintro ⟨δ, hδγ₀, u, hδu, hzu⟩
        exact ⟨δ, hδγ₀, u, (hs_new_pair δ u).mpr (Or.inl hδu), hzu⟩
      · rintro ⟨δ, hδγ₀, u, hδu, hzu⟩
        have hδne : δ ≠ γ₀ := fun h => mem_irrefl hM γ₀ (h ▸ hδγ₀)
        rcases (hs_new_pair δ u).mp hδu with h | ⟨h, _⟩
        · exact ⟨δ, hδγ₀, u, h, hzu⟩
        · exact absurd h hδne

private lemma vat_ex {α : M} (hα : IsOrdZ α) : ∃ v : M, IsVAtZ v α := by
  obtain ⟨s, hs⟩ := vseq_ex hM hα
  have ⟨_, a, ha, _, hs_d, _, _⟩ := hs
  obtain ⟨v, hv⟩ := hs_d α ((ha α).mpr (Or.inr rfl))
  exact ⟨v, hα, s, hs, hv⟩

private lemma vat_uniq {v₁ v₂ α : M} (h1 : IsVAtZ v₁ α) (h2 : IsVAtZ v₂ α) : v₁ = v₂ := by
  obtain ⟨_, s₁, hs₁, hp₁⟩ := h1
  obtain ⟨_, s₂, hs₂, hp₂⟩ := h2
  exact vseq_agree hM hs₁ hs₂ hp₁ hp₂

private lemma vat_mem_iff {v α z : M} (hv : IsVAtZ v α) :
    MemZ z v ↔ ∃ δ : M, MemZ δ α ∧ ∃ u : M, IsVAtZ u δ ∧ SubZ z u := by
  obtain ⟨hαOrd, s, hs, hps⟩ := hv
  have ⟨_, a, ha, _, hs_d, _, hs_r⟩ := hs
  rw [hs_r α v ((ha α).mpr (Or.inr rfl)) hps z]
  constructor
  · rintro ⟨δ, hδα, u, hδu, hzu⟩
    obtain ⟨r, hr, hr_p⟩ := vseq_restrict hM hs ha ((ha δ).mpr (Or.inl hδα))
    obtain ⟨b, hb⟩ := exists_succ hM δ
    exact ⟨δ, hδα, u, ⟨ord_mem hαOrd hδα, r, hr, (hr_p δ u).mpr ⟨b, hb, (hb δ).mpr (Or.inr rfl), hδu⟩⟩, hzu⟩
  · rintro ⟨δ, hδα, u, ⟨_, r, hr, hru⟩, hzu⟩
    obtain ⟨u', hδu'⟩ := hs_d δ ((ha δ).mpr (Or.inl hδα))
    exact ⟨δ, hδα, u', hδu', vseq_agree hM hs hr hδu' hru ▸ hzu⟩

private lemma vat_mono {α β u v : M} (_hα : IsOrdZ α) (hβ : IsOrdZ β)
    (hle : MemZ α β ∨ α = β) (hu : IsVAtZ u α) (hv : IsVAtZ v β) : SubZ u v := by
  rcases hle with hlt | rfl
  · intro z hzu
    obtain ⟨δ, hδα, w, hw, hzw⟩ := (vat_mem_iff hM hu).mp hzu
    exact (vat_mem_iff hM hv).mpr ⟨δ, hβ.1 α hlt δ hδα, w, hw, hzw⟩
  · rw [vat_uniq hM hu hv]; exact fun _ h => h

private lemma vat_sub_mem_succ {α s u v z : M} (_hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) (hzu : SubZ z u) : MemZ z v :=
  (vat_mem_iff hM hv).mpr ⟨α, (hs α).mpr (Or.inr rfl), u, hu, hzu⟩

private lemma vat_trans {α u : M} (hu : IsVAtZ u α) : IsTransZ u := by
  intro x hxu z hzx
  obtain ⟨δ, hδα, w, hw, hxw⟩ := (vat_mem_iff hM hu).mp hxu
  have hzw : MemZ z w := hxw z hzx
  obtain ⟨δ', hδ'δ, w', hw', hzw'⟩ := (vat_mem_iff hM hw).mp hzw
  exact (vat_mem_iff hM hu).mpr ⟨δ', hu.1.1 δ hδα δ' hδ'δ, w', hw', hzw'⟩

private lemma ord_sub_vat {α u : M} (hu : IsVAtZ u α) : SubZ α u := by
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  have hsαOrd : IsOrdZ sα := ord_succ hu.1 hsα
  let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isVAtF 20 0) ⊓ ∼(incl.onBoundedFormula (subset 0 20)))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_isVAtF (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_not (bandJ_of_band (band_subset (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe sα (fun _ => sα)
  have hB_mem : ∀ β : M, MemZ β B ↔ MemZ β sα ∧ ∃ v : M, IsVAtZ v β ∧ ¬ SubZ β v := fun β => by
    rw [hB β]
    refine and_congr_right fun _ => ?_
    simp [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_onBoundedFormula_formula,
      r_isVAtF (u := 20) (α := 0) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_subset (x := 0) (y := 20) _ (by omega) (by omega)]
  by_contra hno
  obtain ⟨γ, hγB, hmin⟩ := ax_found hM B ⟨α, (hB_mem α).mpr ⟨(hsα α).mpr (Or.inr rfl), u, hu, hno⟩⟩
  obtain ⟨hγsα, v, hv, hvno⟩ := (hB_mem γ).mp hγB
  apply hvno
  intro δ hδγ
  have hδOrd : IsOrdZ δ := ord_mem hv.1 hδγ
  obtain ⟨w, hw⟩ := vat_ex hM hδOrd
  have hδw : SubZ δ w := by
    by_contra hδno
    exact hmin δ ⟨hδγ, (hB_mem δ).mpr ⟨hsαOrd.1 γ hγsα δ hδγ, w, hw, hδno⟩⟩
  exact (vat_mem_iff hM hv).mpr ⟨δ, hδγ, w, hw, hδw⟩

private lemma vat_step {α s u v : M} (hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) : ∀ z : M, MemZ z v ↔ SubZ z u := by
  intro z
  rw [vat_mem_iff hM hv]
  constructor
  · rintro ⟨δ, hδs, w, hw, hzw⟩
    have hle : MemZ δ α ∨ δ = α := (hs δ).mp hδs
    exact fun x hxz => vat_mono hM (ord_mem (ord_succ hα hs) hδs) hα hle hw hu x (hzw x hxz)
  · intro hzu
    exact ⟨α, (hs α).mpr (Or.inr rfl), u, hu, hzu⟩

private lemma vat_bunion_mem {α s u v x y : M} (hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) (hx : MemZ x u) (hy : MemZ y u) {d : M} (hd : IsDblZ d x y) :
    MemZ d v :=
  (vat_step hM hα hs hu hv d).mpr fun z hzd => by rcases (hd z).mp hzd with rfl | rfl <;> assumption

private lemma vat_sing_mem {α s u v x : M} (hα : IsOrdZ α) (hs : IsSuccZ s α)
    (hu : IsVAtZ u α) (hv : IsVAtZ v s) (hx : MemZ x u) {sg : M} (hsg : IsSingZ sg x) :
    MemZ sg v :=
  (vat_step hM hα hs hu hv sg).mpr fun z hzs => (hsg z).mp hzs ▸ hx

private lemma vat_kpair_mem {α s1 s2 u v1 v2 x y : M} (hα : IsOrdZ α) (hs1 : IsSuccZ s1 α)
    (hs2 : IsSuccZ s2 s1) (hu : IsVAtZ u α) (hv1 : IsVAtZ v1 s1) (hv2 : IsVAtZ v2 s2)
    (hx : MemZ x u) (hy : MemZ y u) {p : M} (hp : IsPairZ p x y) : MemZ p v2 := by
  refine (vat_step hM (ord_succ hα hs1) hs2 hv1 hv2 p).mpr fun w hwp => ?_
  rcases (hp w).mp hwp with hsg | hdbl
  · exact vat_sing_mem hM hα hs1 hu hv1 hx hsg
  · exact vat_bunion_mem hM hα hs1 hu hv1 hx hy hdbl


private lemma omega_recJ {w : M} (hw : IsOmegaZ w) (stepF : SFormulaJ) (hStepSafe : StepSafeJ stepF)
    (step : M → M)
    (hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = step y₁)
    (a₀ : M) :
    ∃ f : M,
      (∀ n : M, MemZ n w → ∃ y : M, PairInZ f n y) ∧
      (∀ n y₁ y₂ : M, MemZ n w → PairInZ f n y₁ → PairInZ f n y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ f e a₀) ∧
      (∀ n s y₁ y₂ : M, MemZ n w → IsSuccZ s n → PairInZ f n y₁ → PairInZ f s y₂ → y₂ = step y₁) := by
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
          stepF)))))
  have hStepApprox : StepSafeJ approxF :=
    bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_exJ (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))
      (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
      (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
      (bandJ_allJ (bandJ_imp (bandJ_of_band (band_isEmpty (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
      (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        hStepSafe))))))
  let va : ℕ → M := Function.update (fun _ => a₀) 2 a₀
  let IsApprox (n g : M) : Prop :=
    ∃ s : M, IsSuccZ s n ∧
      (∀ p : M, MemZ p g → ∃ i : M, MemZ i s ∧ ∃ y : M, IsPairZ p i y) ∧
      (∀ i : M, MemZ i s → ∃ y : M, PairInZ g i y) ∧
      (∀ i y₁ y₂ : M, PairInZ g i y₁ → PairInZ g i y₂ → y₁ = y₂) ∧
      (∀ e : M, IsEmpZ e → PairInZ g e a₀) ∧
      (∀ i i' y₁ y₂ : M, MemZ i n → IsSuccZ i' i → PairInZ g i y₁ → PairInZ g i' y₂ → y₂ = step y₁)
  have happrox : ∀ n g : M, Formula.Realize approxF (Function.update (Function.update va 0 n) 1 g) ↔
      IsApprox n g := by
    intro n g
    simp only [approxF, IsApprox, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_imp,
      realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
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
    refine exists_congr fun s => ?_
    have hst : ∀ (i i' y₁ y₂ : M),
        Formula.Realize stepF
          (Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update va 0 n) 1 g) 20 s) 22 i) 26 i') 23 y₁) 24 y₂) ↔
        y₂ = step y₁ := fun _ _ y₁ y₂ => hstep_r _ y₁ y₂
    simp only [hst, va, Function.update_self,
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
      bandJ_allJ (bandJ_allJ (bandJ_imp
        (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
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
    refine (hag i).mp (omega_indJ hM hw agF 0 (by omega) hSafeAg vag ?_ ?_ i hiw) y₁ y₂ p1 p2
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
      rw [hst1 k s z₁ y₁ hkn hs hz₁ ⟨p1', hp1', h1⟩, hst2 k s z₂ y₂ hkm hs hz₂ ⟨p2', hp2', h2⟩, hz]
  have huniq : ∀ n g₁ g₂ : M, MemZ n w → IsApprox n g₁ → IsApprox n g₂ → g₁ = g₂ := by
    intro n g₁ g₂ hnw hg₁ hg₂
    have ⟨s₁, hs₁, hdom1, htot1, _, _, _⟩ := hg₁
    have ⟨s₂, hs₂, hdom2, htot2, _, _, _⟩ := hg₂
    have hsEq : s₁ = s₂ := succ_uniq hM hs₁ hs₂
    subst hsEq
    have hsw : SubZ s₁ w := fun i hi => by
      rcases (hs₁ i).mp hi with h | rfl
      · exact (omega_ord hM hw).1 n hnw i h
      · exact hnw
    apply ax_ext hM g₁ g₂
    intro p
    constructor
    · intro hp1
      obtain ⟨i, his, y₁, hp⟩ := hdom1 p hp1
      obtain ⟨y₂, p₂, hp₂, hp₂g2⟩ := htot2 i his
      have hy : y₁ = y₂ := hagree n n g₁ g₂ hnw hnw hg₁ hg₂ i y₁ y₂ (hsw i his) ⟨p, hp, hp1⟩ ⟨p₂, hp₂, hp₂g2⟩
      subst hy
      exact kpair_uniq hM hp hp₂ ▸ hp₂g2
    · intro hp2
      obtain ⟨i, his, y₂, hp⟩ := hdom2 p hp2
      obtain ⟨y₁, p₁, hp₁, hp₁g1⟩ := htot1 i his
      have hy : y₁ = y₂ := hagree n n g₁ g₂ hnw hnw hg₁ hg₂ i y₁ y₂ (hsw i his) ⟨p₁, hp₁, hp₁g1⟩ ⟨p, hp, hp2⟩
      subst hy
      exact kpair_uniq hM hp hp₁ ▸ hp₁g1
  have hex : ∀ n : M, MemZ n w → ∃ g : M, IsApprox n g := by
    let exF : SFormulaJ := exJ 1 approxF
    have hSafeEx : SafeJ exF := bandJ_exJ (bandJ_mono (by omega) hStepApprox)
    have hexF : ∀ n : M, Formula.Realize exF (Function.update va 0 n) ↔ ∃ g : M, IsApprox n g := fun n => by
      simp only [exF, realize_exJ]; exact exists_congr fun g => happrox n g
    intro n hnw
    refine (hexF n).mp (omega_indJ hM hw exF 0 (by omega) hSafeEx va ?_ ?_ n hnw)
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
        rw [emp_uniq hM he' he]
        exact ⟨p0, hp0, (hg p0).mpr rfl⟩
      · intro i _ _ _ hie; exact absurd hie (he i)
    · intro n s hnw hs ih
      obtain ⟨g, sn, hsn, hdom, htot, huniqG, hemp, hst⟩ := (hexF n).mp ih
      have hss_eq : s = sn := succ_uniq hM hs hsn
      subst hss_eq
      obtain ⟨yn, hyn⟩ := htot n ((hsn n).mpr (Or.inr rfl))
      obtain ⟨p_new, hp_new⟩ := exists_kpair hM s (step yn)
      obtain ⟨sp, hsp⟩ := exists_sing hM p_new
      obtain ⟨g', hg'⟩ := exists_bunion hM g sp
      obtain ⟨ss, hss⟩ := exists_succ hM s
      have hne_s : ∀ i : M, MemZ i s → i ≠ s := fun i his h => mem_irrefl hM s (h ▸ his)
      refine (hexF s).mpr ⟨g', ss, hss, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hpsp
        · obtain ⟨i, his, y, hp⟩ := hdom p hpg
          exact ⟨i, (hss i).mpr (Or.inl his), y, hp⟩
        · rw [(hsp p).mp hpsp]; exact ⟨s, (hss s).mpr (Or.inr rfl), step yn, hp_new⟩
      · intro i hiss
        rcases (hss i).mp hiss with his | rfl
        · obtain ⟨y, p, hp, hpg⟩ := htot i his
          exact ⟨y, p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨step yn, p_new, hp_new, (hg' p_new).mpr (Or.inr ((hsp p_new).mpr rfl))⟩
      · intro i y₁ y₂ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
        rcases (hg' p1).mp h1 with h1g | h1s <;> rcases (hg' p2).mp h2 with h2g | h2s
        · exact huniqG i y₁ y₂ ⟨p1, hp1, h1g⟩ ⟨p2, hp2, h2g⟩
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
          have hi'_eq_s : i' = s := succ_uniq hM hii' hsn
          rw [hi'_eq_s] at hp2
          have hy1 : y₁ = yn := huniqG n y₁ yn ⟨p1, hp1, h1g⟩ hyn
          have hy2 : y₂ = step yn := by
            rcases (hg' p2).mp h2 with h2g | h2s
            · obtain ⟨i2, hi2s, _, hp2'⟩ := hdom p2 h2g
              exact absurd (kpair_inj hM hp2 hp2').1.symm (hne_s i2 hi2s)
            · rw [(hsp p2).mp h2s] at hp2
              exact (kpair_inj hM hp2 hp_new).2
          rw [hy1, hy2]
  obtain ⟨C, hC⟩ := ax_repl_exactJ hM approxF hStepApprox w va (fun n hnw => by
    obtain ⟨g, hg⟩ := hex n hnw
    exact ⟨g, (happrox n g).mpr hg, fun g' hg' => huniq n g' g hnw ((happrox n g').mp hg') hg⟩)
  obtain ⟨f, hf⟩ := ax_union hM C
  have hf_pair : ∀ n y : M, PairInZ f n y ↔ ∃ m g : M, MemZ m w ∧ IsApprox m g ∧ PairInZ g n y := by
    intro n y
    constructor
    · rintro ⟨p, hp, hpf⟩
      obtain ⟨g, hgC, hpg⟩ := (hf p).mp hpf
      obtain ⟨m, hmw, hmg⟩ := (hC g).mp hgC
      exact ⟨m, g, hmw, (happrox m g).mp hmg, p, hp, hpg⟩
    · rintro ⟨m, g, hmw, hmg, p, hp, hpg⟩
      exact ⟨p, hp, (hf p).mpr ⟨g, (hC g).mpr ⟨m, hmw, (happrox m g).mpr hmg⟩, hpg⟩⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n hnw
    obtain ⟨g, hg⟩ := hex n hnw
    obtain ⟨y, hy⟩ := hg.choose_spec.2.2.1 n (hg.choose_spec.1 n |>.mpr (Or.inr rfl))
    exact ⟨y, (hf_pair n y).mpr ⟨n, g, hnw, hg, hy⟩⟩
  · intro n y₁ y₂ hnw h1 h2
    obtain ⟨m₁, g₁, hm₁, hg₁, hp₁⟩ := (hf_pair n y₁).mp h1
    obtain ⟨m₂, g₂, hm₂, hg₂, hp₂⟩ := (hf_pair n y₂).mp h2
    exact hagree m₁ m₂ g₁ g₂ hm₁ hm₂ hg₁ hg₂ n y₁ y₂ hnw hp₁ hp₂
  · intro e he
    obtain ⟨e₀, he₀, he₀w⟩ := hw.1.1
    rw [emp_uniq hM he he₀]
    obtain ⟨g, hg⟩ := hex e₀ he₀w
    exact (hf_pair e₀ a₀).mpr ⟨e₀, g, he₀w, hg, hg.choose_spec.2.2.2.2.1 e₀ he₀⟩
  · intro n s y₁ y₂ hnw hs h1 h2
    obtain ⟨s', hs', hs'w⟩ := hw.1.2 n hnw
    have hss' : s = s' := succ_uniq hM hs hs'
    subst hss'
    obtain ⟨g, hg⟩ := hex s hs'w
    have ⟨ss, hss, _, htot, _, _, hst⟩ := hg
    have hns : MemZ n s := (hs n).mpr (Or.inr rfl)
    obtain ⟨z₁, hz₁⟩ := htot n ((hss n).mpr (Or.inl hns))
    obtain ⟨z₂, hz₂⟩ := htot s ((hss s).mpr (Or.inr rfl))
    obtain ⟨m₁, g₁, hm₁, hg₁, hp₁⟩ := (hf_pair n y₁).mp h1
    obtain ⟨m₂, g₂, hm₂, hg₂, hp₂⟩ := (hf_pair s y₂).mp h2
    have hy1 : y₁ = z₁ := hagree m₁ s g₁ g hm₁ hs'w hg₁ hg n y₁ z₁ hnw hp₁ hz₁
    have hy2 : y₂ = z₂ := hagree m₂ s g₂ g hm₂ hs'w hg₂ hg s y₂ z₂ hs'w hp₂ hz₂
    rw [hy1, hy2]
    exact hst n s z₁ z₂ hns hs hz₁ hz₂

/-! ### Part 4: `IsGoodEmb` for `j ↾ V_ν`, `IsExtSeq` transfinite recursion, and Lemma 2.4 -/

private lemma exists_emp (a : M) : ∃ e : M, IsEmpZ e := by
  let falseF : SFormulaJ := ∼(eqJ 0 0)
  have hSafe : SafeJ falseF := bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨e, he⟩ := ax_sepJ hM falseF 0 (by omega) hSafe a (fun _ => a)
  exact ⟨e, fun z hz => by simpa [falseF, realize_eqJ] using ((he z).mp hz).2⟩

private lemma j_limOrd (η : M) : IsLimOrdZ η ↔ IsLimOrdZ (jApp η) := by
  have h := ax_elem hM (isLimOrdF 0) (fun _ => η)
  have h1 := r_isLimOrdF (M := M) (fun _ => η) (η := 0) (Or.inl (by omega))
  have h2 := r_isLimOrdF (M := M) (jApp ∘ fun _ => η) (η := 0) (Or.inl (by omega))
  rw [h1, h2] at h
  simpa [Function.comp] using h

/-- Restricting the Reinhardt embedding `j` to `V_ν` yields a set-sized `IsGoodEmb h ν (j(ν))`. -/
private lemma j_restrict_goodEmb {ν u : M} (hu : IsVAtZ u ν) :
    ∃ h : M, IsGoodEmb h ν (jApp ν) ∧ ∀ x y : M, PairInZ h x y ↔ MemZ x u ∧ y = jApp x := by
  let jgF : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
  have hStepJ : StepSafeJ jgF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨h, _, hh_p⟩ := ax_graphJ hM jgF hStepJ u (fun _ => u) (fun x _ =>
    ⟨jApp x, by simp [jgF, Formula.realize_equal, realize_jTerm],
      fun y hy => (by simpa [jgF, Formula.realize_equal, realize_jTerm] using hy : jApp x = y).symm⟩)
  have hpair : ∀ x y : M, PairInZ h x y ↔ MemZ x u ∧ y = jApp x := fun x y => by
    rw [hh_p x y]
    refine and_congr_right fun _ => ?_
    simp [jgF, Formula.realize_equal, realize_jTerm, eq_comm]
  have hu' : IsVAtZ (jApp u) (jApp ν) := (j_vat hM u ν).mp hu
  have hν' : IsOrdZ (jApp ν) := (j_ord hM ν).mp hu.1
  have hBasic : GoodEmbBasic h u (jApp u) := by
    refine ⟨⟨fun x hx => ⟨jApp x, (j_mem hM x u).mp hx, (hpair x (jApp x)).mpr ⟨hx, rfl⟩⟩,
        fun x y₁ y₂ _ h1 h2 => ((hpair x y₁).mp h1).2.trans ((hpair x y₂).mp h2).2.symm⟩,
      fun x y hx hy _ _ h1 h2 => by
        rw [((hpair x hx).mp h1).2, ((hpair y hy).mp h2).2]; exact j_mem hM x y,
      fun x y z _ _ h1 h2 => j_inj hM (((hpair x z).mp h1).2.symm.trans ((hpair y z).mp h2).2),
      fun x hx _ h1 hxO => ((hpair x hx).mp h1).2 ▸ (j_ord hM x).mp hxO,
      fun x y hx hy _ _ h1 h2 hsub => by
        rw [((hpair x hx).mp h1).2, ((hpair y hy).mp h2).2]; exact (j_sub hM x y).mp hsub,
      fun x hx _ h1 hxe => ((hpair x hx).mp h1).2 ▸ j_emp hM hxe,
      fun x p hx hp _ _ h1 h2 hpow => by
        rw [((hpair x hx).mp h1).2, ((hpair p hp).mp h2).2]; exact j_pow hM hpow⟩
  have hFilter : GoodEmbFilter h u := by
    refine ⟨fun a b c ha hb hc _ _ _ h1 h2 h3 hinter => ?_,
      fun Y x A hY hx hA _ _ _ h1 h2 h3 hfine => ?_⟩
    · rw [((hpair a ha).mp h1).2, ((hpair b hb).mp h2).2, ((hpair c hc).mp h3).2]
      let interF : SFormula := all 20 (mem 20 2 ⇔ (mem 20 0 ⊓ mem 20 1))
      let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => a) 0 a) 1 b) 2 c
      have hr : Formula.Realize interF env := by
        simp only [interF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, env]
        simpa using hinter
      have hr' := (ax_elem hM interF env).mp hr
      simp only [interF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem] at hr'
      simpa [env, Function.comp_apply] using hr'
    · rw [((hpair Y hY).mp h1).2, ((hpair x hx).mp h2).2, ((hpair A hA).mp h3).2]
      let fineF : SFormula := all 20 (mem 20 2 ⇔ (subset 20 0 ⊓ mem 1 20))
      let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => Y) 0 Y) 1 x) 2 A
      have hr : Formula.Realize fineF env := by
        simp only [fineF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
          r_subset (x := 20) (y := 0) _ (by omega) (by omega), env]
        simpa using hfine
      have hr' := (ax_elem hM fineF env).mp hr
      simp only [fineF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_subset (x := 20) (y := 0) _ (by omega) (by omega)] at hr'
      simpa [env, Function.comp_apply] using hr'
  have hSeq : GoodEmbSeq h u := by
    refine ⟨fun F a b hF ha hb _ _ _ h1 h2 h3 hp => ?_,
      fun F A B hF hA hB _ _ _ h1 h2 h3 hf => ?_,
      fun γ F hγ hF _ _ h1 h2 _ hdec => ?_,
      fun γ F B I hγ hF hB hI _ _ _ _ h1 h2 h3 h4 hbig => ?_⟩
    · rw [((hpair F hF).mp h1).2, ((hpair a ha).mp h2).2, ((hpair b hb).mp h3).2]
      exact (j_pairIn hM F a b).mp hp
    · rw [((hpair F hF).mp h1).2, ((hpair A hA).mp h2).2, ((hpair B hB).mp h3).2]
      exact (j_fun hM F A B).mp hf
    · rw [((hpair γ hγ).mp h1).2, ((hpair F hF).mp h2).2]
      let decF : SFormula := all 20 (all 21 (all 22 (all 23
        ((mem 20 0 ⊓ mem 21 0 ⊓ mem 20 21 ⊓ pairIn 1 20 22 ⊓ pairIn 1 21 23) ⟹ subset 23 22))))
      let env : ℕ → M := Function.update (Function.update (fun _ => γ) 0 γ) 1 F
      have hr : Formula.Realize decF env := by
        simp only [decF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
          r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 1) (a := 21) (b := 23) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_subset (x := 23) (y := 22) _ (by omega) (by omega), env]
        intro ξ₁ ξ₂ A₁ A₂ h
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
          Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at h ⊢
        exact hdec ξ₁ ξ₂ A₁ A₂ h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
      have hr' := (ax_elem hM decF env).mp hr
      simp only [decF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
        r_pairIn (f := 1) (a := 20) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 21) (b := 23) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_subset (x := 23) (y := 22) _ (by omega) (by omega)] at hr'
      intro ξ₁ ξ₂ A₁ A₂ a1 a2 a3 a4 a5
      have hres := hr' ξ₁ ξ₂ A₁ A₂
      simp only [Function.update_self, Function.comp_apply, env,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 23), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
        Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hres
      exact hres ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
    · rw [((hpair γ hγ).mp h1).2, ((hpair F hF).mp h2).2, ((hpair B hB).mp h3).2, ((hpair I hI).mp h4).2]
      let bigIntF : SFormula := all 20 (mem 20 3 ⇔
        (mem 20 2 ⊓ all 21 (all 22 ((mem 21 0 ⊓ pairIn 1 21 22) ⟹ mem 20 22))))
      let env : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => γ) 0 γ) 1 F) 2 B) 3 I
      have hr : Formula.Realize bigIntF env := by
        simp only [bigIntF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
          realize_mem,
          r_pairIn (f := 1) (a := 21) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
        intro z
        simp only [Function.update_self,
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 3), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
          Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)]
        rw [hbig z]
        exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
          ⟨fun h ⟨a1, a2⟩ => h a1 a2, fun h a1 a2 => h ⟨a1, a2⟩⟩
      have hr' := (ax_elem hM bigIntF env).mp hr
      simp only [bigIntF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
        realize_mem,
        r_pairIn (f := 1) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hr'
      intro z
      have hz := hr' z
      simp only [Function.update_self, Function.comp_apply, env,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 3), Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (0 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 2), Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 22), Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
        Function.update_of_ne (by omega : (21 : ℕ) ≠ 22)] at hz
      rw [hz]
      exact and_congr_right fun _ => forall_congr' fun ξ => forall_congr' fun A =>
        ⟨fun h a1 a2 => h ⟨a1, a2⟩, fun h ⟨a1, a2⟩ => h a1 a2⟩
  have hPartSurjJ : ∀ g v τ : M, IsPartSurjZ g v τ → IsPartSurjZ (jApp g) (jApp v) (jApp τ) := by
    intro g v τ hps
    let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => g) 0 g) 1 v) 2 τ
    have h1 : Formula.Realize (isPartSurjF 0 1 2) env := by
      rw [r_isPartSurjF env (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; simpa [env] using hps
    have h2 := (ax_elem hM (isPartSurjF 0 1 2) env).mp h1
    rw [r_isPartSurjF (jApp ∘ env) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h2
    simpa [env, Function.comp_apply] using h2
  have hColl : GoodEmbColl h u := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro α hα hαu h1 hlim
      rw [((hpair α hα).mp h1).2]; exact (j_limOrd hM α).mp hlim
    · intro v α hv hα hvu hαu h1 h2 hvat
      rw [((hpair v hv).mp h1).2, ((hpair α hα).mp h2).2]; exact (j_vat hM v α).mp hvat
    · intro g v τ hg hv hτ hgu hvu hτu h1 h2 h3 hps
      rw [((hpair g hg).mp h1).2, ((hpair v hv).mp h2).2, ((hpair τ hτ).mp h3).2]
      exact hPartSurjJ g v τ hps
    · intro X v L hX hv hL hXu hvu hLu h1 h2 h3 hspec
      rw [((hpair X hX).mp h1).2, ((hpair v hv).mp h2).2, ((hpair L hL).mp h3).2]
      let lamF : SFormula := all 20 (mem 20 2 ⇔ (subset 20 0 ⊓ ex 21 (isPartSurjF 21 1 20)))
      let env : ℕ → M := Function.update (Function.update (Function.update (fun _ => X) 0 X) 1 v) 2 L
      have hr : Formula.Realize lamF env := by
        simp only [lamF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem,
          r_subset (x := 20) (y := 0) _ (by omega) (by omega),
          r_isPartSurjF (q := 21) (X := 1) (β := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), env]
        simpa using hspec
      have hr' := (ax_elem hM lamF env).mp hr
      simp only [lamF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_subset (x := 20) (y := 0) _ (by omega) (by omega),
        r_isPartSurjF (q := 21) (X := 1) (β := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at hr'
      simpa [env, Function.comp_apply] using hr'
    · intro L C hL hC hLu hCu h1 h2 hspec
      rw [((hpair L hL).mp h1).2, ((hpair C hC).mp h2).2]
      let concF : SFormula := all 20 (mem 20 1 ⇔ (subset 20 0 ⊓ ex 21 (isUnionF 21 20 ⊓ mem 21 0)))
      let env : ℕ → M := Function.update (Function.update (fun _ => L) 0 L) 1 C
      have hr : Formula.Realize concF env := by
        simp only [concF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem,
          r_subset (x := 20) (y := 0) _ (by omega) (by omega),
          r_isUnionF (a := 21) (x := 20) _ (Or.inl (by omega)) (Or.inl (by omega)), env]
        simpa using hspec
      have hr' := (ax_elem hM concF env).mp hr
      simp only [concF, realize_all, realize_ex, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_subset (x := 20) (y := 0) _ (by omega) (by omega),
        r_isUnionF (a := 21) (x := 20) _ (Or.inl (by omega)) (Or.inl (by omega))] at hr'
      simpa [env, Function.comp_apply] using hr'
  exact ⟨h, ⟨hu.1, hν', u, jApp u, hu, hu', hBasic, hFilter, hSeq, hColl⟩, hpair⟩

private lemma extSeq_agree {e₁ e₂ γ θ₁ θ₂ : M}
    (h1 : IsExtSeq e₁ γ θ₁) (h2 : IsExtSeq e₂ γ θ₂) :
    ∀ ξ v₁ v₂ : M, PairInZ e₁ ξ v₁ → PairInZ e₂ ξ v₂ → v₁ = v₂ := by
  obtain ⟨hθ₁, a₁, ha₁, h1_p, h1_d, h1_f, h1_0, h1_s, h1_l⟩ := h1
  obtain ⟨hθ₂, a₂, ha₂, h2_p, h2_d, h2_f, h2_0, h2_s, h2_l⟩ := h2
  have ha₁Ord : IsOrdZ a₁ := ord_succ hθ₁ ha₁
  have ha₂Ord : IsOrdZ a₂ := ord_succ hθ₂ ha₂
  let diffF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 1 0 20) ⊓ incl.onBoundedFormula (pairIn 2 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ diffF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let env : ℕ → M := Function.update (Function.update (fun _ => e₁) 1 e₁) 2 e₂
  obtain ⟨B, hB⟩ := ax_sepJ hM diffF 0 (by omega) hSafe a₁ env
  have hB_m : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ a₁ ∧ ∃ v₁ v₂ : M, PairInZ e₁ ξ v₁ ∧ PairInZ e₂ ξ v₂ ∧ v₁ ≠ v₂ := fun ξ => by
    rw [hB ξ]
    refine and_congr_right fun _ => ?_
    simp only [diffF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 2) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  intro ξ₀ v₁₀ v₂₀ p1₀ p2₀
  have hξ₀a₁ : MemZ ξ₀ a₁ := by
    obtain ⟨p, hp, hpe⟩ := p1₀; obtain ⟨k, hk, _, hp'⟩ := h1_p p hpe; rwa [(kpair_inj hM hp hp').1]
  by_contra hne₀
  obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_m ξ₀).mpr ⟨hξ₀a₁, v₁₀, v₂₀, p1₀, p2₀, hne₀⟩⟩
  obtain ⟨hξa₁, v₁, v₂, hv₁, hv₂, hvne⟩ := (hB_m ξ).mp hξB
  have hξa₂ : MemZ ξ a₂ := by
    obtain ⟨p, hp, hpe⟩ := hv₂; obtain ⟨k, hk, _, hp'⟩ := h2_p p hpe; rwa [(kpair_inj hM hp hp').1]
  have hξOrd : IsOrdZ ξ := ord_mem ha₁Ord hξa₁
  rcases ord_zero_or_succ_or_lim hM hξOrd with hemp | ⟨τ, hτ⟩ | hlim
  · obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    exact hvne ((h1_f ξ v₁ sγ hv₁ (h1_0 ξ sγ hemp hsγ)).trans (h2_f ξ v₂ sγ hv₂ (h2_0 ξ sγ hemp hsγ)).symm)
  · have hτξ : MemZ τ ξ := (hτ τ).mpr (Or.inr rfl)
    have hτθ₁ : MemZ τ θ₁ := by
      rcases (ha₁ ξ).mp hξa₁ with hlt | hEq
      · exact hθ₁.1 ξ hlt τ hτξ
      · rw [hEq] at hτξ; exact hτξ
    have hτθ₂ : MemZ τ θ₂ := by
      rcases (ha₂ ξ).mp hξa₂ with hlt | hEq
      · exact hθ₂.1 ξ hlt τ hτξ
      · rw [hEq] at hτξ; exact hτξ
    obtain ⟨u₁, _, hu₁⟩ := h1_d τ ((ha₁ τ).mpr (Or.inl hτθ₁))
    obtain ⟨u₂, _, hu₂⟩ := h2_d τ ((ha₂ τ).mpr (Or.inl hτθ₂))
    have hueq : u₁ = u₂ := by
      by_contra hune
      exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨(ha₁ τ).mpr (Or.inl hτθ₁), u₁, u₂, hu₁, hu₂, hune⟩⟩
    obtain ⟨hv₁O, hu₁v₁, hno₁, hmin₁⟩ := h1_s τ ξ u₁ v₁ hτθ₁ hτ hu₁ hv₁
    obtain ⟨hv₂O, hu₂v₂, hno₂, hmin₂⟩ := h2_s τ ξ u₂ v₂ hτθ₂ hτ hu₂ hv₂
    rw [← hueq] at hu₂v₂ hno₂ hmin₂
    rcases ord_trichotomy hM hv₁O hv₂O with hlt | heq | hgt
    · exact hno₁ (hmin₂ v₁ hlt hu₁v₁)
    · exact hvne heq
    · exact hno₂ (hmin₁ v₂ hgt hu₂v₂)
  · apply hvne
    apply ax_ext hM v₁ v₂
    intro z
    rw [h1_l ξ v₁ hξa₁ hlim hv₁ z, h2_l ξ v₂ hξa₂ hlim hv₂ z]
    constructor
    · rintro ⟨τ, u₁, hτξ, hu₁, hzu₁⟩
      obtain ⟨u₂, _, hu₂⟩ := h2_d τ (ha₂Ord.1 ξ hξa₂ τ hτξ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨ha₁Ord.1 ξ hξa₁ τ hτξ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨τ, u₂, hτξ, hu₂, hueq ▸ hzu₁⟩
    · rintro ⟨τ, u₂, hτξ, hu₂, hzu₂⟩
      obtain ⟨u₁, _, hu₁⟩ := h1_d τ (ha₁Ord.1 ξ hξa₁ τ hτξ)
      have hueq : u₁ = u₂ := by
        by_contra hune
        exact hmin τ ⟨hτξ, (hB_m τ).mpr ⟨ha₁Ord.1 ξ hξa₁ τ hτξ, u₁, u₂, hu₁, hu₂, hune⟩⟩
      exact ⟨τ, u₁, hτξ, hu₁, hueq.symm ▸ hzu₂⟩

private lemma extSeq_mono {e γ θ : M} (he : IsExtSeq e γ θ) :
    ∀ ξ₁ ξ₂ v₁ v₂ : M, MemZ ξ₁ ξ₂ → PairInZ e ξ₁ v₁ → PairInZ e ξ₂ v₂ → MemZ v₁ v₂ := by
  obtain ⟨hθ, a, ha, he_p, he_d, he_f, _, he_s, he_l⟩ := he
  have haOrd : IsOrdZ a := ord_succ hθ ha
  let badF : SFormulaJ := exJ 20 (exJ 21 (exJ 22
    (memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      incl.onBoundedFormula (pairIn 1 0 22) ⊓ ∼(memJ 21 22))))
  have hSafe : SafeJ badF :=
    bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))
  let env : ℕ → M := Function.update (fun _ => e) 1 e
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe a env
  have hB_m : ∀ ξ₂ : M, MemZ ξ₂ B ↔ MemZ ξ₂ a ∧
      ∃ ξ₁ v₁ v₂ : M, MemZ ξ₁ ξ₂ ∧ PairInZ e ξ₁ v₁ ∧ PairInZ e ξ₂ v₂ ∧ ¬ MemZ v₁ v₂ := fun ξ₂ => by
    rw [hB ξ₂]
    refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp [and_assoc]
  intro ξ₁₀ ξ₂₀ v₁₀ v₂₀ hlt₀ hp1₀ hp2₀
  have hξ₂₀a : MemZ ξ₂₀ a := by
    obtain ⟨p, hp, hpe⟩ := hp2₀; obtain ⟨k, hk, _, hp'⟩ := he_p p hpe; rwa [(kpair_inj hM hp hp').1]
  by_contra hno₀
  obtain ⟨ξ₂, hξ₂B, hmin⟩ := ax_found hM B ⟨ξ₂₀, (hB_m ξ₂₀).mpr ⟨hξ₂₀a, ξ₁₀, v₁₀, v₂₀, hlt₀, hp1₀, hp2₀, hno₀⟩⟩
  obtain ⟨hξ₂a, ξ₁, v₁, v₂, hlt, hp1, hp2, hno⟩ := (hB_m ξ₂).mp hξ₂B
  have hξ₂Ord : IsOrdZ ξ₂ := ord_mem haOrd hξ₂a
  rcases ord_zero_or_succ_or_lim hM hξ₂Ord with hemp | ⟨τ, hτ⟩ | hlim
  · exact hemp ξ₁ hlt
  · have hτξ₂ : MemZ τ ξ₂ := (hτ τ).mpr (Or.inr rfl)
    have hτθ : MemZ τ θ := by
      rcases (ha ξ₂).mp hξ₂a with h1 | hEq
      · exact hθ.1 ξ₂ h1 τ hτξ₂
      · rw [hEq] at hτξ₂; exact hτξ₂
    obtain ⟨u, _, hu⟩ := he_d τ ((ha τ).mpr (Or.inl hτθ))
    obtain ⟨hv₂O, huv₂, _, _⟩ := he_s τ ξ₂ u v₂ hτθ hτ hu hp2
    rcases (hτ ξ₁).mp hlt with hξ₁τ | hEq
    · have hv₁u : MemZ v₁ u := by
        by_contra hnu
        exact hmin τ ⟨hτξ₂, (hB_m τ).mpr ⟨(ha τ).mpr (Or.inl hτθ), ξ₁, v₁, u, hξ₁τ, hp1, hu, hnu⟩⟩
      exact hno (hv₂O.1 u huv₂ v₁ hv₁u)
    · rw [hEq] at hp1
      exact hno (he_f τ v₁ u hp1 hu ▸ huv₂)
  · obtain ⟨s, hs, hsξ₂⟩ := hlim.2.2 ξ₁ hlt
    have hξ₁s : MemZ ξ₁ s := (hs ξ₁).mpr (Or.inr rfl)
    have hsa : MemZ s a := haOrd.1 ξ₂ hξ₂a s hsξ₂
    obtain ⟨us, _, hus⟩ := he_d s hsa
    have hv₁us : MemZ v₁ us := by
      by_contra hnu
      exact hmin s ⟨hsξ₂, (hB_m s).mpr ⟨hsa, ξ₁, v₁, us, hξ₁s, hp1, hus, hnu⟩⟩
    exact hno ((he_l ξ₂ v₂ hξ₂a hlim hp2 v₁).mpr ⟨s, us, hsξ₂, hus, hv₁us⟩)

private lemma extSeq_ex {γ : M} (hγ : IsOrdZ γ) (hno : ∀ η : M, IsOrdZ η → ¬ IsGammaExt γ η) :
    ∀ θ : M, IsOrdZ θ → ∃ e : M, IsExtSeq e γ θ := by
  intro θ₀ hθ₀
  obtain ⟨sθ₀, hsθ₀⟩ := exists_succ hM θ₀
  have hsθ₀Ord : IsOrdZ sθ₀ := ord_succ hθ₀ hsθ₀
  let badF : SFormulaJ := ∼(exJ 20 (incl.onBoundedFormula (isExtSeqF 20 1 0)))
  have hSafeB : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isExtSeqF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vB : ℕ → M := Function.update (fun _ => γ) 1 γ
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeB sθ₀ vB
  have hB_m : ∀ θ : M, MemZ θ B ↔ MemZ θ sθ₀ ∧ ¬ ∃ e : M, IsExtSeq e γ θ := fun θ => by
    rw [hB θ]
    refine and_congr_right fun _ => ?_
    simp only [badF, Formula.realize_not, realize_exJ, realize_onBoundedFormula_formula,
      r_isExtSeqF (e := 20) (γ := 1) (θ := 0) _ (by omega) (by omega) (by omega), vB,
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20)]
  by_contra hno₀
  obtain ⟨θ, hθB, hmin⟩ := ax_found hM B ⟨θ₀, (hB_m θ₀).mpr ⟨(hsθ₀ θ₀).mpr (Or.inr rfl), hno₀⟩⟩
  obtain ⟨hθsθ₀, hθno⟩ := (hB_m θ).mp hθB
  have hθOrd : IsOrdZ θ := ord_mem hsθ₀Ord hθsθ₀
  apply hθno
  rcases ord_zero_or_succ_or_lim hM hθOrd with hemp | ⟨τ, hτ⟩ | hlim
  · -- Base case `θ = 0`: `e = {⟨0, succ γ⟩}`.
    obtain ⟨a, ha⟩ := exists_succ hM θ
    obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    have hsγOrd : IsOrdZ sγ := ord_succ hγ hsγ
    obtain ⟨p0, hp0⟩ := exists_kpair hM θ sγ
    obtain ⟨e, he⟩ := exists_sing hM p0
    have hep : ∀ ξ v : M, PairInZ e ξ v ↔ ξ = θ ∧ v = sγ := fun ξ v => by
      constructor
      · rintro ⟨p, hp, hpe⟩; rw [(he p).mp hpe] at hp; exact kpair_inj hM hp hp0
      · rintro ⟨rfl, rfl⟩; exact ⟨p0, hp0, (he p0).mpr rfl⟩
    refine ⟨e, hθOrd, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpe; rw [(he p).mp hpe]; exact ⟨θ, (ha θ).mpr (Or.inr rfl), sγ, hp0⟩
    · intro ξ hξa
      rcases (ha ξ).mp hξa with hlt | hEq
      · exact absurd hlt (hemp ξ)
      · exact ⟨sγ, hsγOrd, (hep ξ sγ).mpr ⟨hEq, rfl⟩⟩
    · intro ξ v₁ v₂ h1 h2; rw [((hep ξ v₁).mp h1).2, ((hep ξ v₂).mp h2).2]
    · intro z sγ' hz hsγ'; exact (hep z sγ').mpr ⟨emp_uniq hM hz hemp, succ_uniq hM hsγ' hsγ⟩
    · intro ξ _ _ _ hξθ; exact absurd hξθ (hemp ξ)
    · intro lam _ hlama hlamLim
      rcases (ha lam).mp hlama with hlt | rfl
      · exact absurd hlt (hemp lam)
      · obtain ⟨z, hz⟩ := hlamLim.2.1; exact absurd hz (hemp z)
  · -- Successor case `θ = succ τ`: extend `e_τ` by least counterexample `w > e_τ(τ)`.
    have hτθ : MemZ τ θ := (hτ τ).mpr (Or.inr rfl)
    have hτex : ∃ e : M, IsExtSeq e γ τ := by
      by_contra hnoτ; exact hmin τ ⟨hτθ, (hB_m τ).mpr ⟨hsθ₀Ord.1 θ hθsθ₀ τ hτθ, hnoτ⟩⟩
    obtain ⟨eτ, heτ⟩ := hτex
    obtain ⟨hτOrd, aτ, haτ, hτ_p, hτ_d, hτ_f, hτ_0, hτ_s, hτ_l⟩ := heτ
    rw [succ_uniq hM haτ hτ] at hτ_p hτ_d hτ_l
    obtain ⟨v, hvOrd, hv⟩ := hτ_d τ hτθ
    have hγv : MemZ γ v := by
      obtain ⟨e0, he0⟩ := exists_emp hM γ
      obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
      have h0v : PairInZ eτ e0 sγ := hτ_0 e0 sγ he0 hsγ
      have hγsγ : MemZ γ sγ := (hsγ γ).mpr (Or.inr rfl)
      rcases ord_trichotomy hM (ord_emp he0) hτOrd with hlt | hEq | hgt
      · exact hvOrd.1 sγ (extSeq_mono hM ⟨hτOrd, θ, hτ, hτ_p, hτ_d, hτ_f, hτ_0, hτ_s, hτ_l⟩ e0 τ sγ v hlt h0v hv) γ hγsγ
      · rw [hEq] at h0v; exact (hτ_f τ sγ v h0v hv) ▸ hγsγ
      · exact absurd hgt (he0 τ)
    -- Since `¬ IsGammaExt γ v`, there is some `ν₀ > v` lacking a good embedding witness.
    have hfail : ∃ ν₀ : M, IsOrdZ ν₀ ∧ MemZ v ν₀ ∧
        ¬ ∃ ν' h : M, IsGoodEmb h ν₀ ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν₀ η' := by
      by_contra hall
      push Not at hall
      exact hno v hvOrd ⟨hvOrd, hγv, hall⟩
    obtain ⟨ν₀, hν₀Ord, hvν₀, hν₀no⟩ := hfail
    obtain ⟨sν₀, hsν₀⟩ := exists_succ hM ν₀
    have hsν₀Ord : IsOrdZ sν₀ := ord_succ hν₀Ord hsν₀
    let failF : SFormulaJ := memJ 2 0 ⊓ ∼(exJ 20 (exJ 21
      (incl.onBoundedFormula (isGoodEmbF 21 0 20) ⊓
       incl.onBoundedFormula (pairIn 21 1 1) ⊓
       exJ 22 (incl.onBoundedFormula (pairIn 21 2 22) ⊓ memJ 0 22))))
    have hSafeFail : SafeJ failF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_not (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isGoodEmbF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_exJ (bandJ_inf
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let vFail : ℕ → M := Function.update (Function.update (fun _ => γ) 1 γ) 2 v
    obtain ⟨F, hF⟩ := ax_sepJ hM failF 0 (by omega) hSafeFail sν₀ vFail
    have hF_m : ∀ ν : M, MemZ ν F ↔ MemZ ν sν₀ ∧ MemZ v ν ∧
        ¬ ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν η' := fun ν => by
      rw [hF ν]
      refine and_congr_right fun _ => ?_
      simp only [failF, Formula.realize_inf, Formula.realize_not, realize_exJ, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isGoodEmbF (h := 21) (ν := 0) (ν' := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 21) (a := 1) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 21) (a := 2) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vFail]
      simp [and_assoc]
    obtain ⟨w, hwF, hwmin⟩ := ax_found hM F ⟨ν₀, (hF_m ν₀).mpr ⟨(hsν₀ ν₀).mpr (Or.inr rfl), hvν₀, hν₀no⟩⟩
    obtain ⟨hwsν₀, hvw, hwno⟩ := (hF_m w).mp hwF
    have hwOrd : IsOrdZ w := ord_mem hsν₀Ord hwsν₀
    have hw_below : ∀ ν : M, MemZ ν w → MemZ v ν →
        ∃ ν' h : M, IsGoodEmb h ν ν' ∧ PairInZ h γ γ ∧ ∃ η' : M, PairInZ h v η' ∧ MemZ ν η' := by
      intro ν hνw hvν
      by_contra hnoν
      exact hwmin ν ⟨hνw, (hF_m ν).mpr ⟨hsν₀Ord.1 w hwsν₀ ν hνw, hvν, hnoν⟩⟩
    -- Adjoin `⟨θ, w⟩` to `eτ`.
    obtain ⟨a, ha⟩ := exists_succ hM θ
    obtain ⟨pθ, hpθ⟩ := exists_kpair hM θ w
    obtain ⟨spθ, hspθ⟩ := exists_sing hM pθ
    obtain ⟨e, he⟩ := exists_bunion hM eτ spθ
    have hep : ∀ ξ u : M, PairInZ e ξ u ↔ PairInZ eτ ξ u ∨ (ξ = θ ∧ u = w) := fun ξ u => by
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases (he p).mp hpe with h1 | h2
        · exact Or.inl ⟨p, hp, h1⟩
        · rw [(hspθ p).mp h2] at hp; exact Or.inr (kpair_inj hM hp hpθ)
      · rintro (⟨p, hp, h1⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (he p).mpr (Or.inl h1)⟩
        · exact ⟨pθ, hpθ, (he pθ).mpr (Or.inr ((hspθ pθ).mpr rfl))⟩
    have hdom_eτ : ∀ ξ u : M, PairInZ eτ ξ u → MemZ ξ θ := by
      rintro ξ u ⟨p, hp, hpe⟩; obtain ⟨k, hk, _, hp'⟩ := hτ_p p hpe; rwa [(kpair_inj hM hp hp').1]
    have hep_lt : ∀ ξ u : M, MemZ ξ θ → (PairInZ e ξ u ↔ PairInZ eτ ξ u) := fun ξ u hξθ => by
      rw [hep]
      exact ⟨fun h => h.elim id fun ⟨heq, _⟩ => absurd (heq ▸ hξθ) (mem_irrefl hM θ), Or.inl⟩
    refine ⟨e, hθOrd, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpe
      rcases (he p).mp hpe with h1 | h2
      · obtain ⟨ξ, hξθ, u, hp⟩ := hτ_p p h1; exact ⟨ξ, (ha ξ).mpr (Or.inl hξθ), u, hp⟩
      · rw [(hspθ p).mp h2]; exact ⟨θ, (ha θ).mpr (Or.inr rfl), w, hpθ⟩
    · intro ξ hξa
      rcases (ha ξ).mp hξa with hξθ | hEq
      · obtain ⟨u, huO, hu⟩ := hτ_d ξ hξθ; exact ⟨u, huO, (hep ξ u).mpr (Or.inl hu)⟩
      · exact ⟨w, hwOrd, (hep ξ w).mpr (Or.inr ⟨hEq, rfl⟩)⟩
    · intro ξ u₁ u₂ h1 h2
      rcases (hep ξ u₁).mp h1 with h1' | ⟨hEq1, hu1⟩
      · rcases (hep ξ u₂).mp h2 with h2' | ⟨hEq2, _⟩
        · exact hτ_f ξ u₁ u₂ h1' h2'
        · exact absurd (hEq2 ▸ hdom_eτ ξ u₁ h1') (mem_irrefl hM θ)
      · rw [hEq1] at h2
        rcases (hep θ u₂).mp h2 with h2' | ⟨_, hu2⟩
        · exact absurd (hdom_eτ θ u₂ h2') (mem_irrefl hM θ)
        · exact hu1.trans hu2.symm
    · intro z sγ hz hsγ; exact (hep z sγ).mpr (Or.inl (hτ_0 z sγ hz hsγ))
    · intro ξ ξ' u₁ u₂ hξθ hξ' h1 h2
      rcases (hτ ξ).mp hξθ with hξτ | hEq
      · have hξ'θ : MemZ ξ' θ := by
          rcases ord_succ_le_of_lt hM (ord_mem hτOrd hξτ) hτOrd hξ' hξτ with hlt | hEq'
          · exact (hτ ξ').mpr (Or.inl hlt)
          · exact (hτ ξ').mpr (Or.inr hEq')
        exact hτ_s ξ ξ' u₁ u₂ hξτ hξ' ((hep_lt ξ u₁ hξθ).mp h1) ((hep_lt ξ' u₂ hξ'θ).mp h2)
      · rw [hEq] at hξ' h1 hξθ
        rw [succ_uniq hM hξ' hτ] at h2
        have hu1 : u₁ = v := hτ_f τ u₁ v ((hep_lt τ u₁ hξθ).mp h1) hv
        have hu2 : u₂ = w := by
          rcases (hep θ u₂).mp h2 with h2' | ⟨_, rfl⟩
          · exact absurd (hdom_eτ θ u₂ h2') (mem_irrefl hM θ)
          · rfl
        exact hu1 ▸ hu2 ▸ ⟨hwOrd, hvw, hwno, hw_below⟩
    · intro lam u hlama hlamLim hu z
      rcases (ha lam).mp hlama with hlamθ | hEq
      · rw [hτ_l lam u hlamθ hlamLim ((hep_lt lam u hlamθ).mp hu) z]
        refine exists_congr fun ξ => exists_congr fun t => and_congr_right fun hξlam => ?_
        rw [hep_lt ξ t (hθOrd.1 lam hlamθ ξ hξlam)]
      · exfalso
        rw [hEq] at hlamLim
        obtain ⟨s, hs, hsθ⟩ := hlamLim.2.2 τ hτθ
        exact mem_irrefl hM θ (succ_uniq hM hs hτ ▸ hsθ)
  · -- Limit case `θ` limit ordinal: glue `{e_τ | τ ∈ θ}` and adjoin `⟨θ, ⋃_{τ < θ} e(τ)⟩`!
    let extF : SFormulaJ := incl.onBoundedFormula (isExtSeqF 1 2 0)
    have hBandE : BandJ 10 extF :=
      bandJ_of_band (band_isExtSeqF (B := 10) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    have hSafeE : SafeJ extF := bandJ_mono (by omega) hBandE
    let vE : ℕ → M := Function.update (fun _ => γ) 2 γ
    have hext_r : ∀ τ s : M, Formula.Realize extF (Function.update (Function.update vE 0 τ) 1 s) ↔
        IsExtSeq s γ τ := fun τ s => by
      simp only [extF, realize_onBoundedFormula_formula,
        r_isExtSeqF (e := 1) (γ := 2) (θ := 0) _ (by omega) (by omega) (by omega), vE,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 1)]
    obtain ⟨C, hC⟩ := ax_collJ hM extF 0 1 (by omega) (by omega) (by omega) hSafeE θ vE (fun τ hτθ => by
      have hτex : ∃ s : M, IsExtSeq s γ τ := by
        by_contra hnoτ; exact hmin τ ⟨hτθ, (hB_m τ).mpr ⟨hsθ₀Ord.1 θ hθsθ₀ τ hτθ, hnoτ⟩⟩
      obtain ⟨s, hs⟩ := hτex
      exact ⟨s, (hext_r τ s).mpr hs⟩)
    let keepF : SFormulaJ := exJ 0 (memJ 0 250 ⊓ extF)
    have hSafeK : SafeJ keepF :=
      bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) hSafeE)
    have h250_not : (250 : ℕ) ∉ extF.freeVarFinset := bandJ_not_mem hBandE (by omega) (by omega)
    obtain ⟨C', hC'⟩ := ax_sepJ hM keepF 1 (by omega) hSafeK C (Function.update vE 250 θ)
    have hC'_m : ∀ s : M, MemZ s C' ↔ MemZ s C ∧ ∃ τ : M, MemZ τ θ ∧ IsExtSeq s γ τ := fun s => by
      rw [hC' s]
      refine and_congr_right fun _ => ?_
      simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ]
      refine exists_congr fun τ => ?_
      have h250 : Function.update (Function.update (Function.update vE 250 θ) 1 s) 0 τ 250 = θ := by simp
      rw [Function.update_self, h250]
      refine and_congr_right fun _ => ?_
      have hcon : Formula.Realize extF (Function.update (Function.update (Function.update vE 250 θ) 1 s) 0 τ) ↔
          Formula.Realize extF (Function.update (Function.update vE 0 τ) 1 s) := by
        refine realize_congr_freeVar fun r hr => ?_
        have hne250 : r ≠ 250 := fun h => h250_not (h ▸ hr)
        by_cases h0 : r = 0
        · subst h0; simp
        · by_cases h1 : r = 1
          · subst h1; simp [h0]
          · simp [h0, h1, hne250]
      rw [hcon, hext_r τ s]
    obtain ⟨e₀, he₀⟩ := ax_union hM C'
    have he₀_p : ∀ ξ u : M, PairInZ e₀ ξ u ↔ ∃ s : M, MemZ s C' ∧ PairInZ s ξ u := fun ξ u => by
      constructor
      · rintro ⟨p, hp, hpe⟩; obtain ⟨s, hsC', hps⟩ := (he₀ p).mp hpe; exact ⟨s, hsC', p, hp, hps⟩
      · rintro ⟨s, hsC', p, hp, hps⟩; exact ⟨p, hp, (he₀ p).mpr ⟨s, hsC', hps⟩⟩
    have he₀_dom : ∀ p : M, MemZ p e₀ → ∃ ξ : M, MemZ ξ θ ∧ ∃ u : M, IsPairZ p ξ u := by
      intro p hpe
      obtain ⟨s, hsC', hps⟩ := (he₀ p).mp hpe
      obtain ⟨_, τ, hτθ, hs⟩ := (hC'_m s).mp hsC'
      obtain ⟨_, aτ, haτ, hs_p, _, _, _, _, _⟩ := hs
      obtain ⟨ξ, hξaτ, u, hpu⟩ := hs_p p hps
      obtain ⟨sτ, hsτ, hsτθ⟩ := hlim.2.2 τ hτθ
      rw [succ_uniq hM haτ hsτ] at hξaτ
      exact ⟨ξ, hθOrd.1 sτ hsτθ ξ hξaτ, u, hpu⟩
    have he₀_tot : ∀ ξ : M, MemZ ξ θ → ∃ u : M, IsOrdZ u ∧ PairInZ e₀ ξ u := by
      intro ξ hξθ
      obtain ⟨s, hsC, hs⟩ := hC ξ hξθ
      have hsE : IsExtSeq s γ ξ := (hext_r ξ s).mp hs
      have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, ξ, hξθ, hsE⟩
      obtain ⟨_, aξ, haξ, _, hs_d, _, _, _, _⟩ := hsE
      obtain ⟨u, huO, hu⟩ := hs_d ξ ((haξ ξ).mpr (Or.inr rfl))
      exact ⟨u, huO, (he₀_p ξ u).mpr ⟨s, hsC', hu⟩⟩
    have he₀_fun : ∀ ξ u₁ u₂ : M, PairInZ e₀ ξ u₁ → PairInZ e₀ ξ u₂ → u₁ = u₂ := by
      intro ξ u₁ u₂ h1 h2
      obtain ⟨s₁, hs₁, hp₁⟩ := (he₀_p ξ u₁).mp h1
      obtain ⟨s₂, hs₂, hp₂⟩ := (he₀_p ξ u₂).mp h2
      exact extSeq_agree hM ((hC'_m s₁).mp hs₁).2.choose_spec.2 ((hC'_m s₂).mp hs₂).2.choose_spec.2 ξ u₁ u₂ hp₁ hp₂
    -- Collect `vals = {e₀(ξ) | ξ ∈ θ}` via `ax_repl_exactJ` and set `vθ = ⋃ vals`!
    let valF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepVal : StepSafeJ valF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨vals, hvals⟩ := ax_repl_exactJ hM valF hStepVal θ (Function.update (fun _ => e₀) 2 e₀) (fun ξ hξθ => by
      obtain ⟨u, _, hu⟩ := he₀_tot ξ hξθ
      refine ⟨u, ?_, fun u' hu' => he₀_fun ξ u' u ?_ hu⟩
      · simpa [valF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hu
      · simpa [valF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hu')
    have hvals_m : ∀ u : M, MemZ u vals ↔ ∃ ξ : M, MemZ ξ θ ∧ PairInZ e₀ ξ u := fun u => by
      rw [hvals u]
      refine exists_congr fun ξ => and_congr_right fun _ => ?_
      simp [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    obtain ⟨vθ, hvθ⟩ := ax_union hM vals
    have hvθ_m : ∀ z : M, MemZ z vθ ↔ ∃ τ u : M, MemZ τ θ ∧ PairInZ e₀ τ u ∧ MemZ z u := fun z => by
      rw [hvθ z]
      constructor
      · rintro ⟨u, huV, hzu⟩; obtain ⟨τ, hτθ, hτu⟩ := (hvals_m u).mp huV; exact ⟨τ, u, hτθ, hτu, hzu⟩
      · rintro ⟨τ, u, hτθ, hτu, hzu⟩; exact ⟨u, (hvals_m u).mpr ⟨τ, hτθ, hτu⟩, hzu⟩
    have hvθOrd : IsOrdZ vθ := ord_union (fun u huV => by
      obtain ⟨τ, hτθ, hτu⟩ := (hvals_m u).mp huV
      obtain ⟨u', hu'O, hτu'⟩ := he₀_tot τ hτθ
      exact he₀_fun τ u u' hτu hτu' ▸ hu'O) hvθ
    -- Adjoin `⟨θ, vθ⟩` to `e₀`.
    obtain ⟨a, ha⟩ := exists_succ hM θ
    obtain ⟨pθ, hpθ⟩ := exists_kpair hM θ vθ
    obtain ⟨spθ, hspθ⟩ := exists_sing hM pθ
    obtain ⟨e, he⟩ := exists_bunion hM e₀ spθ
    have hep : ∀ ξ u : M, PairInZ e ξ u ↔ PairInZ e₀ ξ u ∨ (ξ = θ ∧ u = vθ) := fun ξ u => by
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases (he p).mp hpe with h1 | h2
        · exact Or.inl ⟨p, hp, h1⟩
        · rw [(hspθ p).mp h2] at hp; exact Or.inr (kpair_inj hM hp hpθ)
      · rintro (⟨p, hp, h1⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (he p).mpr (Or.inl h1)⟩
        · exact ⟨pθ, hpθ, (he pθ).mpr (Or.inr ((hspθ pθ).mpr rfl))⟩
    have hdom_e₀ : ∀ ξ u : M, PairInZ e₀ ξ u → MemZ ξ θ := by
      rintro ξ u ⟨p, hp, hpe⟩; obtain ⟨k, hk, _, hp'⟩ := he₀_dom p hpe; rwa [(kpair_inj hM hp hp').1]
    have hep_lt : ∀ ξ u : M, MemZ ξ θ → (PairInZ e ξ u ↔ PairInZ e₀ ξ u) := fun ξ u hξθ => by
      rw [hep]
      exact ⟨fun h => h.elim id fun ⟨heq, _⟩ => absurd (heq ▸ hξθ) (mem_irrefl hM θ), Or.inl⟩
    refine ⟨e, hθOrd, a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hpe
      rcases (he p).mp hpe with h1 | h2
      · obtain ⟨ξ, hξθ, u, hp⟩ := he₀_dom p h1; exact ⟨ξ, (ha ξ).mpr (Or.inl hξθ), u, hp⟩
      · rw [(hspθ p).mp h2]; exact ⟨θ, (ha θ).mpr (Or.inr rfl), vθ, hpθ⟩
    · intro ξ hξa
      rcases (ha ξ).mp hξa with hξθ | hEq
      · obtain ⟨u, huO, hu⟩ := he₀_tot ξ hξθ; exact ⟨u, huO, (hep ξ u).mpr (Or.inl hu)⟩
      · exact ⟨vθ, hvθOrd, (hep ξ vθ).mpr (Or.inr ⟨hEq, rfl⟩)⟩
    · intro ξ u₁ u₂ h1 h2
      rcases (hep ξ u₁).mp h1 with h1' | ⟨hEq1, hu1⟩
      · rcases (hep ξ u₂).mp h2 with h2' | ⟨hEq2, _⟩
        · exact he₀_fun ξ u₁ u₂ h1' h2'
        · exact absurd (hEq2 ▸ hdom_e₀ ξ u₁ h1') (mem_irrefl hM θ)
      · rw [hEq1] at h2
        rcases (hep θ u₂).mp h2 with h2' | ⟨_, hu2⟩
        · exact absurd (hdom_e₀ θ u₂ h2') (mem_irrefl hM θ)
        · exact hu1.trans hu2.symm
    · intro z sγ hz hsγ
      have hzθ : MemZ z θ := by
        obtain ⟨x, hxθ⟩ := hlim.2.1
        rcases ord_trichotomy hM (ord_emp hz) hθOrd with hlt | rfl | hgt
        · exact hlt
        · exact absurd hxθ (hz x)
        · exact absurd hgt (hz θ)
      obtain ⟨s, hsC, hs⟩ := hC z hzθ
      have hsE : IsExtSeq s γ z := (hext_r z s).mp hs
      have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, z, hzθ, hsE⟩
      obtain ⟨_, _, _, _, _, _, hs_0, _, _⟩ := hsE
      exact (hep z sγ).mpr (Or.inl ((he₀_p z sγ).mpr ⟨s, hsC', hs_0 z sγ hz hsγ⟩))
    · intro ξ ξ' u₁ u₂ hξθ hξ' h1 h2
      obtain ⟨sξ, hsξ, hsξθ⟩ := hlim.2.2 ξ hξθ
      have hξ'eq : ξ' = sξ := succ_uniq hM hξ' hsξ
      have hξ'θ : MemZ ξ' θ := hξ'eq ▸ hsξθ
      obtain ⟨s, hsC, hs⟩ := hC ξ' hξ'θ
      have hsE : IsExtSeq s γ ξ' := (hext_r ξ' s).mp hs
      have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, ξ', hξ'θ, hsE⟩
      obtain ⟨_, a', ha', _, hs_d, _, _, hs_s, _⟩ := hsE
      have hξξ' : MemZ ξ ξ' := (hξ' ξ).mpr (Or.inr rfl)
      obtain ⟨w₁, _, hw₁⟩ := hs_d ξ ((ha' ξ).mpr (Or.inl hξξ'))
      obtain ⟨w₂, _, hw₂⟩ := hs_d ξ' ((ha' ξ').mpr (Or.inr rfl))
      have eu1 : u₁ = w₁ := he₀_fun ξ u₁ w₁ ((hep_lt ξ u₁ hξθ).mp h1) ((he₀_p ξ w₁).mpr ⟨s, hsC', hw₁⟩)
      have eu2 : u₂ = w₂ := he₀_fun ξ' u₂ w₂ ((hep_lt ξ' u₂ hξ'θ).mp h2) ((he₀_p ξ' w₂).mpr ⟨s, hsC', hw₂⟩)
      exact eu1 ▸ eu2 ▸ hs_s ξ ξ' w₁ w₂ hξξ' hξ' hw₁ hw₂
    · intro lam u hlama hlamLim hu z
      rcases (ha lam).mp hlama with hlamθ | hEq
      · obtain ⟨s, hsC, hs⟩ := hC lam hlamθ
        have hsE : IsExtSeq s γ lam := (hext_r lam s).mp hs
        have hsC' : MemZ s C' := (hC'_m s).mpr ⟨hsC, lam, hlamθ, hsE⟩
        obtain ⟨_, al, hal, _, hs_d, _, _, _, hs_l⟩ := hsE
        obtain ⟨u', _, hu'⟩ := hs_d lam ((hal lam).mpr (Or.inr rfl))
        have hueq : u = u' := he₀_fun lam u u' ((hep_lt lam u hlamθ).mp hu) ((he₀_p lam u').mpr ⟨s, hsC', hu'⟩)
        rw [hueq, hs_l lam u' ((hal lam).mpr (Or.inr rfl)) hlamLim hu' z]
        constructor
        · rintro ⟨τ, t, hτlam, hst, hzt⟩
          exact ⟨τ, t, hτlam, (hep τ t).mpr (Or.inl ((he₀_p τ t).mpr ⟨s, hsC', hst⟩)), hzt⟩
        · rintro ⟨τ, t, hτlam, het, hzt⟩
          have hτθ : MemZ τ θ := hθOrd.1 lam hlamθ τ hτlam
          obtain ⟨t', _, ht'⟩ := hs_d τ ((hal τ).mpr (Or.inl hτlam))
          have hteq : t = t' := he₀_fun τ t t' ((hep_lt τ t hτθ).mp het) ((he₀_p τ t').mpr ⟨s, hsC', ht'⟩)
          exact ⟨τ, t', hτlam, ht', hteq ▸ hzt⟩
      · rw [hEq] at hu ⊢
        have hueq : u = vθ := by
          rcases (hep θ u).mp hu with h1 | ⟨_, rfl⟩
          · exact absurd (hdom_e₀ θ u h1) (mem_irrefl hM θ)
          · rfl
        rw [hueq, hvθ_m z]
        refine exists_congr fun τ => exists_congr fun t => and_congr_right fun hτθ => ?_
        rw [hep_lt τ t hτθ]

private lemma j_extSeq (e γ θ : M) : IsExtSeq e γ θ ↔ IsExtSeq (jApp e) (jApp γ) (jApp θ) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => θ) 0 e) 1 γ
  have h := ax_elem hM (isExtSeqF 0 1 2) v
  have h1 := r_isExtSeqF (M := M) v (e := 0) (γ := 1) (θ := 2) (by omega) (by omega) (by omega)
  have h2 := r_isExtSeqF (M := M) (jApp ∘ v) (e := 0) (γ := 1) (θ := 2) (by omega) (by omega) (by omega)
  rw [h1, h2] at h
  simpa [v, Function.comp] using h

/-- Direct pure-`ZF(j)` version of Goldberg (2021) Lemma 2.4: for every ordinal `γ`, there is an
ordinal `η > γ` that is `γ`-extendible for `IsGoodEmb` witnesses. -/
private lemma exists_gamma_ext [Nonempty M] {γ : M} (hγ : IsOrdZ γ) : ∃ η : M, IsGammaExt γ η := by
  by_contra hno₀
  obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
  have hsγOrd : IsOrdZ sγ := ord_succ hγ hsγ
  let badF : SFormulaJ := ∼(exJ 20 (incl.onBoundedFormula (isGammaExtF 0 20)))
  have hSafeB : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_of_band (band_isGammaExtF (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafeB sγ (fun _ => sγ)
  have hB_m : ∀ δ : M, MemZ δ B ↔ MemZ δ sγ ∧ ¬ ∃ η : M, IsGammaExt δ η := fun δ => by
    rw [hB δ]
    refine and_congr_right fun _ => ?_
    simp only [badF, Formula.realize_not, realize_exJ, realize_onBoundedFormula_formula,
      r_isGammaExtF (γ := 0) (η := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20)]
  obtain ⟨γ₀, hγ₀B, hmin⟩ := ax_found hM B ⟨γ, (hB_m γ).mpr ⟨(hsγ γ).mpr (Or.inr rfl), hno₀⟩⟩
  obtain ⟨hγ₀sγ, hγ₀no⟩ := (hB_m γ₀).mp hγ₀B
  have hγ₀Ord : IsOrdZ γ₀ := ord_mem hsγOrd hγ₀sγ
  have hγ₀_below : ∀ δ : M, MemZ δ γ₀ → ∃ η : M, IsGammaExt δ η := by
    intro δ hδγ₀
    by_contra hnoδ
    exact hmin δ ⟨hδγ₀, (hB_m δ).mpr ⟨hsγOrd.1 γ₀ hγ₀sγ δ hδγ₀, hnoδ⟩⟩
  -- Since `γ₀` is the least ordinal lacking a `γ`-extendibility witness, `j(γ₀) = γ₀` by elementarity!
  have hjγ₀ : jApp γ₀ = γ₀ := by
    let leastF : SFormula := isOrdF 0 ⊓ ∼(ex 20 (isGammaExtF 0 20)) ⊓
      all 21 (mem 21 0 ⟹ ex 20 (isGammaExtF 21 20))
    have hleast_r : ∀ v : ℕ → M, Formula.Realize leastF v ↔
        IsOrdZ (v 0) ∧ (¬ ∃ η : M, IsGammaExt (v 0) η) ∧
        ∀ δ : M, MemZ δ (v 0) → ∃ η : M, IsGammaExt δ η := fun v => by
      simp only [leastF, Formula.realize_inf, Formula.realize_not, realize_ex, realize_all,
        Formula.realize_imp, realize_mem,
        r_isOrdF (α := 0) _ (Or.inl (by omega)),
        r_isGammaExtF (γ := 0) (η := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
        r_isGammaExtF (γ := 21) (η := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (21 : ℕ) ≠ 20),
        and_assoc]
    have hj_sat := (hleast_r (jApp ∘ fun _ => γ₀)).mp
      ((ax_elem hM leastF (fun _ => γ₀)).mp ((hleast_r (fun _ => γ₀)).mpr ⟨hγ₀Ord, hγ₀no, hγ₀_below⟩))
    simp only [Function.comp] at hj_sat
    rcases ord_trichotomy hM hj_sat.1 hγ₀Ord with hlt | heq | hgt
    · exact absurd (hγ₀_below (jApp γ₀) hlt) hj_sat.2.1
    · exact heq
    · exact absurd (hj_sat.2.2 γ₀ hgt) hγ₀no
  -- Grab `κ₀ = crit(j)` from `reinhardt_critical_seq_measurable` and build `e = ⟨η_ξ | ξ ≤ κ₀ + 1⟩`!
  obtain ⟨w, _, κ₀, _, hcrit, hκ_lt_jκ, _, _, _, _, _, _, _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hκLim : IsLimOrdZ κ₀ := crit_limOrd hM hcrit.1 hcrit.2.1
  have hjκLim : IsLimOrdZ (jApp κ₀) := (j_limOrd hM κ₀).mp hκLim
  obtain ⟨sκ, hsκ⟩ := exists_succ hM κ₀
  have hsκOrd : IsOrdZ sκ := ord_succ hκLim.1 hsκ
  have hκ_lt_sκ : MemZ κ₀ sκ := (hsκ κ₀).mpr (Or.inr rfl)
  have hsκ_lt_jκ : MemZ sκ (jApp κ₀) := by
    obtain ⟨s', hs', hs'jκ⟩ := hjκLim.2.2 κ₀ hκ_lt_jκ
    exact succ_uniq hM hsκ hs' ▸ hs'jκ
  obtain ⟨e, he⟩ := extSeq_ex hM hγ₀Ord (fun η _ h => hγ₀no ⟨η, h⟩) sκ hsκOrd
  have hje : IsExtSeq (jApp e) γ₀ (jApp sκ) := hjγ₀ ▸ (j_extSeq hM e γ₀ sκ).mp he
  have ⟨_, asκ, hasκ, _, he_d, _, he_0, he_s, _⟩ := he
  obtain ⟨ηκ, hηκO, hηκ⟩ := he_d κ₀ ((hasκ κ₀).mpr (Or.inl hκ_lt_sκ))
  obtain ⟨ηs, hηsO, hηs⟩ := he_d sκ ((hasκ sκ).mpr (Or.inr rfl))
  have hγ₀_lt_ηκ : MemZ γ₀ ηκ := by
    obtain ⟨e0, he0⟩ := exists_emp hM γ₀
    obtain ⟨sγ₀, hsγ₀⟩ := exists_succ hM γ₀
    have he0_lt_κ : MemZ e0 κ₀ := by
      obtain ⟨z, hzκ⟩ := hκLim.2.1
      rcases ord_trichotomy hM (ord_emp he0) hκLim.1 with hlt | rfl | hgt
      · exact hlt
      · exact absurd hzκ (he0 z)
      · exact absurd hgt (he0 κ₀)
    have h0lt : MemZ sγ₀ ηκ := extSeq_mono hM he e0 κ₀ sγ₀ ηκ he0_lt_κ (he_0 e0 sγ₀ he0 hsγ₀) hηκ
    exact hηκO.1 sγ₀ h0lt γ₀ ((hsγ₀ γ₀).mpr (Or.inr rfl))
  -- In `j(e)`: `(j(e))(sκ) = ηs` by `extSeq_agree`, and `(j(e))(j(κ₀)) = j(ηκ)` by `j_pairIn`!
  have ⟨_, jasκ, hjasκ, _, hje_d, _, _, _, _⟩ := hje
  have hjκ_lt_jsκ : MemZ (jApp κ₀) (jApp sκ) := (j_mem hM κ₀ sκ).mp hκ_lt_sκ
  have hsκ_lt_jsκ : MemZ sκ (jApp sκ) := ((j_ord hM sκ).mp hsκOrd).1 (jApp κ₀) hjκ_lt_jsκ sκ hsκ_lt_jκ
  obtain ⟨w', _, hw'⟩ := hje_d sκ ((hjasκ sκ).mpr (Or.inl hsκ_lt_jsκ))
  have hw'eq : w' = ηs := extSeq_agree hM hje he sκ w' ηs hw' hηs
  have hje_sκ : PairInZ (jApp e) sκ ηs := hw'eq ▸ hw'
  have hje_jκ : PairInZ (jApp e) (jApp κ₀) (jApp ηκ) := (j_pairIn hM e κ₀ ηκ).mp hηκ
  have hηs_lt_jηκ : MemZ ηs (jApp ηκ) := extSeq_mono hM hje sκ (jApp κ₀) ηs (jApp ηκ) hsκ_lt_jκ hje_sκ hje_jκ
  -- Restrict `j` to `V_{ηs}` to contradict the non-existence clause of `IsExtSeq` at `κ₀ → sκ`!
  obtain ⟨u, hu⟩ := vat_ex hM hηsO
  obtain ⟨h, hgood, hh_p⟩ := j_restrict_goodEmb hM hu
  obtain ⟨_, hηκ_lt_ηs, hno_sκ, _⟩ := he_s κ₀ sκ ηκ ηs hκ_lt_sκ hsκ hηκ hηs
  have hγ₀u : MemZ γ₀ u := ord_sub_vat hM hu γ₀ (hηsO.1 ηκ hηκ_lt_ηs γ₀ hγ₀_lt_ηκ)
  have hηκu : MemZ ηκ u := ord_sub_vat hM hu ηκ hηκ_lt_ηs
  exact hno_sκ ⟨jApp ηs, h, hgood, (hh_p γ₀ γ₀).mpr ⟨hγ₀u, hjγ₀.symm⟩,
    jApp ηκ, (hh_p ηκ (jApp ηκ)).mpr ⟨hηκu, rfl⟩, hηs_lt_jηκ⟩

private lemma gammaExt_upward {γ η₀ η : M} (h0 : IsGammaExt γ η₀) (hη : IsOrdZ η)
    (hle : MemZ η₀ η ∨ η₀ = η) : IsGammaExt γ η := by
  obtain ⟨hη₀, hγη₀, hext⟩ := h0
  have hγη : MemZ γ η := by
    rcases hle with hlt | rfl
    · exact hη.1 η₀ hlt γ hγη₀
    · exact hγη₀
  refine ⟨hη, hγη, fun ν hν hην => ?_⟩
  have hη₀ν : MemZ η₀ ν := by
    rcases hle with hlt | rfl
    · exact hν.1 η hην η₀ hlt
    · exact hην
  obtain ⟨ν', h, hgood, hfixγ, η₀', hhη₀, hνη₀'⟩ := hext ν hν hη₀ν
  have ⟨_, _, u, u', hu, _, hBasic, _, _, _⟩ := hgood
  have hηu : MemZ η u := ord_sub_vat hM hu η hην
  have hη₀u : MemZ η₀ u := ord_sub_vat hM hu η₀ hη₀ν
  obtain ⟨η', _, hhη⟩ := hBasic.1.1 η hηu
  have hη'Ord : IsOrdZ η' := hBasic.2.2.2.1 η η' hηu hhη hη
  refine ⟨ν', h, hgood, hfixγ, η', hhη, ?_⟩
  rcases hle with hlt | rfl
  · exact hη'Ord.1 η₀' ((hBasic.2.1 η₀ η η₀' η' hη₀u hηu hhη₀ hhη).mp hlt) ν hνη₀'
  · exact (hBasic.1.2 η₀ η₀' η' hη₀u hhη₀ hhη) ▸ hνη₀'


/-- For a good embedding `h : V_ν → V_{ν'}` fixing the ordinal `γ ∈ V_ν`, every `ζ ∈ γ` satisfies
`ζ ≤ h(ζ) ∈ γ`. -/
private lemma goodEmb_ord_le {h ν u u' γ : M} (hu : IsVAtZ u ν) (hBasic : GoodEmbBasic h u u')
    (hγOrd : IsOrdZ γ) (hγu : MemZ γ u) (hfix : PairInZ h γ γ) :
    ∀ ζ : M, MemZ ζ γ → ∃ hζ : M, MemZ hζ γ ∧ PairInZ h ζ hζ ∧ (MemZ ζ hζ ∨ ζ = hζ) := by
  let ltF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 20 0)
  have hSafe : SafeJ ltF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  let env : ℕ → M := Function.update (fun _ => h) 1 h
  obtain ⟨B, hB⟩ := ax_sepJ hM ltF 0 (by omega) hSafe γ env
  have hB_m : ∀ ζ : M, MemZ ζ B ↔ MemZ ζ γ ∧ ∃ hζ : M, PairInZ h ζ hζ ∧ MemZ hζ ζ := fun ζ => by
    rw [hB ζ]
    refine and_congr_right fun _ => ?_
    simp only [ltF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
    simp
  have hno_down : ∀ ζ hζ : M, MemZ ζ γ → PairInZ h ζ hζ → ¬ MemZ hζ ζ := by
    intro ζ₀ hζ₀ hζ₀γ hhζ₀ hlt₀
    obtain ⟨ζ, hζB, hmin⟩ := ax_found hM B ⟨ζ₀, (hB_m ζ₀).mpr ⟨hζ₀γ, hζ₀, hhζ₀, hlt₀⟩⟩
    obtain ⟨hζγ, hζ, hhζ, hlt⟩ := (hB_m ζ).mp hζB
    have hhζγ : MemZ hζ γ := hγOrd.1 ζ hζγ hζ hlt
    have hζu : MemZ ζ u := vat_trans hM hu γ hγu ζ hζγ
    have hhζu : MemZ hζ u := vat_trans hM hu γ hγu hζ hhζγ
    obtain ⟨hh2, _, hhhζ⟩ := hBasic.1.1 hζ hhζu
    have hlt2 : MemZ hh2 hζ := (hBasic.2.1 hζ ζ hh2 hζ hhζu hζu hhhζ hhζ).mp hlt
    exact hmin hζ ⟨hlt, (hB_m hζ).mpr ⟨hhζγ, hh2, hhhζ, hlt2⟩⟩
  intro ζ hζγ
  have hζu : MemZ ζ u := vat_trans hM hu γ hγu ζ hζγ
  obtain ⟨hζ, _, hhζ⟩ := hBasic.1.1 ζ hζu
  have hhζγ : MemZ hζ γ := (hBasic.2.1 ζ γ hζ γ hζu hγu hhζ hfix).mp hζγ
  have hle : MemZ ζ hζ ∨ ζ = hζ := by
    rcases ord_trichotomy hM (ord_mem hγOrd hζγ) (ord_mem hγOrd hhζγ) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 (hno_down ζ hζ hζγ hhζ)
  exact ⟨hζ, hhζγ, hhζ, hle⟩

/-! ### Part 5: Cumulative rank, Corollary 2.5, derived filter, and Wellordered Collection -/

/-- Every set in `M` belongs to some level `V_ρ` of the cumulative hierarchy. -/
private lemma exists_rank_of_set [Nonempty M] (X : M) :
    ∃ ρ v : M, IsOrdZ ρ ∧ IsVAtZ v ρ ∧ MemZ X v := by
  obtain ⟨w, _, _, _, hcrit, _, _, _, _, _, _, _, _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hw : IsOmegaZ w := hcrit.1
  let stepU : M → M := fun y => (ax_union hM y).choose
  have hstepU : ∀ y : M, IsUnionZ (stepU y) y := fun y => (ax_union hM y).choose_spec
  let stepF : SFormulaJ := incl.onBoundedFormula (isUnionF 24 23)
  have hStepSafe : StepSafeJ stepF :=
    bandJ_of_band (band_isUnionF (Or.inl (by omega)) (Or.inl (by omega)))
  have hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = stepU y₁ := by
    intro v y₁ y₂
    simp only [stepF, realize_onBoundedFormula_formula,
      r_isUnionF (a := 24) (x := 23) _ (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (23 : ℕ) ≠ 24)]
    constructor
    · intro h; exact ax_ext hM y₂ (stepU y₁) fun z => (h z).trans (hstepU y₁ z).symm
    · rintro rfl; exact hstepU y₁
  obtain ⟨sx, hsx⟩ := exists_sing hM X
  obtain ⟨f, hf_tot, hf_fun, hf_0, hf_s⟩ := omega_recJ hM hw stepF hStepSafe stepU hstep_r sx
  let valF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepVal : StepSafeJ valF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨F, hF⟩ := ax_repl_exactJ hM valF hStepVal w (Function.update (fun _ => f) 2 f) (fun n hnw => by
    obtain ⟨y, hy⟩ := hf_tot n hnw
    refine ⟨y, ?_, fun y' hy' => hf_fun n y' y hnw ?_ hy⟩
    · simpa [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hy
    · simpa [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hy')
  have hF_m : ∀ y : M, MemZ y F ↔ ∃ n : M, MemZ n w ∧ PairInZ f n y := fun y => by
    rw [hF y]
    refine exists_congr fun n => and_congr_right fun _ => ?_
    simp [valF, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  obtain ⟨tc, htc⟩ := ax_union hM F
  have hXtc : MemZ X tc := by
    obtain ⟨e, he, hew⟩ := hw.1.1
    exact (htc X).mpr ⟨sx, (hF_m sx).mpr ⟨e, hew, hf_0 e he⟩, (hsx X).mpr rfl⟩
  have htcTrans : IsTransZ tc := by
    intro y hytc z hzy
    obtain ⟨fn, hfnF, hyfn⟩ := (htc y).mp hytc
    obtain ⟨n, hnw, hfn⟩ := (hF_m fn).mp hfnF
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨fsn, hfsn⟩ := hf_tot sn hsnw
    have hfsn_eq : fsn = stepU fn := hf_s n sn fn fsn hnw hsn hfn hfsn
    have hzfsn : MemZ z fsn := hfsn_eq ▸ (hstepU fn z).mpr ⟨y, hyfn, hzy⟩
    exact (htc z).mpr ⟨fsn, (hF_m fsn).mpr ⟨sn, hsnw, hfsn⟩, hzfsn⟩
  let badF : SFormulaJ :=
    ∼(exJ 20 (exJ 21 (incl.onBoundedFormula (isOrdF 20) ⊓ incl.onBoundedFormula (isVAtF 21 20) ⊓ memJ 0 21)))
  have hSafeB : SafeJ badF :=
    bandJ_not (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
      (bandJ_of_band (band_isVAtF (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨Bad, hBad⟩ := ax_sepJ hM badF 0 (by omega) hSafeB tc (fun _ => tc)
  have hBad_m : ∀ y : M, MemZ y Bad ↔
      MemZ y tc ∧ ¬ ∃ ρ v : M, IsOrdZ ρ ∧ IsVAtZ v ρ ∧ MemZ y v := fun y => by
    rw [hBad y]
    refine and_congr_right fun _ => ?_
    simp only [badF, Formula.realize_not, realize_exJ, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_isOrdF (α := 20) _ (Or.inl (by omega)),
      r_isVAtF (u := 21) (α := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), and_assoc]
  by_contra hnoX
  have hBad_ne : ∃ y : M, MemZ y Bad := ⟨X, (hBad_m X).mpr ⟨hXtc, hnoX⟩⟩
  obtain ⟨y, hyBad, hmin⟩ := ax_found hM Bad hBad_ne
  obtain ⟨hytc, hyno⟩ := (hBad_m y).mp hyBad
  have hy_sub : ∀ z : M, MemZ z y → ∃ ρ v : M, IsOrdZ ρ ∧ IsVAtZ v ρ ∧ MemZ z v := by
    intro z hzy
    by_contra hnoz
    exact hmin z ⟨hzy, (hBad_m z).mpr ⟨htcTrans y hytc z hzy, hnoz⟩⟩
  let colF : SFormulaJ :=
    exJ 21 (incl.onBoundedFormula (isOrdF 1) ⊓ incl.onBoundedFormula (isVAtF 21 1) ⊓ memJ 0 21)
  have hSafeCol : SafeJ colF :=
    bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
      (bandJ_of_band (band_isVAtF (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  have hcol_r : ∀ z ρ : M, Formula.Realize colF (Function.update (Function.update (fun _ => y) 0 z) 1 ρ) ↔
      IsOrdZ ρ ∧ ∃ v : M, IsVAtZ v ρ ∧ MemZ z v := fun z ρ => by
    simp only [colF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isOrdF (α := 1) _ (Or.inl (by omega)),
      r_isVAtF (u := 21) (α := 1) _ (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), and_assoc]
    constructor
    · rintro ⟨v, h1, h2, h3⟩; exact ⟨h1, v, h2, h3⟩
    · rintro ⟨h1, v, h2, h3⟩; exact ⟨v, h1, h2, h3⟩
  obtain ⟨B, hB⟩ := ax_collJ hM colF 0 1 (by omega) (by omega) (by omega) hSafeCol y (fun _ => y)
    (fun z hzy => by obtain ⟨ρ, v, hρ, hv, hzv⟩ := hy_sub z hzy; exact ⟨ρ, (hcol_r z ρ).mpr ⟨hρ, v, hv, hzv⟩⟩)
  let ordF0 : SFormulaJ := incl.onBoundedFormula (isOrdF 0)
  have hSafeOrd0 : SafeJ ordF0 := bandJ_of_band (band_isOrdF (Or.inl (by omega)))
  obtain ⟨Bo, hBo⟩ := ax_sepJ hM ordF0 0 (by omega) hSafeOrd0 B (fun _ => B)
  have hBo_m : ∀ α : M, MemZ α Bo ↔ MemZ α B ∧ IsOrdZ α := fun α => by
    rw [hBo α]; simp [ordF0, realize_onBoundedFormula_formula, r_isOrdF (α := 0) _ (Or.inl (by omega))]
  obtain ⟨μ, hμ⟩ := ax_union hM Bo
  have hμOrd : IsOrdZ μ := ord_union (fun α hα => ((hBo_m α).mp hα).2) hμ
  obtain ⟨sμ, hsμ⟩ := exists_succ hM μ
  have hsμOrd : IsOrdZ sμ := ord_succ hμOrd hsμ
  obtain ⟨vμ, hvμ⟩ := vat_ex hM hμOrd
  obtain ⟨vsμ, hvsμ⟩ := vat_ex hM hsμOrd
  have hy_sub_vμ : SubZ y vμ := by
    intro z hzy
    obtain ⟨ρ, hρB, hρcol⟩ := hB z hzy
    obtain ⟨hρOrd, vρ, hvρ, hzvρ⟩ := (hcol_r z ρ).mp hρcol
    have hρ_sub_μ : SubZ ρ μ := fun t ht => (hμ t).mpr ⟨ρ, (hBo_m ρ).mpr ⟨hρB, hρOrd⟩, ht⟩
    exact vat_mono hM hρOrd hμOrd (ord_le_of_sub hM hρOrd hμOrd hρ_sub_μ) hvρ hvμ z hzvρ
  exact hyno ⟨sμ, vsμ, hsμOrd, hvsμ, (vat_step hM hμOrd hsμ hvμ hvsμ y).mpr hy_sub_vμ⟩

/-- Pure-`ZF(j)` version of Goldberg (2021) Corollary 2.5: for every ordinal `κ`, there is a limit
ordinal `η > max(κ, ω)` such that every `γ ∈ η` satisfies `IsGammaExt γ η`. -/
private lemma exists_almost_ext [Nonempty M] {κ w : M} (hκ : IsOrdZ κ) (hw : IsOmegaZ w) :
    ∃ η : M, IsLimOrdZ η ∧ MemZ κ η ∧ MemZ w η ∧ ∀ γ : M, MemZ γ η → IsGammaExt γ η := by
  let IsLeastExt (γ μ : M) : Prop := IsGammaExt γ μ ∧ ∀ μ' : M, MemZ μ' μ → ¬ IsGammaExt γ μ'
  have hleast_ex : ∀ γ : M, IsOrdZ γ → ∃ μ : M, IsLeastExt γ μ := by
    intro γ hγ
    obtain ⟨η₀, hη₀⟩ := exists_gamma_ext hM hγ
    obtain ⟨sη, hsη⟩ := exists_succ hM η₀
    have hsηOrd : IsOrdZ sη := ord_succ hη₀.1 hsη
    let ext0F : SFormulaJ := incl.onBoundedFormula (isGammaExtF 1 0)
    have hSafeE0 : SafeJ ext0F :=
      bandJ_of_band (band_isGammaExtF (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨S, hS⟩ := ax_sepJ hM ext0F 0 (by omega) hSafeE0 sη (Function.update (fun _ => γ) 1 γ)
    have hS_m : ∀ μ : M, MemZ μ S ↔ MemZ μ sη ∧ IsGammaExt γ μ := fun μ => by
      rw [hS μ]
      refine and_congr_right fun _ => ?_
      simp [ext0F, realize_onBoundedFormula_formula,
        r_isGammaExtF (γ := 1) (η := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
    obtain ⟨μ, hμS, hmin⟩ := ax_found hM S ⟨η₀, (hS_m η₀).mpr ⟨(hsη η₀).mpr (Or.inr rfl), hη₀⟩⟩
    obtain ⟨hμsη, hμext⟩ := (hS_m μ).mp hμS
    exact ⟨μ, hμext, fun μ' hμ'μ hμ'ext => hmin μ' ⟨hμ'μ, (hS_m μ').mpr ⟨hsηOrd.1 μ hμsη μ' hμ'μ, hμ'ext⟩⟩⟩
  have hleast_uniq : ∀ γ μ₁ μ₂ : M, IsLeastExt γ μ₁ → IsLeastExt γ μ₂ → μ₁ = μ₂ := by
    intro γ μ₁ μ₂ h1 h2
    rcases ord_trichotomy hM h1.1.1 h2.1.1 with hlt | heq | hgt
    · exact absurd h1.1 (h2.2 μ₁ hlt)
    · exact heq
    · exact absurd h2.1 (h1.2 μ₂ hgt)
  let leastExtF (g m : ℕ) : SFormula :=
    isGammaExtF g m ⊓ all 50 (mem 50 m ⟹ ∼(isGammaExtF g 50))
  have hBandLE : ∀ {g m : ℕ}, g < 100 → m < 100 → Band 100 (leastExtF g m) := fun {g m} hg hm =>
    band_inf (band_isGammaExtF (Or.inl hg) (Or.inl hm))
      (band_all (band_imp (band_mem (Or.inl (by omega)) (Or.inl hm))
        (band_not (band_isGammaExtF (Or.inl hg) (Or.inl (by omega))))))
  have hr_leastExt : ∀ (v : ℕ → M) (g m : ℕ), g < 100 → m < 100 → g ≠ 50 → m ≠ 50 →
      (Formula.Realize (leastExtF g m) v ↔ IsLeastExt (v g) (v m)) := fun v g m hg hm hg50 hm50 => by
    simp only [leastExtF, IsLeastExt, Formula.realize_inf, realize_all, Formula.realize_imp,
      Formula.realize_not, realize_mem,
      r_isGammaExtF (γ := g) (η := m) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_isGammaExtF (γ := g) (η := 50) _ (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne hg50, Function.update_of_ne hm50]
  have hstep_ex : ∀ α : M, IsOrdZ α →
      ∃ β u : M,
        (∀ z : M, MemZ z u ↔ MemZ z α ∨ ∃ γ μ : M, MemZ γ α ∧ IsLeastExt γ μ ∧ MemZ z μ) ∧
        IsSuccZ β u ∧ IsOrdZ u ∧ IsOrdZ β := by
    intro α hα
    let repF : SFormulaJ := incl.onBoundedFormula (leastExtF 0 1)
    have hStepRep : StepSafeJ repF := bandJ_of_band (hBandLE (by omega) (by omega))
    obtain ⟨R, hR⟩ := ax_repl_exactJ hM repF hStepRep α (fun _ => α) (fun γ hγα => by
      obtain ⟨μ, hμ⟩ := hleast_ex γ (ord_mem hα hγα)
      refine ⟨μ, ?_, fun μ' hμ' => hleast_uniq γ μ' μ ?_ hμ⟩
      · simpa [repF, realize_onBoundedFormula_formula,
          hr_leastExt _ 0 1 (by omega) (by omega) (by omega) (by omega)] using hμ
      · simpa [repF, realize_onBoundedFormula_formula,
          hr_leastExt _ 0 1 (by omega) (by omega) (by omega) (by omega)] using hμ')
    have hR_m : ∀ μ : M, MemZ μ R ↔ ∃ γ : M, MemZ γ α ∧ IsLeastExt γ μ := fun μ => by
      rw [hR μ]
      refine exists_congr fun γ => and_congr_right fun _ => ?_
      simp [repF, realize_onBoundedFormula_formula,
        hr_leastExt _ 0 1 (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨U, hU⟩ := ax_union hM R
    have hUOrd : IsOrdZ U := ord_union (fun μ hμR => by
      obtain ⟨_, _, hle⟩ := (hR_m μ).mp hμR; exact hle.1.1) hU
    obtain ⟨u, hu⟩ := exists_bunion hM α U
    have huOrd : IsOrdZ u := by
      rcases ord_trichotomy hM hα hUOrd with hlt | rfl | hgt
      · have heq : u = U := ax_ext hM u U fun z => by
          rw [hu z]; exact ⟨fun h => h.elim (hUOrd.1 α hlt z) id, Or.inr⟩
        exact heq ▸ hUOrd
      · have heq : u = α := ax_ext hM u α fun z => by rw [hu z]; exact ⟨fun h => h.elim id id, Or.inl⟩
        exact heq ▸ hα
      · have heq : u = α := ax_ext hM u α fun z => by
          rw [hu z]; exact ⟨fun h => h.elim id (hα.1 U hgt z), Or.inl⟩
        exact heq ▸ hα
    obtain ⟨β, hβ⟩ := exists_succ hM u
    refine ⟨β, u, fun z => ?_, hβ, huOrd, ord_succ huOrd hβ⟩
    rw [hu z, hU z]
    refine or_congr_right ?_
    constructor
    · rintro ⟨μ, hμR, hzμ⟩; obtain ⟨γ, hγα, hle⟩ := (hR_m μ).mp hμR; exact ⟨γ, μ, hγα, hle, hzμ⟩
    · rintro ⟨γ, μ, hγα, hle, hzμ⟩; exact ⟨μ, (hR_m μ).mpr ⟨γ, hγα, hle⟩, hzμ⟩
  let stepFn : M → M := fun α => @dite _ (IsOrdZ α) (Classical.propDecidable _) (fun h => (hstep_ex α h).choose) (fun _ => α)
  have hstepFn_spec : ∀ α : M, (h : IsOrdZ α) →
      ∃ u : M,
        (∀ z : M, MemZ z u ↔ MemZ z α ∨ ∃ γ μ : M, MemZ γ α ∧ IsLeastExt γ μ ∧ MemZ z μ) ∧
        IsSuccZ (stepFn α) u ∧ IsOrdZ u ∧ IsOrdZ (stepFn α) := fun α h => by
    simp only [stepFn, dif_pos h]; exact (hstep_ex α h).choose_spec
  let stepBodyF : SFormula :=
    ex 51 (all 52 (mem 52 51 ⇔ (mem 52 23 ⊔ ex 53 (mem 53 23 ⊓ ex 54 (leastExtF 53 54 ⊓ mem 52 54)))) ⊓
      isSucc 24 51)
  let stepF : SFormulaJ :=
    (incl.onBoundedFormula (isOrdF 23) ⟹ incl.onBoundedFormula stepBodyF) ⊓
    (∼(incl.onBoundedFormula (isOrdF 23)) ⟹ eqJ 24 23)
  have hStepSafe : StepSafeJ stepF :=
    bandJ_inf
      (bandJ_imp (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
        (bandJ_of_band (band_ex (band_inf
          (band_all (band_iff (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
            (band_sup (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
              (band_ex (band_inf (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
                (band_ex (band_inf (hBandLE (by omega) (by omega))
                  (band_mem (Or.inl (by omega)) (Or.inl (by omega))))))))))
          (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))))
      (bandJ_imp (bandJ_not (bandJ_of_band (band_isOrdF (Or.inl (by omega)))))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
  have hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = stepFn y₁ := by
    intro v y₁ y₂
    simp only [stepF, stepBodyF, Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
      realize_eqJ, realize_onBoundedFormula_formula, realize_ex, realize_all, Formula.realize_iff,
      Formula.realize_sup, realize_mem,
      r_isOrdF (α := 23) _ (Or.inl (by omega)),
      r_isSucc (s := 24) (z := 51) _ (by omega) (by omega),
      hr_leastExt _ 53 54 (by omega) (by omega) (by omega) (by omega),
      Function.update_self,
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 51),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 52),
      Function.update_of_ne (by omega : (23 : ℕ) ≠ 53),
      Function.update_of_ne (by omega : (24 : ℕ) ≠ 51),
      Function.update_of_ne (by omega : (51 : ℕ) ≠ 52),
      Function.update_of_ne (by omega : (52 : ℕ) ≠ 53),
      Function.update_of_ne (by omega : (52 : ℕ) ≠ 54)]
    by_cases hO : IsOrdZ y₁
    · obtain ⟨u₀, hu₀, hβ₀, _, _⟩ := hstepFn_spec y₁ hO
      constructor
      · intro h
        obtain ⟨u, hu, hy₂u⟩ := h.1 hO
        have hu_eq : u = u₀ := ax_ext hM u u₀ fun z => by
          rw [hu z, hu₀ z]
          refine or_congr_right ?_
          constructor
          · rintro ⟨γ, hγ, μ, hle, hz⟩; exact ⟨γ, μ, hγ, hle, hz⟩
          · rintro ⟨γ, μ, hγ, hle, hz⟩; exact ⟨γ, hγ, μ, hle, hz⟩
        exact succ_uniq hM (hu_eq ▸ hy₂u) hβ₀
      · rintro rfl
        refine ⟨fun _ => ⟨u₀, fun z => ?_, hβ₀⟩, fun hno => absurd hO hno⟩
        rw [hu₀ z]
        refine or_congr_right ?_
        constructor
        · rintro ⟨γ, μ, hγ, hle, hz⟩; exact ⟨γ, hγ, μ, hle, hz⟩
        · rintro ⟨γ, hγ, μ, hle, hz⟩; exact ⟨γ, μ, hγ, hle, hz⟩
    · simp [stepFn, hO]
  -- Start at `a₀ = succ (max κ w)` so `κ ∈ a₀` and `w ∈ a₀`.
  obtain ⟨m, hmOrd, hκm, hwm⟩ := ord_bunion hM hκ (omega_ord hM hw)
  obtain ⟨a₀, ha₀⟩ := exists_succ hM m
  have ha₀Ord : IsOrdZ a₀ := ord_succ hmOrd ha₀
  have hκ_lt_a₀ : MemZ κ a₀ := (ha₀ κ).mpr hκm
  have hw_lt_a₀ : MemZ w a₀ := (ha₀ w).mpr hwm
  obtain ⟨f, hf_tot, hf_fun, hf_0, hf_s⟩ := omega_recJ hM hw stepF hStepSafe stepFn hstep_r a₀
  -- Every `f(n)` (`n ∈ w`) is an ordinal by `omega_indJ`.
  let ordValF : SFormulaJ :=
    allJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⟹ incl.onBoundedFormula (isOrdF 20))
  have hSafeOV : SafeJ ordValF :=
    bandJ_allJ (bandJ_imp
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_isOrdF (Or.inl (by omega)))))
  have hov_r : ∀ n : M, Formula.Realize ordValF (Function.update (Function.update (fun _ => f) 2 f) 0 n) ↔
      ∀ y : M, PairInZ f n y → IsOrdZ y := fun n => by
    simp only [ordValF, realize_allJ, Formula.realize_imp, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isOrdF (α := 20) _ (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20)]
  have hf_ord : ∀ n y : M, MemZ n w → PairInZ f n y → IsOrdZ y := by
    intro n y hnw hny
    refine (hov_r n).mp (omega_indJ hM hw ordValF 0 (by omega) hSafeOV
      (Function.update (fun _ => f) 2 f) ?_ ?_ n hnw) y hny
    · intro e he
      refine (hov_r e).mpr fun y₀ hy₀ => ?_
      obtain ⟨e', he', he'w⟩ := hw.1.1
      have heeq : e = e' := emp_uniq hM he he'
      have hy0eq : y₀ = a₀ := hf_fun e y₀ a₀ (heeq ▸ he'w) hy₀ (hf_0 e he)
      exact hy0eq ▸ ha₀Ord
    · intro k s hkw hs ih
      have ih' := (hov_r k).mp ih
      refine (hov_r s).mpr fun y₂ hy₂ => ?_
      obtain ⟨y₁, hy₁⟩ := hf_tot k hkw
      have hy₁Ord : IsOrdZ y₁ := ih' y₁ hy₁
      have hy₂eq : y₂ = stepFn y₁ := hf_s k s y₁ y₂ hkw hs hy₁ hy₂
      exact hy₂eq ▸ (hstepFn_spec y₁ hy₁Ord).choose_spec.2.2.2
  -- Collect `R = {f(n) | n ∈ w}` and set `η = ⋃ R`.
  let valF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepVal : StepSafeJ valF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨R, hR⟩ := ax_repl_exactJ hM valF hStepVal w (Function.update (fun _ => f) 2 f) (fun n hnw => by
    obtain ⟨y, hy⟩ := hf_tot n hnw
    refine ⟨y, ?_, fun y' hy' => hf_fun n y' y hnw ?_ hy⟩
    · simpa [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hy
    · simpa [valF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hy')
  have hR_m : ∀ y : M, MemZ y R ↔ ∃ n : M, MemZ n w ∧ PairInZ f n y := fun y => by
    rw [hR y]
    refine exists_congr fun n => and_congr_right fun _ => ?_
    simp [valF, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  obtain ⟨η, hη⟩ := ax_union hM R
  have hηOrd : IsOrdZ η := ord_union (fun y hyR => by
    obtain ⟨n, hnw, hny⟩ := (hR_m y).mp hyR; exact hf_ord n y hnw hny) hη
  obtain ⟨e0, he0, he0w⟩ := hw.1.1
  have ha₀R : MemZ a₀ R := (hR_m a₀).mpr ⟨e0, he0w, hf_0 e0 he0⟩
  have hκη : MemZ κ η := (hη κ).mpr ⟨a₀, ha₀R, hκ_lt_a₀⟩
  have hwη : MemZ w η := (hη w).mpr ⟨a₀, ha₀R, hw_lt_a₀⟩
  have hηLim : IsLimOrdZ η := by
    refine ⟨hηOrd, ⟨κ, hκη⟩, fun γ hγη => ?_⟩
    obtain ⟨fn, hfnR, hγfn⟩ := (hη γ).mp hγη
    obtain ⟨n, hnw, hfn⟩ := (hR_m fn).mp hfnR
    have hfnOrd : IsOrdZ fn := hf_ord n fn hnw hfn
    obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
    obtain ⟨fsn, hfsn⟩ := hf_tot sn hsnw
    have hfsn_eq : fsn = stepFn fn := hf_s n sn fn fsn hnw hsn hfn hfsn
    obtain ⟨u, hu, hβ, huOrd, _⟩ := hstepFn_spec fn hfnOrd
    have hfn_le_u : MemZ fn u ∨ fn = u := ord_le_of_sub hM hfnOrd huOrd (fun z hz => (hu z).mpr (Or.inl hz))
    have hfn_lt_fsn : MemZ fn fsn := by
      rw [hfsn_eq]
      exact (hβ fn).mpr hfn_le_u
    obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    have hsγ_le_fn : MemZ sγ fn ∨ sγ = fn := ord_succ_le_of_lt hM (ord_mem hfnOrd hγfn) hfnOrd hsγ hγfn
    have hsγ_lt_fsn : MemZ sγ fsn := by
      rcases hsγ_le_fn with hlt | rfl
      · exact (hf_ord sn fsn hsnw hfsn).1 fn hfn_lt_fsn sγ hlt
      · exact hfn_lt_fsn
    exact ⟨sγ, hsγ, (hη sγ).mpr ⟨fsn, (hR_m fsn).mpr ⟨sn, hsnw, hfsn⟩, hsγ_lt_fsn⟩⟩
  refine ⟨η, hηLim, hκη, hwη, fun γ hγη => ?_⟩
  obtain ⟨fn, hfnR, hγfn⟩ := (hη γ).mp hγη
  obtain ⟨n, hnw, hfn⟩ := (hR_m fn).mp hfnR
  have hfnOrd : IsOrdZ fn := hf_ord n fn hnw hfn
  obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
  obtain ⟨fsn, hfsn⟩ := hf_tot sn hsnw
  have hfsn_eq : fsn = stepFn fn := hf_s n sn fn fsn hnw hsn hfn hfsn
  obtain ⟨u, hu, hβ, huOrd, _⟩ := hstepFn_spec fn hfnOrd
  obtain ⟨μ, hμ⟩ := hleast_ex γ (ord_mem hfnOrd hγfn)
  have hμ_sub_u : SubZ μ u := fun z hz => (hu z).mpr (Or.inr ⟨γ, μ, hγfn, hμ, hz⟩)
  have hμ_lt_fsn : MemZ μ fsn := by
    rw [hfsn_eq]
    exact (hβ μ).mpr (ord_le_of_sub hM hμ.1.1 huOrd hμ_sub_u)
  have hμ_lt_η : MemZ μ η := (hη μ).mpr ⟨fsn, (hR_m fsn).mpr ⟨sn, hsnw, hfsn⟩, hμ_lt_fsn⟩
  exact gammaExt_upward hM hμ.1 hηOrd (Or.inl hμ_lt_η)

private lemma vat_kpair_mem_lim {α u x y p : M} (hα : IsLimOrdZ α) (hu : IsVAtZ u α)
    (hx : MemZ x u) (hy : MemZ y u) (hp : IsPairZ p x y) : MemZ p u := by
  obtain ⟨β₁, hβ₁α, v₁, hv₁, hxv₁⟩ := (vat_mem_iff hM hu).mp hx
  obtain ⟨β₂, hβ₂α, v₂, hv₂, hyv₂⟩ := (vat_mem_iff hM hu).mp hy
  have hβ₁O : IsOrdZ β₁ := ord_mem hα.1 hβ₁α
  have hβ₂O : IsOrdZ β₂ := ord_mem hα.1 hβ₂α
  obtain ⟨β, hβα, hβO, h1, h2⟩ : ∃ β : M, MemZ β α ∧ IsOrdZ β ∧ (MemZ β₁ β ∨ β₁ = β) ∧ (MemZ β₂ β ∨ β₂ = β) := by
    rcases ord_trichotomy hM hβ₁O hβ₂O with hlt | rfl | hgt
    · exact ⟨β₂, hβ₂α, hβ₂O, Or.inl hlt, Or.inr rfl⟩
    · exact ⟨β₁, hβ₁α, hβ₁O, Or.inr rfl, Or.inr rfl⟩
    · exact ⟨β₁, hβ₁α, hβ₁O, Or.inr rfl, Or.inl hgt⟩
  obtain ⟨s1, hs1, hs1α⟩ := hα.2.2 β hβα
  obtain ⟨s2, hs2, hs2α⟩ := hα.2.2 s1 hs1α
  obtain ⟨s3, hs3, hs3α⟩ := hα.2.2 s2 hs2α
  obtain ⟨vb, hvb⟩ := vat_ex hM hβO
  obtain ⟨vs1, hvs1⟩ := vat_ex hM (ord_succ hβO hs1)
  obtain ⟨vs2, hvs2⟩ := vat_ex hM (ord_succ (ord_succ hβO hs1) hs2)
  obtain ⟨vs3, hvs3⟩ := vat_ex hM (ord_succ (ord_succ (ord_succ hβO hs1) hs2) hs3)
  have hxs1 : MemZ x vs1 := (vat_step hM hβO hs1 hvb hvs1 x).mpr (fun z hz => vat_mono hM hβ₁O hβO h1 hv₁ hvb z (hxv₁ z hz))
  have hys1 : MemZ y vs1 := (vat_step hM hβO hs1 hvb hvs1 y).mpr (fun z hz => vat_mono hM hβ₂O hβO h2 hv₂ hvb z (hyv₂ z hz))
  have hps3 : MemZ p vs3 := vat_kpair_mem hM (ord_succ hβO hs1) hs2 hs3 hvs1 hvs2 hvs3 hxs1 hys1 hp
  exact vat_mono hM (ord_mem hα.1 hs3α) hα.1 (Or.inl hs3α) hvs3 hu p hps3

/-- Derived `γ`-descendingly closed fine filter `W` on `P = 𝒫(L)` containing the union-closure
set `C = {σ ⊆ L | ⋃ σ ∈ L}`, obtained directly from `IsGammaExt γ η` without internal satisfaction. -/
private lemma exists_coll_filter [Nonempty M] {η v γ X L P P2 C : M}
    (hηLim : IsLimOrdZ η) (hv : IsVAtZ v η) (hγExt : IsGammaExt γ η)
    (hL : ∀ τ : M, MemZ τ L ↔ SubZ τ X ∧ ∃ g : M, IsPartSurjZ g v τ)
    (hP : IsPowZ P L) (hP2 : IsPowZ P2 P)
    (hC : ∀ σ : M, MemZ σ C ↔ SubZ σ L ∧ ∃ a : M, IsUnionZ a σ ∧ MemZ a L) :
    ∃ W : M,
      SubZ W P2 ∧
      (∀ A : M, MemZ A W → ∃ σ : M, MemZ σ A) ∧
      (∀ A B : M, MemZ A W → SubZ A B → SubZ B P → MemZ B W) ∧
      (∀ A B I : M, MemZ A W → MemZ B W → (∀ z : M, MemZ z I ↔ MemZ z A ∧ MemZ z B) → MemZ I W) ∧
      (∀ τ A : M, MemZ τ L → (∀ σ : M, MemZ σ A ↔ SubZ σ L ∧ MemZ τ σ) → MemZ A W) ∧
      (∀ F I : M, IsFunZ F γ P2 →
        (∀ p : M, MemZ p F → ∃ ξ A : M, MemZ ξ γ ∧ MemZ A P2 ∧ IsPairZ p ξ A) →
        (∀ ξ A : M, MemZ ξ γ → PairInZ F ξ A → MemZ A W) →
        (∀ ξ₁ ξ₂ A₁ A₂ : M, MemZ ξ₁ γ → MemZ ξ₂ γ → MemZ ξ₁ ξ₂ →
          PairInZ F ξ₁ A₁ → PairInZ F ξ₂ A₂ → SubZ A₂ A₁) →
        (∀ z : M, MemZ z I ↔ MemZ z P ∧ ∀ ξ A : M, MemZ ξ γ → PairInZ F ξ A → MemZ z A) →
        MemZ I W) ∧
      MemZ C W := by
  have hγOrd : IsOrdZ γ := ord_mem hηLim.1 hγExt.2.1
  obtain ⟨ρ, vρ, hρOrd, hvρ, hXvρ⟩ := exists_rank_of_set hM X
  obtain ⟨α₀, hα₀O, hη_le_α₀, hρ_le_α₀⟩ := ord_bunion hM hηLim.1 hρOrd
  obtain ⟨s1, hs1⟩ := exists_succ hM α₀; have hs1O : IsOrdZ s1 := ord_succ hα₀O hs1
  obtain ⟨s2, hs2⟩ := exists_succ hM s1; have hs2O : IsOrdZ s2 := ord_succ hs1O hs2
  obtain ⟨s3, hs3⟩ := exists_succ hM s2; have hs3O : IsOrdZ s3 := ord_succ hs2O hs3
  obtain ⟨s4, hs4⟩ := exists_succ hM s3; have hs4O : IsOrdZ s4 := ord_succ hs3O hs4
  obtain ⟨s5, hs5⟩ := exists_succ hM s4; have hs5O : IsOrdZ s5 := ord_succ hs4O hs5
  obtain ⟨s6, hs6⟩ := exists_succ hM s5; have hs6O : IsOrdZ s6 := ord_succ hs5O hs6
  obtain ⟨v0, hv0⟩ := vat_ex hM hα₀O
  obtain ⟨v1, hv1⟩ := vat_ex hM hs1O
  obtain ⟨v2, hv2⟩ := vat_ex hM hs2O
  obtain ⟨v3, hv3⟩ := vat_ex hM hs3O
  obtain ⟨v4, hv4⟩ := vat_ex hM hs4O
  obtain ⟨v5, hv5⟩ := vat_ex hM hs5O
  obtain ⟨v6, hv6⟩ := vat_ex hM hs6O
  -- Chain of inclusions among `s1..s6` and `v0..v6`.
  have h01 : MemZ α₀ s1 := (hs1 α₀).mpr (Or.inr rfl)
  have h12 : MemZ s1 s2 := (hs2 s1).mpr (Or.inr rfl)
  have h23 : MemZ s2 s3 := (hs3 s2).mpr (Or.inr rfl)
  have h34 : MemZ s3 s4 := (hs4 s3).mpr (Or.inr rfl)
  have h45 : MemZ s4 s5 := (hs5 s4).mpr (Or.inr rfl)
  have h56 : MemZ s5 s6 := (hs6 s5).mpr (Or.inr rfl)
  have h06 : MemZ α₀ s6 := hs6O.1 s5 h56 α₀ (hs5O.1 s4 h45 α₀ (hs4O.1 s3 h34 α₀ (hs3O.1 s2 h23 α₀ (hs2O.1 s1 h12 α₀ h01))))
  have h16 : MemZ s1 s6 := hs6O.1 s5 h56 s1 (hs5O.1 s4 h45 s1 (hs4O.1 s3 h34 s1 (hs3O.1 s2 h23 s1 h12)))
  have h26 : MemZ s2 s6 := hs6O.1 s5 h56 s2 (hs5O.1 s4 h45 s2 (hs4O.1 s3 h34 s2 h23))
  have h36 : MemZ s3 s6 := hs6O.1 s5 h56 s3 (hs5O.1 s4 h45 s3 h34)
  have h46 : MemZ s4 s6 := hs6O.1 s5 h56 s4 h45
  have h03 : MemZ α₀ s3 := hs3O.1 s2 h23 α₀ (hs2O.1 s1 h12 α₀ h01)
  have hv06 : SubZ v0 v6 := vat_mono hM hα₀O hs6O (Or.inl h06) hv0 hv6
  have hv16 : SubZ v1 v6 := vat_mono hM hs1O hs6O (Or.inl h16) hv1 hv6
  have hv26 : SubZ v2 v6 := vat_mono hM hs2O hs6O (Or.inl h26) hv2 hv6
  have hv36 : SubZ v3 v6 := vat_mono hM hs3O hs6O (Or.inl h36) hv3 hv6
  have hv46 : SubZ v4 v6 := vat_mono hM hs4O hs6O (Or.inl h46) hv4 hv6
  have hv03 : SubZ v0 v3 := vat_mono hM hα₀O hs3O (Or.inl h03) hv0 hv3
  have hη_lt_s6 : MemZ η s6 := by
    rcases hη_le_α₀ with hlt | rfl
    · exact hs6O.1 α₀ h06 η hlt
    · exact h06
  -- Rank memberships in `v0..v6`.
  have hXv0 : MemZ X v0 := vat_mono hM hρOrd hα₀O hρ_le_α₀ hvρ hv0 X hXvρ
  have hX_sub_v0 : SubZ X v0 := vat_trans hM hv0 X hXv0
  have hv_sub_v0 : SubZ v v0 := vat_mono hM hηLim.1 hα₀O hη_le_α₀ hv hv0
  have hηv1 : MemZ η v1 := (vat_step hM hα₀O hs1 hv0 hv1 η).mpr (fun z hz =>
    ord_sub_vat hM hv0 z (by rcases hη_le_α₀ with hlt | rfl; exact hα₀O.1 η hlt z hz; exact hz))
  have hvv1 : MemZ v v1 := (vat_step hM hα₀O hs1 hv0 hv1 v).mpr hv_sub_v0
  have hγv0 : MemZ γ v0 := ord_sub_vat hM hv0 γ (by
    rcases hη_le_α₀ with hlt | rfl; exact hα₀O.1 η hlt γ hγExt.2.1; exact hγExt.2.1)
  have hL_sub_v1 : SubZ L v1 := fun τ hτL =>
    (vat_step hM hα₀O hs1 hv0 hv1 τ).mpr fun y hyτ => hX_sub_v0 y (((hL τ).mp hτL).1 y hyτ)
  have hLv2 : MemZ L v2 := (vat_step hM hs1O hs2 hv1 hv2 L).mpr hL_sub_v1
  have hP_sub_v2 : SubZ P v2 := fun σ hσP =>
    (vat_step hM hs1O hs2 hv1 hv2 σ).mpr fun τ hτσ => hL_sub_v1 τ ((hP σ).mp hσP τ hτσ)
  have hPv3 : MemZ P v3 := (vat_step hM hs2O hs3 hv2 hv3 P).mpr hP_sub_v2
  have hP2_sub_v3 : SubZ P2 v3 := fun A hAP2 =>
    (vat_step hM hs2O hs3 hv2 hv3 A).mpr fun σ hσA => hP_sub_v2 σ ((hP2 A).mp hAP2 σ hσA)
  have hP2v4 : MemZ P2 v4 := (vat_step hM hs3O hs4 hv3 hv4 P2).mpr hP2_sub_v3
  have hCv3 : MemZ C v3 := hP2_sub_v3 C ((hP2 C).mpr fun σ hσC => (hP σ).mpr ((hC σ).mp hσC).1)
  -- Instantiate `IsGammaExt γ η` at `ν = s6`!
  obtain ⟨ν', h, hgood, hfixγ, η', hhη, hs6_lt_η'⟩ := hγExt.2.2 s6 hs6O hη_lt_s6
  obtain ⟨_, hν'O, u, u', hu, hu', hBasic, hFilt, hSeq, hColl⟩ := hgood
  have hu_eq : u = v6 := vat_uniq hM hu hv6
  subst u
  -- Collect images of key objects under `h`.
  have hηu : MemZ η v6 := hv16 η hηv1
  have hvu : MemZ v v6 := hv16 v hvv1
  have hγu : MemZ γ v6 := hv06 γ hγv0
  have hXu : MemZ X v6 := hv06 X hXv0
  have hLu : MemZ L v6 := hv26 L hLv2
  have hPu : MemZ P v6 := hv36 P hPv3
  have hP2u : MemZ P2 v6 := hv46 P2 hP2v4
  have hCu : MemZ C v6 := hv36 C hCv3
  obtain ⟨hv', _, hhv⟩ := hBasic.1.1 v hvu
  obtain ⟨hX, _, hhX⟩ := hBasic.1.1 X hXu
  obtain ⟨hL', _, hhL⟩ := hBasic.1.1 L hLu
  obtain ⟨hP', _, hhP⟩ := hBasic.1.1 P hPu
  obtain ⟨hP2', _, hhP2⟩ := hBasic.1.1 P2 hP2u
  obtain ⟨hC', _, hhC⟩ := hBasic.1.1 C hCu
  have hη'Lim : IsLimOrdZ η' := hColl.1 η η' hηu hhη hηLim
  have hhv'_vat : IsVAtZ hv' η' := hColl.2.1 v η hv' η' hvu hηu hhv hhη hv
  have hs3_lt_η' : MemZ s3 η' := hη'Lim.1.1 s6 hs6_lt_η' s3 h36
  have hv3_sub_hv' : SubZ v3 hv' := vat_mono hM hs3O hη'Lim.1 (Or.inl hs3_lt_η') hv3 hhv'_vat
  -- Define `a = h[L] = {z ∈ u' | ∃ τ ∈ L, PairInZ h τ z}`.
  let aF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 0))
  have hSafeA : SafeJ aF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let envA : ℕ → M := Function.update (Function.update (fun _ => h) 1 L) 2 h
  obtain ⟨a, ha⟩ := ax_sepJ hM aF 0 (by omega) hSafeA u' envA
  have ha_m : ∀ z : M, MemZ z a ↔ ∃ τ : M, MemZ τ L ∧ PairInZ h τ z := fun z => by
    rw [ha z]
    have hform : Formula.Realize aF (Function.update envA 0 z) ↔ ∃ τ : M, MemZ τ L ∧ PairInZ h τ z := by
      simp only [aF, envA, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    rw [hform]
    constructor
    · exact And.right
    · rintro ⟨τ, hτL, hτz⟩
      obtain ⟨z', hz'u', hτz'⟩ := hBasic.1.1 τ (hv16 τ (hL_sub_v1 τ hτL))
      have hzeq : z = z' := hBasic.1.2 τ z z' (hv16 τ (hL_sub_v1 τ hτL)) hτz hτz'
      exact ⟨hzeq ▸ hz'u', τ, hτL, hτz⟩
  have ha_sub_hL : SubZ a hL' := by
    intro z hza
    obtain ⟨τ, hτL, hτz⟩ := (ha_m z).mp hza
    exact (hBasic.2.1 τ L z hL' (hv16 τ (hL_sub_v1 τ hτL)) hLu hτz hhL).mp hτL
  have hP'_pow : IsPowZ hP' hL' := hBasic.2.2.2.2.2.2 L P hL' hP' hLu hPu hhL hhP hP
  have ha_in_hP' : MemZ a hP' := (hP'_pow a).mpr ha_sub_hL
  -- Define `W = {A ∈ P2 | ∃ hA, PairInZ h A hA ∧ MemZ a hA}`.
  let wF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 2 20)
  have hSafeW : SafeJ wF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  let envW : ℕ → M := Function.update (Function.update (fun _ => h) 1 h) 2 a
  obtain ⟨W, hW⟩ := ax_sepJ hM wF 0 (by omega) hSafeW P2 envW
  have hW_m : ∀ A : M, MemZ A W ↔ MemZ A P2 ∧ ∃ hA : M, PairInZ h A hA ∧ MemZ a hA := fun A => by
    rw [hW A]
    refine and_congr_right fun _ => ?_
    simp only [wF, envW, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update]
  refine ⟨W, fun A hAW => ((hW_m A).mp hAW).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Properness: every `A ∈ W` is nonempty.
    intro A hAW
    obtain ⟨hAP2, hA, hhA, hahA⟩ := (hW_m A).mp hAW
    by_contra hno
    have hAemp : IsEmpZ A := fun σ hσA => hno ⟨σ, hσA⟩
    have hhAemp : IsEmpZ hA := hBasic.2.2.2.2.2.1 A hA (hv36 A (hP2_sub_v3 A hAP2)) hhA hAemp
    exact hhAemp a hahA
  · -- Upward closure.
    intro A B hAW hAB hBP
    obtain ⟨hAP2, hA, hhA, hahA⟩ := (hW_m A).mp hAW
    have hBP2 : MemZ B P2 := (hP2 B).mpr hBP
    obtain ⟨hB, _, hhB⟩ := hBasic.1.1 B (hv36 B (hP2_sub_v3 B hBP2))
    have hsub' : SubZ hA hB :=
      hBasic.2.2.2.2.1 A B hA hB (hv36 A (hP2_sub_v3 A hAP2)) (hv36 B (hP2_sub_v3 B hBP2)) hhA hhB hAB
    exact (hW_m B).mpr ⟨hBP2, hB, hhB, hsub' a hahA⟩
  · -- Binary intersection.
    intro A B I hAW hBW hI
    obtain ⟨hAP2, hA, hhA, hahA⟩ := (hW_m A).mp hAW
    obtain ⟨hBP2, hB, hhB, hahB⟩ := (hW_m B).mp hBW
    have hIP2 : MemZ I P2 := (hP2 I).mpr fun σ hσI => (hP2 A).mp hAP2 σ ((hI σ).mp hσI).1
    obtain ⟨hI', _, hhI⟩ := hBasic.1.1 I (hv36 I (hP2_sub_v3 I hIP2))
    have hI'_spec := hFilt.1 A B I hA hB hI'
      (hv36 A (hP2_sub_v3 A hAP2)) (hv36 B (hP2_sub_v3 B hBP2)) (hv36 I (hP2_sub_v3 I hIP2))
      hhA hhB hhI hI
    exact (hW_m I).mpr ⟨hIP2, hI', hhI, (hI'_spec a).mpr ⟨hahA, hahB⟩⟩
  · -- Fineness.
    intro τ A hτL hA
    have hAP2 : MemZ A P2 := (hP2 A).mpr fun σ hσA => (hP σ).mpr ((hA σ).mp hσA).1
    obtain ⟨hτ, _, hhτ⟩ := hBasic.1.1 τ (hv16 τ (hL_sub_v1 τ hτL))
    obtain ⟨hA', _, hhA⟩ := hBasic.1.1 A (hv36 A (hP2_sub_v3 A hAP2))
    have hA'_spec := hFilt.2 L τ A hL' hτ hA'
      hLu (hv16 τ (hL_sub_v1 τ hτL)) (hv36 A (hP2_sub_v3 A hAP2)) hhL hhτ hhA hA
    exact (hW_m A).mpr ⟨hAP2, hA', hhA, (hA'_spec a).mpr ⟨ha_sub_hL, (ha_m hτ).mpr ⟨τ, hτL, hhτ⟩⟩⟩
  · -- `γ`-descending closure!
    intro F I hFfun hFdom hFW hFdec hI
    have hIP2 : MemZ I P2 := (hP2 I).mpr fun σ hσI => ((hI σ).mp hσI).1
    have hFu : MemZ F v6 := by
      refine (vat_step hM hs5O hs6 hv5 hv6 F).mpr fun p hpF => ?_
      obtain ⟨ξ, A, hξγ, hAP2, hp⟩ := hFdom p hpF
      have hξv3 : MemZ ξ v3 := hv03 ξ (vat_trans hM hv0 γ hγv0 ξ hξγ)
      have hAv3 : MemZ A v3 := hP2_sub_v3 A hAP2
      exact vat_kpair_mem hM hs3O hs4 hs5 hv3 hv4 hv5 hξv3 hAv3 hp
    obtain ⟨hF, _, hhF⟩ := hBasic.1.1 F hFu
    obtain ⟨hI', _, hhI⟩ := hBasic.1.1 I (hv36 I (hP2_sub_v3 I hIP2))
    have hhF_fun : IsFunZ hF γ hP2' := hSeq.2.1 F γ P2 hF γ hP2' hFu hγu hP2u hhF hfixγ hhP2 hFfun
    have hhF_dec := hSeq.2.2.1 γ F γ hF hγu hFu hfixγ hhF hγOrd hFdec
    have hhI_spec := hSeq.2.2.2 γ F P I γ hF hP' hI'
      hγu hFu hPu (hv36 I (hP2_sub_v3 I hIP2)) hfixγ hhF hhP hhI hI
    refine (hW_m I).mpr ⟨hIP2, hI', hhI, (hhI_spec a).mpr ⟨ha_in_hP', fun ξ' A' hξ'γ hFA' => ?_⟩⟩
    obtain ⟨hξ', hhξ'γ, hhξ', hle⟩ := goodEmb_ord_le hM hv6 hBasic hγOrd hγu hfixγ ξ' hξ'γ
    obtain ⟨A, hAP2, hFA⟩ := hFfun.1 ξ' hξ'γ
    obtain ⟨hA, _, hhA⟩ := hBasic.1.1 A (hv36 A (hP2_sub_v3 A hAP2))
    have hahA : MemZ a hA := by
      obtain ⟨_, hA₂, hhA₂, hahA₂⟩ := (hW_m A).mp (hFW ξ' A hξ'γ hFA)
      exact (hBasic.1.2 A hA hA₂ (hv36 A (hP2_sub_v3 A hAP2)) hhA hhA₂) ▸ hahA₂
    have hξ'u : MemZ ξ' v6 := hv06 ξ' (vat_trans hM hv0 γ hγv0 ξ' hξ'γ)
    have hhF_hξ' : PairInZ hF hξ' hA :=
      hSeq.1 F ξ' A hF hξ' hA hFu hξ'u (hv36 A (hP2_sub_v3 A hAP2)) hhF hhξ' hhA hFA
    rcases hle with hlt | heq
    · exact hhF_dec ξ' hξ' A' hA hξ'γ hhξ'γ hlt hFA' hhF_hξ' a hahA
    · have hAeq : A' = hA := hhF_fun.2 ξ' A' hA hξ'γ hFA' (heq ▸ hhF_hξ')
      exact hAeq ▸ hahA
  · -- Closure (`C ∈ W`): prove `⋃ a ∈ h(L)` directly using `p : hv' ⇀ ⋃ a`!
    have hCP2 : MemZ C P2 := (hP2 C).mpr fun σ hσC => (hP σ).mpr ((hC σ).mp hσC).1
    have hhL_spec := hColl.2.2.2.1 X v L hX hv' hL' hXu hvu hLu hhX hhv hhL hL
    have hhC_spec := hColl.2.2.2.2 L C hL' hC' hLu hCu hhL hhC hC
    obtain ⟨ua, hua⟩ := ax_union hM a
    have hua_sub_hX : SubZ ua hX := by
      intro y hyua
      obtain ⟨τ', hτ'a, hyτ'⟩ := (hua y).mp hyua
      exact ((hhL_spec τ').mp (ha_sub_hL τ' hτ'a)).1 y hyτ'
    -- Separate `p ⊆ hv' × ua`: `⟨⟨g, b⟩, y⟩ ∈ p` iff `g ∈ v3 ∧ b ∈ hv' ∧ ∃ τ ∈ L, IsPartSurjZ g v τ ∧ ∃ g', h(g) = g' ∧ PairInZ g' b y`.
    obtain ⟨cart, hcart⟩ := exists_cart hM hv' ua
    let pF : SFormulaJ :=
      exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓
        exJ 22 (exJ 23 (incl.onBoundedFormula (isPair 20 22 23) ⊓
          memJ 22 1 ⊓ memJ 23 2 ⊓
          exJ 24 (exJ 25 (memJ 24 3 ⊓ incl.onBoundedFormula (isPartSurjF 22 4 24) ⊓
            incl.onBoundedFormula (pairIn 5 22 25) ⊓ incl.onBoundedFormula (pairIn 25 23 21)))))))
    have hSafeP : SafeJ pF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_isPartSurjF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))))
    let envP : ℕ → M :=
      Function.update (Function.update (Function.update (Function.update (Function.update
        (fun _ => h) 1 v3) 2 hv') 3 L) 4 v) 5 h
    obtain ⟨p, hp⟩ := ax_sepJ hM pF 0 (by omega) hSafeP cart envP
    have hp_pair : ∀ x y : M, PairInZ p x y ↔
        MemZ x hv' ∧ MemZ y ua ∧
        ∃ g b : M, IsPairZ x g b ∧ MemZ g v3 ∧ MemZ b hv' ∧
          ∃ τ g' : M, MemZ τ L ∧ IsPartSurjZ g v τ ∧ PairInZ h g g' ∧ PairInZ g' b y := by
      intro x y
      have hpF_r : ∀ q : M, Formula.Realize pF (Function.update envP 0 q) ↔
          ∃ x' y' : M, IsPairZ q x' y' ∧
            ∃ g b : M, IsPairZ x' g b ∧ MemZ g v3 ∧ MemZ b hv' ∧
              ∃ τ g' : M, MemZ τ L ∧ IsPartSurjZ g v τ ∧ PairInZ h g g' ∧ PairInZ g' b y' := fun q => by
        simp only [pF, envP, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isPair (z := 20) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isPartSurjF (q := 22) (X := 4) (β := 24) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          r_pairIn (f := 5) (a := 22) (b := 25) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 25) (a := 23) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update, and_assoc]
      constructor
      · rintro ⟨q, hq, hqp⟩
        obtain ⟨hqC, hqF⟩ := (hp q).mp hqp
        obtain ⟨x₁, y₁, hx₁, hy₁, hq₁⟩ := (hcart q).mp hqC
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq₁
        obtain ⟨x₂, y₂, hq₂, rest⟩ := (hpF_r q).mp hqF
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hq hq₂
        exact ⟨hx₁, hy₁, rest⟩
      · rintro ⟨hx, hy, rest⟩
        obtain ⟨q, hq⟩ := exists_kpair hM x y
        exact ⟨q, hq, (hp q).mpr ⟨(hcart q).mpr ⟨x, y, hx, hy, hq⟩, (hpF_r q).mpr ⟨x, y, hq, rest⟩⟩⟩
    have hp_ps : IsPartSurjZ p hv' ua := by
      refine ⟨?_, ?_⟩
      · intro x y₁ y₂ _ hp1 hp2
        obtain ⟨_, _, g₁, b₁, hx1, hg1v3, hb1hv', τ₁, g₁', hτ1L, hg1ps, hhg1, hg1'y1⟩ := (hp_pair x y₁).mp hp1
        obtain ⟨_, _, g₂, b₂, hx2, _, _, _, g₂', _, _, hhg2, hg2'y2⟩ := (hp_pair x y₂).mp hp2
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hx1 hx2
        have hg'eq : g₁' = g₂' := hBasic.1.2 g₁ g₁' g₂' (hv36 g₁ hg1v3) hhg1 hhg2
        subst hg'eq
        obtain ⟨τ₁', _, hhτ1⟩ := hBasic.1.1 τ₁ (hv16 τ₁ (hL_sub_v1 τ₁ hτ1L))
        have hg1'_ps : IsPartSurjZ g₁' hv' τ₁' :=
          hColl.2.2.1 g₁ v τ₁ g₁' hv' τ₁' (hv36 g₁ hg1v3) hvu (hv16 τ₁ (hL_sub_v1 τ₁ hτ1L)) hhg1 hhv hhτ1 hg1ps
        exact hg1'_ps.1 b₁ y₁ y₂ hb1hv' hg1'y1 hg2'y2
      · intro y hyua
        obtain ⟨τ', hτ'a, hyτ'⟩ := (hua y).mp hyua
        obtain ⟨τ, hτL, hhτ⟩ := (ha_m τ').mp hτ'a
        obtain ⟨hτX, g₀, hg₀⟩ := (hL τ).mp hτL
        -- Restrict `g₀` to `g = {q ∈ v × τ | MemZ q g₀}` so `g ∈ v3`!
        obtain ⟨vt, hvt⟩ := exists_cart hM v τ
        let memG0F : SFormulaJ := memJ 0 1
        have hSafeG0 : SafeJ memG0F := bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))
        obtain ⟨g, hg⟩ := ax_sepJ hM memG0F 0 (by omega) hSafeG0 vt (Function.update (fun _ => g₀) 1 g₀)
        have hg_m : ∀ q : M, MemZ q g ↔ MemZ q vt ∧ MemZ q g₀ := fun q => by
          rw [hg q]; simp [memG0F, realize_memJ]
        have hg_sub_v2 : SubZ g v2 := by
          intro q hqg
          obtain ⟨a₁, b₁, ha₁v, hb₁τ, hq⟩ := (hvt q).mp ((hg_m q).mp hqg).1
          exact vat_kpair_mem hM hα₀O hs1 hs2 hv0 hv1 hv2 (hv_sub_v0 a₁ ha₁v) (hX_sub_v0 b₁ (hτX b₁ hb₁τ)) hq
        have hgv3 : MemZ g v3 := (vat_step hM hs2O hs3 hv2 hv3 g).mpr hg_sub_v2
        have hg_ps : IsPartSurjZ g v τ := by
          refine ⟨fun x y₁ y₂ hxv ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩ => ?_, fun z hzτ => ?_⟩
          · exact hg₀.1 x y₁ y₂ hxv ⟨q₁, hq₁, ((hg_m q₁).mp h1).2⟩ ⟨q₂, hq₂, ((hg_m q₂).mp h2).2⟩
          · obtain ⟨x, hxv, q, hq, hqg₀⟩ := hg₀.2 z hzτ
            exact ⟨x, hxv, q, hq, (hg_m q).mpr ⟨(hvt q).mpr ⟨x, z, hxv, hzτ, hq⟩, hqg₀⟩⟩
        obtain ⟨g', _, hhg⟩ := hBasic.1.1 g (hv36 g hgv3)
        have hg'_ps : IsPartSurjZ g' hv' τ' :=
          hColl.2.2.1 g v τ g' hv' τ' (hv36 g hgv3) hvu (hv16 τ (hL_sub_v1 τ hτL)) hhg hhv hhτ hg_ps
        obtain ⟨b, hbhv', hby⟩ := hg'_ps.2 y hyτ'
        obtain ⟨x, hx⟩ := exists_kpair hM g b
        have hxhv' : MemZ x hv' := vat_kpair_mem_lim hM hη'Lim hhv'_vat (hv3_sub_hv' g hgv3) hbhv' hx
        exact ⟨x, hxhv', (hp_pair x y).mpr ⟨hxhv', hyua, g, b, hx, hgv3, hbhv', τ, g', hτL, hg_ps, hhg, hby⟩⟩
    have hua_in_hL : MemZ ua hL' := (hhL_spec ua).mpr ⟨hua_sub_hX, p, hp_ps⟩
    have ha_in_hC : MemZ a hC' := (hhC_spec a).mpr ⟨ha_sub_hL, ua, hua, hua_in_hL⟩
    exact (hW_m C).mpr ⟨hCP2, hC', hhC, ha_in_hC⟩

/-- Main proof of Goldberg (2021) Corollary 2.22 and Theorem 2.24 in pure `ZF(j)`. -/
private lemma reinhardt_wellordered_collection_proof [Nonempty M] :
    ∀ κ : M, IsOrdZ κ →
      ∃ η v u : M,
        IsOrdZ η ∧
        MemZ κ η ∧
        IsVAtZ v η ∧
        (∃ sη : M, IsSuccZ sη η ∧ IsVAtZ u sη) ∧
        ∀ S : M,
          (∀ α : M, MemZ α κ → ∃ B : M, PairInZ S α B ∧ ∃ x : M, MemZ x B) →
          (∀ α B₁ B₂ : M, MemZ α κ → PairInZ S α B₁ → PairInZ S α B₂ → B₁ = B₂) →
          ∃ σ : M,
            InjectsZ σ u ∧
            (∃ p : M,
              (∀ x y₁ y₂ : M, MemZ x v → PairInZ p x y₁ → PairInZ p x y₂ → y₁ = y₂) ∧
              (∀ y : M, MemZ y σ → ∃ x : M, MemZ x v ∧ PairInZ p x y)) ∧
            ∀ α B : M, MemZ α κ → PairInZ S α B → ∃ x : M, MemZ x σ ∧ MemZ x B := by
  intro κ hκ
  obtain ⟨w, _, _, _, hcrit, _, _, _, _, _, _, _, _⟩ :=
    KunenZF.reinhardt_critical_seq_measurable hM
  have hw : IsOmegaZ w := hcrit.1
  obtain ⟨η, hηLim, hκη, _, hηExt⟩ := exists_almost_ext hM hκ hw
  obtain ⟨v, hv⟩ := vat_ex hM hηLim.1
  obtain ⟨sη, hsη⟩ := exists_succ hM η
  obtain ⟨u, hu⟩ := vat_ex hM (ord_succ hηLim.1 hsη)
  refine ⟨η, v, u, hηLim.1, hκη, hv, ⟨sη, hsη, hu⟩, fun S hStot hSfun => ?_⟩
  -- Build a bounding set `X` containing every element of every `S(α)` via three applications of Union.
  obtain ⟨U1, hU1⟩ := ax_union hM S
  obtain ⟨U2, hU2⟩ := ax_union hM U1
  obtain ⟨X, hX⟩ := ax_union hM U2
  have hS_sub_X : ∀ α B x : M, PairInZ S α B → MemZ x B → MemZ x X := by
    rintro α B x ⟨p, hp, hpS⟩ hxB
    obtain ⟨d, hd⟩ := ax_pair hM α B
    have hdp : MemZ d p := (hp d).mpr (Or.inr hd)
    have hdU1 : MemZ d U1 := (hU1 d).mpr ⟨p, hpS, hdp⟩
    have hBU2 : MemZ B U2 := (hU2 B).mpr ⟨d, hdU1, (hd B).mpr (Or.inr rfl)⟩
    exact (hX x).mpr ⟨B, hBU2, hxB⟩
  -- Construct `L = {τ ⊆ X | ∃ g, IsPartSurjZ g v τ}`, `P = 𝒫(L)`, `P2 = 𝒫(P)`, `C = {σ ⊆ L | ⋃ σ ∈ L}`.
  obtain ⟨PX, hPX⟩ := ax_pow hM X
  let lF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isPartSurjF 20 1 0))
  have hSafeL : SafeJ lF :=
    bandJ_exJ (bandJ_of_band (band_isPartSurjF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨L, hL0⟩ := ax_sepJ hM lF 0 (by omega) hSafeL PX (Function.update (fun _ => v) 1 v)
  have hL : ∀ τ : M, MemZ τ L ↔ SubZ τ X ∧ ∃ g : M, IsPartSurjZ g v τ := fun τ => by
    rw [hL0 τ, hPX τ]
    refine and_congr_right fun _ => ?_
    simp [lF, realize_exJ, realize_onBoundedFormula_formula,
      r_isPartSurjF (q := 20) (X := 1) (β := 0) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
  obtain ⟨P, hP⟩ := ax_pow hM L
  obtain ⟨P2, hP2⟩ := ax_pow hM P
  let cF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isUnionF 20 0) ⊓ memJ 20 1)
  have hSafeC : SafeJ cF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_isUnionF (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨C, hC0⟩ := ax_sepJ hM cF 0 (by omega) hSafeC P (Function.update (fun _ => L) 1 L)
  have hC : ∀ σ : M, MemZ σ C ↔ SubZ σ L ∧ ∃ a : M, IsUnionZ a σ ∧ MemZ a L := fun σ => by
    rw [hC0 σ, hP σ]
    refine and_congr_right fun _ => ?_
    simp [cF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isUnionF (a := 20) (x := 0) _ (Or.inl (by omega)) (Or.inl (by omega))]
  -- Prove by Foundation on `succ κ` that every `α ≤ κ` admits a hitting set `σ ∈ L`.
  have hhit_κ : ∃ σ : M, MemZ σ L ∧ ∀ α B : M, MemZ α κ → PairInZ S α B → ∃ x : M, MemZ x σ ∧ MemZ x B := by
    by_contra hnoκ
    obtain ⟨sκ, hsκ⟩ := exists_succ hM κ
    have hsκO : IsOrdZ sκ := ord_succ hκ hsκ
    let badF : SFormulaJ :=
      ∼(exJ 20 (memJ 20 1 ⊓
        allJ 21 (allJ 22 ((memJ 21 0 ⊓ incl.onBoundedFormula (pairIn 2 21 22)) ⟹
          exJ 23 (memJ 23 20 ⊓ memJ 23 22)))))
    have hSafeB : SafeJ badF :=
      bandJ_not (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_allJ (bandJ_allJ (bandJ_imp
          (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))))
    let envB : ℕ → M := Function.update (Function.update (fun _ => S) 1 L) 2 S
    obtain ⟨Bad, hBad⟩ := ax_sepJ hM badF 0 (by omega) hSafeB sκ envB
    have hBad_m : ∀ α : M, MemZ α Bad ↔
        MemZ α sκ ∧ ¬ ∃ σ : M, MemZ σ L ∧ ∀ ξ B : M, MemZ ξ α → PairInZ S ξ B → ∃ x : M, MemZ x σ ∧ MemZ x B := fun α => by
      rw [hBad α]
      refine and_congr_right fun _ => ?_
      simp only [badF, envB, Formula.realize_not, realize_exJ, realize_allJ, Formula.realize_inf,
        Formula.realize_imp, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update, and_imp]
    obtain ⟨α, hαBad, hmin⟩ := ax_found hM Bad ⟨κ, (hBad_m κ).mpr ⟨(hsκ κ).mpr (Or.inr rfl), hnoκ⟩⟩
    obtain ⟨hαsκ, hαno⟩ := (hBad_m α).mp hαBad
    have hαO : IsOrdZ α := ord_mem hsκO hαsκ
    have hα_le_κ : MemZ α κ ∨ α = κ := (hsκ α).mp hαsκ
    have hαη : MemZ α η := by
      rcases hα_le_κ with hlt | rfl
      · exact hηLim.1.1 κ hκη α hlt
      · exact hκη
    have hbelow : ∀ β : M, MemZ β α →
        ∃ σ : M, MemZ σ L ∧ ∀ ξ B : M, MemZ ξ β → PairInZ S ξ B → ∃ x : M, MemZ x σ ∧ MemZ x B := by
      intro β hβα
      by_contra hnoβ
      exact hmin β ⟨hβα, (hBad_m β).mpr ⟨hsκO.1 α hαsκ β hβα, hnoβ⟩⟩
    -- Helper to form the cone `{σ' ∈ P | MemZ τ σ'}` and binary intersections inside `P`.
    have mkCone : ∀ τ : M, ∃ A : M, ∀ σ' : M, MemZ σ' A ↔ SubZ σ' L ∧ MemZ τ σ' := by
      intro τ
      let coneF : SFormulaJ := memJ 1 0
      have hSafeCone : SafeJ coneF := bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))
      obtain ⟨A, hA⟩ := ax_sepJ hM coneF 0 (by omega) hSafeCone P (Function.update (fun _ => τ) 1 τ)
      exact ⟨A, fun σ' => by rw [hA σ', hP σ']; simp [coneF, realize_memJ]⟩
    have mkInter : ∀ A B : M, ∃ I : M, ∀ z : M, MemZ z I ↔ MemZ z A ∧ MemZ z B := by
      intro A B
      let intF : SFormulaJ := memJ 0 1
      have hSafeInt : SafeJ intF := bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))
      obtain ⟨I, hI⟩ := ax_sepJ hM intF 0 (by omega) hSafeInt A (Function.update (fun _ => B) 1 B)
      exact ⟨I, fun z => by rw [hI z]; simp [intF, realize_memJ]⟩
    rcases ord_zero_or_succ_or_lim hM hαO with hEmp | ⟨β, hβs⟩ | hαLim
    · -- Case 1: `α = ∅`. Take `σ = α ∈ L`.
      have hαL : MemZ α L := (hL α).mpr ⟨fun x hx => absurd hx (hEmp x), α,
        fun _ _ _ _ ⟨p, _, hp⟩ _ => absurd hp (hEmp p), fun y hy => absurd hy (hEmp y)⟩
      exact hαno ⟨α, hαL, fun ξ _ hξ => absurd hξ (hEmp ξ)⟩
    · -- Case 2: `α = succ β`.
      have hβα : MemZ β α := (hβs β).mpr (Or.inr rfl)
      have hβκ : MemZ β κ := by
        rcases hα_le_κ with hlt | rfl
        · exact hκ.1 α hlt β hβα
        · exact hβα
      obtain ⟨A, hAL, hAhit⟩ := hbelow β hβα
      obtain ⟨B₀, hSB₀, x₀, hx₀B₀⟩ := hStot β hβκ
      obtain ⟨B₁, hB₁⟩ := exists_sing hM x₀
      obtain ⟨e0, he0⟩ := exists_emp hM v
      have he0η : MemZ e0 η := by
        obtain ⟨z, hzη⟩ := hηLim.2.1
        rcases ord_trichotomy hM (ord_emp he0) hηLim.1 with hlt | rfl | hgt
        · exact hlt
        · exact absurd hzη (he0 z)
        · exact absurd hgt (he0 η)
      have he0v : MemZ e0 v := ord_sub_vat hM hv e0 he0η
      have hB₁L : MemZ B₁ L := by
        refine (hL B₁).mpr ⟨fun y hy => (hB₁ y).mp hy ▸ hS_sub_X β B₀ x₀ hSB₀ hx₀B₀, ?_⟩
        obtain ⟨p0, hp0⟩ := exists_kpair hM e0 x₀
        obtain ⟨g, hg⟩ := exists_sing hM p0
        refine ⟨g, fun _ y₁ y₂ _ ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩ => ?_, fun y hy => ?_⟩
        · rw [(hg q₁).mp h1] at hq₁; rw [(hg q₂).mp h2] at hq₂
          exact ((kpair_inj hM hq₁ hp0).2).trans ((kpair_inj hM hq₂ hp0).2).symm
        · exact ⟨e0, he0v, p0, (hB₁ y).mp hy ▸ hp0, (hg p0).mpr rfl⟩
      obtain ⟨W, _, hWprop, _, hWint, hWfine, _, hWC⟩ :=
        exists_coll_filter hM hηLim hv (hηExt e0 he0η) hL hP hP2 hC
      obtain ⟨CA, hCA⟩ := mkCone A
      obtain ⟨CB, hCB⟩ := mkCone B₁
      obtain ⟨I1, hI1⟩ := mkInter CA CB
      obtain ⟨I2, hI2⟩ := mkInter I1 C
      have hI2W : MemZ I2 W := hWint I1 C I2 (hWint CA CB I1 (hWfine A CA hAL hCA) (hWfine B₁ CB hB₁L hCB) hI1) hWC hI2
      obtain ⟨σ', hσ'I2⟩ := hWprop I2 hI2W
      obtain ⟨hσ'I1, hσ'C⟩ := (hI2 σ').mp hσ'I2
      obtain ⟨hσ'CA, hσ'CB⟩ := (hI1 σ').mp hσ'I1
      obtain ⟨_, σ, hσu, hσL⟩ := (hC σ').mp hσ'C
      refine hαno ⟨σ, hσL, fun ξ B hξα hSB => ?_⟩
      rcases (hβs ξ).mp hξα with hξβ | rfl
      · obtain ⟨x, hxA, hxB⟩ := hAhit ξ B hξβ hSB
        exact ⟨x, (hσu x).mpr ⟨A, ((hCA σ').mp hσ'CA).2, hxA⟩, hxB⟩
      · have hBeq : B = B₀ := hSfun ξ B B₀ hβκ hSB hSB₀
        exact ⟨x₀, (hσu x₀).mpr ⟨B₁, ((hCB σ').mp hσ'CB).2, (hB₁ x₀).mpr rfl⟩, hBeq ▸ hx₀B₀⟩
    · -- Case 3: `IsLimOrdZ α`.
      obtain ⟨W, _, hWprop, hWup, hWint, hWfine, hWdesc, hWC⟩ :=
        exists_coll_filter hM hηLim hv (hηExt α hαη) hL hP hP2 hC
      -- Build the decreasing `α`-sequence `β ↦ E_β = {σ' ∈ P | ∀ ξ ∈ β, S(ξ) ∩ (⋃ σ') ≠ ∅}` via `ax_graphJ`.
      let hitE (β E : M) : Prop :=
        ∀ σ' : M, MemZ σ' E ↔
          MemZ σ' P ∧ ∀ ξ B : M, MemZ ξ β → PairInZ S ξ B →
            ∃ τ x : M, MemZ τ σ' ∧ MemZ x τ ∧ MemZ x B
      let hitEF : SFormulaJ :=
        allJ 20 (memJ 20 1 ⇔
          (memJ 20 2 ⊓ allJ 21 (allJ 22 ((memJ 21 0 ⊓ incl.onBoundedFormula (pairIn 3 21 22)) ⟹
            exJ 23 (exJ 24 (memJ 23 20 ⊓ memJ 24 23 ⊓ memJ 24 22))))))
      have hStepHE : StepSafeJ hitEF :=
        bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_allJ (bandJ_allJ (bandJ_imp
              (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
              (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))))))))
      let envHE : ℕ → M := Function.update (Function.update (fun _ => S) 2 P) 3 S
      have hHE_r : ∀ β E : M,
          Formula.Realize hitEF (Function.update (Function.update envHE 0 β) 1 E) ↔ hitE β E := fun β E => by
        simp only [hitEF, hitE, envHE, realize_allJ, Formula.realize_iff, Formula.realize_inf,
          Formula.realize_imp, realize_exJ, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 21) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update, and_imp, and_assoc]
      have hHE_ex : ∀ β : M, ∃ E : M, hitE β E := by
        intro β
        let sepEF : SFormulaJ :=
          allJ 21 (allJ 22 ((memJ 21 1 ⊓ incl.onBoundedFormula (pairIn 2 21 22)) ⟹
            exJ 23 (exJ 24 (memJ 23 0 ⊓ memJ 24 23 ⊓ memJ 24 22))))
        have hSafeSE : SafeJ sepEF :=
          bandJ_allJ (bandJ_allJ (bandJ_imp
            (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
              (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))
        let envSE : ℕ → M := Function.update (Function.update (fun _ => S) 1 β) 2 S
        obtain ⟨E, hE⟩ := ax_sepJ hM sepEF 0 (by omega) hSafeSE P envSE
        refine ⟨E, fun σ' => ?_⟩
        rw [hE σ']
        refine and_congr_right fun _ => ?_
        simp only [sepEF, envSE, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_exJ,
          realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 21) (b := 22) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update, and_imp, and_assoc]
      obtain ⟨F, hFdom, hFpair⟩ := ax_graphJ hM hitEF hStepHE α envHE (fun β _ => by
        obtain ⟨E, hE⟩ := hHE_ex β
        exact ⟨E, (hHE_r β E).mpr hE, fun E' hE' =>
          ax_ext hM E' E fun σ' => (((hHE_r β E').mp hE') σ').trans (hE σ').symm⟩)
      have hFp : ∀ β E : M, PairInZ F β E ↔ MemZ β α ∧ hitE β E := fun β E => by
        rw [hFpair β E, hHE_r β E]
      have hFfun : IsFunZ F α P2 := by
        refine ⟨fun β hβα => ?_, fun β E₁ E₂ _ h1 h2 => ?_⟩
        · obtain ⟨E, hE⟩ := hHE_ex β
          exact ⟨E, (hP2 E).mpr fun σ' hσ' => ((hE σ').mp hσ').1, (hFp β E).mpr ⟨hβα, hE⟩⟩
        · exact ax_ext hM E₁ E₂ fun σ' => (((hFp β E₁).mp h1).2 σ').trans (((hFp β E₂).mp h2).2 σ').symm
      have hFdom' : ∀ p : M, MemZ p F → ∃ ξ E : M, MemZ ξ α ∧ MemZ E P2 ∧ IsPairZ p ξ E := by
        intro p hpF
        obtain ⟨ξ, E, hξα, hp, hE⟩ := (hFdom p).mp hpF
        exact ⟨ξ, E, hξα, (hP2 E).mpr fun σ' hσ' => (((hHE_r ξ E).mp hE) σ').mp hσ' |>.1, hp⟩
      have hFW : ∀ β E : M, MemZ β α → PairInZ F β E → MemZ E W := by
        intro β E hβα hFE
        have hE := ((hFp β E).mp hFE).2
        obtain ⟨τ, hτL, hτhit⟩ := hbelow β hβα
        obtain ⟨CT, hCT⟩ := mkCone τ
        have hCT_sub_E : SubZ CT E := fun σ' hσ'CT => by
          obtain ⟨hσ'L, hτσ'⟩ := (hCT σ').mp hσ'CT
          refine (hE σ').mpr ⟨(hP σ').mpr hσ'L, fun ξ B hξβ hSB => ?_⟩
          obtain ⟨x, hxτ, hxB⟩ := hτhit ξ B hξβ hSB
          exact ⟨τ, x, hτσ', hxτ, hxB⟩
        exact hWup CT E (hWfine τ CT hτL hCT) hCT_sub_E (fun σ' hσ'E => ((hE σ').mp hσ'E).1)
      have hFdec : ∀ β₁ β₂ E₁ E₂ : M, MemZ β₁ α → MemZ β₂ α → MemZ β₁ β₂ →
          PairInZ F β₁ E₁ → PairInZ F β₂ E₂ → SubZ E₂ E₁ := by
        intro β₁ β₂ E₁ E₂ _ hβ₂α h12 h1 h2 σ' hσ'2
        obtain ⟨hσ'P, h2hit⟩ := (((hFp β₂ E₂).mp h2).2 σ').mp hσ'2
        exact (((hFp β₁ E₁).mp h1).2 σ').mpr ⟨hσ'P, fun ξ B hξ1 hSB =>
          h2hit ξ B ((ord_mem hαO hβ₂α).1 β₁ h12 ξ hξ1) hSB⟩
      -- Form `I = ⋂_{β ∈ α} E_β` via `ax_sepJ` on `P`.
      let intFF : SFormulaJ :=
        allJ 20 (allJ 21 ((memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 21)) ⟹ memJ 0 21))
      have hSafeIF : SafeJ intFF :=
        bandJ_allJ (bandJ_allJ (bandJ_imp
          (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
      let envIF : ℕ → M := Function.update (Function.update (fun _ => F) 1 α) 2 F
      obtain ⟨I, hI0⟩ := ax_sepJ hM intFF 0 (by omega) hSafeIF P envIF
      have hI : ∀ σ' : M, MemZ σ' I ↔ MemZ σ' P ∧ ∀ β E : M, MemZ β α → PairInZ F β E → MemZ σ' E := fun σ' => by
        rw [hI0 σ']
        refine and_congr_right fun _ => ?_
        simp only [intFF, envIF, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_memJ,
          realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update, and_imp]
      have hIW : MemZ I W := hWdesc F I hFfun hFdom' hFW hFdec hI
      obtain ⟨IC, hIC⟩ := mkInter I C
      obtain ⟨σ', hσ'IC⟩ := hWprop IC (hWint I C IC hIW hWC hIC)
      obtain ⟨hσ'I, hσ'C⟩ := (hIC σ').mp hσ'IC
      obtain ⟨_, σ, hσu, hσL⟩ := (hC σ').mp hσ'C
      refine hαno ⟨σ, hσL, fun ξ B hξα hSB => ?_⟩
      obtain ⟨sξ, hsξ, hsξα⟩ := hαLim.2.2 ξ hξα
      obtain ⟨E, _, hFE⟩ := hFfun.1 sξ hsξα
      have hσ'E : MemZ σ' E := ((hI σ').mp hσ'I).2 sξ E hsξα hFE
      obtain ⟨τ, x, hτσ', hxτ, hxB⟩ := ((((hFp sξ E).mp hFE).2 σ').mp hσ'E).2 ξ B ((hsξ ξ).mpr (Or.inr rfl)) hSB
      exact ⟨x, (hσu x).mpr ⟨τ, hτσ', hxτ⟩, hxB⟩
  -- Extract `σ`, its partial surjection `p : v ⇀ σ`, and construct the fiber injection `σ ↪ u = V_{η+1}`!
  obtain ⟨σ, hσL, hσhit⟩ := hhit_κ
  obtain ⟨_, p, hp_ps⟩ := (hL σ).mp hσL
  let fibF : SFormulaJ :=
    allJ 20 (memJ 20 1 ⇔ (memJ 20 2 ⊓ incl.onBoundedFormula (pairIn 3 20 0)))
  have hStepFib : StepSafeJ fibF :=
    bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let envFib : ℕ → M := Function.update (Function.update (fun _ => p) 2 v) 3 p
  have hFib_r : ∀ y b : M, Formula.Realize fibF (Function.update (Function.update envFib 0 y) 1 b) ↔
      ∀ x : M, MemZ x b ↔ MemZ x v ∧ PairInZ p x y := fun y b => by
    simp only [fibF, envFib, realize_allJ, Formula.realize_iff, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update]
  obtain ⟨inj, _, hinj⟩ := ax_graphJ hM fibF hStepFib σ envFib (fun y _ => by
    let sepFF : SFormulaJ := incl.onBoundedFormula (pairIn 1 0 2)
    have hSafeSF : SafeJ sepFF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨b, hb⟩ := ax_sepJ hM sepFF 0 (by omega) hSafeSF v
      (Function.update (Function.update (fun _ => y) 1 p) 2 y)
    have hb_m : ∀ x : M, MemZ x b ↔ MemZ x v ∧ PairInZ p x y := fun x => by
      rw [hb x]
      refine and_congr_right fun _ => ?_
      simp [sepFF, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 2) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    exact ⟨b, (hFib_r y b).mpr hb_m, fun b' hb' =>
      ax_ext hM b' b fun x => (((hFib_r y b').mp hb') x).trans (hb_m x).symm⟩)
  have hinj_spec : InjectsZ σ u := by
    refine ⟨inj, ⟨fun y hyσ => ?_, fun y b₁ b₂ _ h1 h2 => ?_⟩, fun y₁ y₂ b hy1 hy2 h1 h2 => ?_⟩
    · let sepFF : SFormulaJ := incl.onBoundedFormula (pairIn 1 0 2)
      have hSafeSF : SafeJ sepFF :=
        bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      obtain ⟨b, hb⟩ := ax_sepJ hM sepFF 0 (by omega) hSafeSF v
        (Function.update (Function.update (fun _ => y) 1 p) 2 y)
      have hb_m : ∀ x : M, MemZ x b ↔ MemZ x v ∧ PairInZ p x y := fun x => by
        rw [hb x]
        refine and_congr_right fun _ => ?_
        simp [sepFF, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 2) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      exact ⟨b, (vat_step hM hηLim.1 hsη hv hu b).mpr (fun x hx => ((hb_m x).mp hx).1),
        (hinj y b).mpr ⟨hyσ, (hFib_r y b).mpr hb_m⟩⟩
    · exact ax_ext hM b₁ b₂ fun x =>
        (((hFib_r y b₁).mp ((hinj y b₁).mp h1).2) x).trans
          ((((hFib_r y b₂).mp ((hinj y b₂).mp h2).2) x).symm)
    · obtain ⟨x, hxv, hpx1⟩ := hp_ps.2 y₁ hy1
      have hxb : MemZ x b := (((hFib_r y₁ b).mp ((hinj y₁ b).mp h1).2) x).mpr ⟨hxv, hpx1⟩
      have hpx2 : PairInZ p x y₂ := ((((hFib_r y₂ b).mp ((hinj y₂ b).mp h2).2) x).mp hxb).2
      exact hp_ps.1 x y₁ y₂ hxv hpx1 hpx2
  exact ⟨σ, hinj_spec, ⟨p, hp_ps.1, hp_ps.2⟩, hσhit⟩

end Semantics

end GoldbergWellorderedCollProof

theorem solution {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ κ : M, IsOrdZ κ →
      ∃ η v u : M,
        IsOrdZ η ∧
        MemZ κ η ∧
        IsVAtZ v η ∧
        (∃ sη : M, IsSuccZ sη η ∧ IsVAtZ u sη) ∧
        ∀ S : M,
          (∀ α : M, MemZ α κ → ∃ B : M, PairInZ S α B ∧ ∃ x : M, MemZ x B) →
          (∀ α B₁ B₂ : M, MemZ α κ → PairInZ S α B₁ → PairInZ S α B₂ → B₁ = B₂) →
          ∃ σ : M,
            InjectsZ σ u ∧
            (∃ p : M,
              (∀ x y₁ y₂ : M, MemZ x v → PairInZ p x y₁ → PairInZ p x y₂ → y₁ = y₂) ∧
              (∀ y : M, MemZ y σ → ∃ x : M, MemZ x v ∧ PairInZ p x y)) ∧
            ∀ α B : M, MemZ α κ → PairInZ S α B → ∃ x : M, MemZ x σ ∧ MemZ x B :=
  GoldbergWellorderedCollProof.reinhardt_wellordered_collection_proof hM
