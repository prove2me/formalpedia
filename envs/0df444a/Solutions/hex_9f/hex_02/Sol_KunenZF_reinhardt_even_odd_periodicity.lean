-- Prove2me | solution 1 for KunenZF.reinhardt_even_odd_periodicity
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-12-17T07:18:16.868879+00:00
-- url     : https://prove2.me/submissions/e12fb31c-40cd-4497-8b3d-f6d5d88ccba2

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical
import Definitions.hex_72.hex_9b.Def_KunenZF_periodicity
import Theorems.hex_4d.hex_62.Thm_KunenZF_reinhardt_critical_seq_measurable

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace GoldbergPeriodicityProof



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


/-- Good partial Mostowski collapse `f` for a strict relation `R` on `A`. -/
def isGoodColF (f A R : ℕ) : SFormula :=
  all 2110 (mem 2110 f ⟹ ex 2111 (ex 2112 (mem 2111 A ⊓ isPair 2110 2111 2112))) ⊓
  all 2111 (all 2112 (all 2113 ((pairIn f 2111 2112 ⊓ pairIn f 2111 2113) ⟹ eq 2112 2113))) ⊓
  all 2111 (all 2114 ((mem 2111 A ⊓ mem 2114 A ⊓ pairIn R 2114 2111 ⊓ ex 2112 (pairIn f 2111 2112)) ⟹
    ex 2115 (pairIn f 2114 2115))) ⊓
  all 2111 (all 2112 ((mem 2111 A ⊓ pairIn f 2111 2112) ⟹
    all 2116 (mem 2116 2112 ⇔ ex 2114 (mem 2114 A ⊓ pairIn R 2114 2111 ⊓ pairIn f 2114 2116))))

/-- `r` is the canonical rank surjection of a prewellorder `E` on `fld(E) ⊆ X` with rank ordinal `α`. -/
def isRankFunF (r E X α : ℕ) : SFormula :=
  isOrdF α ⊓
  all 2130 ((mem 2130 X ⊓ pairIn E 2130 2130) ⟹ ex 2131 (mem 2131 α ⊓ pairIn r 2130 2131)) ⊓
  all 2130 (all 2131 (all 2132
    ((mem 2130 X ⊓ pairIn E 2130 2130 ⊓ pairIn r 2130 2131 ⊓ pairIn r 2130 2132) ⟹ eq 2131 2132))) ⊓
  all 2131 (mem 2131 α ⟹ ex 2130 (mem 2130 X ⊓ pairIn E 2130 2130 ⊓ pairIn r 2130 2131)) ⊓
  all 2130 (all 2133 (all 2131 (all 2132
    ((mem 2130 X ⊓ pairIn E 2130 2130 ⊓ mem 2133 X ⊓ pairIn E 2133 2133 ⊓
      pairIn r 2130 2131 ⊓ pairIn r 2133 2132) ⟹
      (pairIn E 2130 2133 ⇔ (mem 2131 2132 ⊔ eq 2131 2132))))))





/-- Pure `{∈}`-formulas for Quine-Rosser flat pairing, coded families, canonical extensions,
and regular cardinals (disjoint bound variable ladder `2150..2185`). -/
def isFinOrdF (n : ℕ) : SFormula :=
  isOrdF n ⊓ all 2150 ((mem 2150 n ⊔ eq 2150 n) ⟹ (isEmpty 2150 ⊔ ex 2151 (isSucc 2150 2151)))

def isQRShiftF (a b : ℕ) : SFormula :=
  (isFinOrdF a ⊓ isSucc b a) ⊔ (∼(isFinOrdF a) ⊓ eq b a)

def isQRF0F (x y : ℕ) : SFormula :=
  all 2152 (mem 2152 y ⇔ ex 2153 (mem 2153 x ⊓ isQRShiftF 2153 2152))

def isQRF1F (x y : ℕ) : SFormula :=
  all 2154 (mem 2154 y ⇔ (isEmpty 2154 ⊔ ex 2155 (mem 2155 x ⊓ isQRShiftF 2155 2154)))

def isFlatPairF (p x y : ℕ) : SFormula :=
  all 2156 (mem 2156 p ⇔
    (ex 2157 (mem 2157 x ⊓ isQRF0F 2157 2156) ⊔ ex 2158 (mem 2158 y ⊓ isQRF1F 2158 2156)))

def inFlatSecF (a x y : ℕ) : SFormula :=
  ex 2159 (isFlatPairF 2159 x y ⊓ mem 2159 a)

def isFlatSecF (a x s : ℕ) : SFormula :=
  all 2160 (mem 2160 s ⇔ inFlatSecF a x 2160)

def inFlatFamF (a b c : ℕ) : SFormula :=
  ex 2161 (mem 2161 b ⊓ isFlatSecF a 2161 c)

def isFlatFunF (x v : ℕ) : SFormula :=
  subset x v ⊓
  all 2162 (mem 2162 v ⟹ ex 2163 (mem 2163 v ⊓ inFlatSecF x 2162 2163)) ⊓
  all 2162 (all 2163 (all 2164
    ((mem 2162 v ⊓ inFlatSecF x 2162 2163 ⊓ inFlatSecF x 2162 2164) ⟹ eq 2163 2164)))

def inCanonExtF (x v y z : ℕ) : SFormula :=
  ex 2165 (ex 2166 (ex 2167 (ex 2168
    (mem 2165 v ⊓ mem 2166 v ⊓ inFlatSecF x 2165 2167 ⊓ inFlatSecF x 2166 2168 ⊓
      all 2169 (inFlatFamF 2165 2166 2169 ⟹ mem 2169 y) ⊓
      inFlatFamF 2167 2168 z))))

def injectsF (A B : ℕ) : SFormula :=
  ex 2170 (isFunF 2170 A B ⊓
    all 2171 (all 2172 (all 2173
      ((mem 2171 A ⊓ mem 2172 A ⊓ pairIn 2170 2171 2173 ⊓ pairIn 2170 2172 2173) ⟹ eq 2171 2172))))

def isCardF (κ : ℕ) : SFormula :=
  isOrdF κ ⊓ all 2174 (mem 2174 κ ⟹ ∼(injectsF κ 2174))

def hasCfGtF (μ lam : ℕ) : SFormula :=
  all 2175 (isFunF 2175 lam μ ⟹
    ex 2176 (mem 2176 μ ⊓
      all 2177 (all 2178 ((mem 2177 lam ⊓ pairIn 2175 2177 2178) ⟹ mem 2178 2176))))

def isRegCardWithWF (κ w : ℕ) : SFormula :=
  isCardF κ ⊓ subset w κ ⊓ all 2179 (mem 2179 κ ⟹ hasCfGtF κ 2179)

def isThetaF (t X : ℕ) : SFormula :=
  isOrdF t ⊓ ∼(ex 2180 (isPartSurjF 2180 X t)) ⊓
  all 2181 (mem 2181 t ⟹ ex 2180 (isPartSurjF 2180 X 2181))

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


private lemma band_isGoodColF {B f A R : ℕ} (hf : BandVar B f) (hA : BandVar B A) (hR : BandVar B R) :
    Band B (isGoodColF f A R) :=
  band_inf (band_inf (band_inf
    (band_all (band_imp (band_mem (Or.inr (by omega)) hf)
      (band_ex (band_ex (band_inf (band_mem (Or.inr (by omega)) hA)
        (band_isPair (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))
        (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) hA))
        (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
        (band_ex (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_ex (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_imp
      (band_inf (band_mem (Or.inr (by omega)) hA) (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
      (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hA)
          (band_pairIn hR (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))))))))

private lemma band_isRankFunF {B r E X α : ℕ} (hr : BandVar B r) (hE : BandVar B E)
    (hX : BandVar B X) (hα : BandVar B α) : Band B (isRankFunF r E X α) :=
  band_inf (band_inf (band_inf (band_inf
    (band_isOrdF hα)
    (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hα)
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hα)
      (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_inf (band_inf
        (band_mem (Or.inr (by omega)) hX)
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_mem (Or.inr (by omega)) hX))
        (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hr (Or.inr (by omega)) (Or.inr (by omega))))
      (band_iff (band_pairIn hE (Or.inr (by omega)) (Or.inr (by omega)))
        (band_sup (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))))




private lemma band_isFinOrdF {B n : ℕ} (hn : BandVar B n) : Band B (isFinOrdF n) :=
  band_inf (band_isOrdF hn)
    (band_all (band_imp (band_sup (band_mem (Or.inr (by omega)) hn) (band_eq (Or.inr (by omega)) hn))
      (band_sup (band_isEmpty (Or.inr (by omega)))
        (band_ex (band_isSucc (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isQRShiftF {B a b : ℕ} (ha : BandVar B a) (hb : BandVar B b) :
    Band B (isQRShiftF a b) :=
  band_sup (band_inf (band_isFinOrdF ha) (band_isSucc hb ha))
    (band_inf (band_not (band_isFinOrdF ha)) (band_eq hb ha))

private lemma band_isQRF0F {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    Band B (isQRF0F x y) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hy)
    (band_ex (band_inf (band_mem (Or.inr (by omega)) hx)
      (band_isQRShiftF (Or.inr (by omega)) (Or.inr (by omega))))))

private lemma band_isQRF1F {B x y : ℕ} (hx : BandVar B x) (hy : BandVar B y) :
    Band B (isQRF1F x y) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hy)
    (band_sup (band_isEmpty (Or.inr (by omega)))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hx)
        (band_isQRShiftF (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isFlatPairF {B p x y : ℕ} (hp : BandVar B p) (hx : BandVar B x) (hy : BandVar B y) :
    Band B (isFlatPairF p x y) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hp)
    (band_sup
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hx)
        (band_isQRF0F (Or.inr (by omega)) (Or.inr (by omega)))))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hy)
        (band_isQRF1F (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_inFlatSecF {B a x y : ℕ} (ha : BandVar B a) (hx : BandVar B x) (hy : BandVar B y) :
    Band B (inFlatSecF a x y) :=
  band_ex (band_inf (band_isFlatPairF (Or.inr (by omega)) hx hy) (band_mem (Or.inr (by omega)) ha))

private lemma band_isFlatSecF {B a x s : ℕ} (ha : BandVar B a) (hx : BandVar B x) (hs : BandVar B s) :
    Band B (isFlatSecF a x s) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hs) (band_inFlatSecF ha hx (Or.inr (by omega))))

private lemma band_inFlatFamF {B a b c : ℕ} (ha : BandVar B a) (hb : BandVar B b) (hc : BandVar B c) :
    Band B (inFlatFamF a b c) :=
  band_ex (band_inf (band_mem (Or.inr (by omega)) hb) (band_isFlatSecF ha (Or.inr (by omega)) hc))

private lemma band_isFlatFunF {B x v : ℕ} (hx : BandVar B x) (hv : BandVar B v) :
    Band B (isFlatFunF x v) :=
  band_inf (band_inf (band_subset hx hv)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hv)
      (band_ex (band_inf (band_mem (Or.inr (by omega)) hv)
        (band_inFlatSecF hx (Or.inr (by omega)) (Or.inr (by omega))))))))
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_mem (Or.inr (by omega)) hv)
        (band_inFlatSecF hx (Or.inr (by omega)) (Or.inr (by omega))))
        (band_inFlatSecF hx (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_inCanonExtF {B x v y z : ℕ} (hx : BandVar B x) (hv : BandVar B v)
    (hy : BandVar B y) (hz : BandVar B z) : Band B (inCanonExtF x v y z) :=
  band_ex (band_ex (band_ex (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf
    (band_mem (Or.inr (by omega)) hv) (band_mem (Or.inr (by omega)) hv))
    (band_inFlatSecF hx (Or.inr (by omega)) (Or.inr (by omega))))
    (band_inFlatSecF hx (Or.inr (by omega)) (Or.inr (by omega))))
    (band_all (band_imp (band_inFlatFamF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
      (band_mem (Or.inr (by omega)) hy))))
    (band_inFlatFamF (Or.inr (by omega)) (Or.inr (by omega)) hz)))))

private lemma band_injectsF {B A B' : ℕ} (hA : BandVar B A) (hB : BandVar B B') :
    Band B (injectsF A B') :=
  band_ex (band_inf (band_isFunF (Or.inr (by omega)) hA hB)
    (band_all (band_all (band_all (band_imp
      (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) hA))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
      (band_eq (Or.inr (by omega)) (Or.inr (by omega))))))))

private lemma band_isCardF {B κ : ℕ} (hκ : BandVar B κ) : Band B (isCardF κ) :=
  band_inf (band_isOrdF hκ)
    (band_all (band_imp (band_mem (Or.inr (by omega)) hκ) (band_not (band_injectsF hκ (Or.inr (by omega))))))

private lemma band_hasCfGtF {B μ lam : ℕ} (hμ : BandVar B μ) (hlam : BandVar B lam) :
    Band B (hasCfGtF μ lam) :=
  band_all (band_imp (band_isFunF (Or.inr (by omega)) hlam hμ)
    (band_ex (band_inf (band_mem (Or.inr (by omega)) hμ)
      (band_all (band_all (band_imp
        (band_inf (band_mem (Or.inr (by omega)) hlam)
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))

private lemma band_isRegCardWithWF {B κ w : ℕ} (hκ : BandVar B κ) (hw : BandVar B w) :
    Band B (isRegCardWithWF κ w) :=
  band_inf (band_inf (band_isCardF hκ) (band_subset hw hκ))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hκ) (band_hasCfGtF hκ (Or.inr (by omega)))))

private lemma band_isThetaF {B t X : ℕ} (ht : BandVar B t) (hX : BandVar B X) :
    Band B (isThetaF t X) :=
  band_inf (band_inf (band_isOrdF ht) (band_not (band_ex (band_isPartSurjF (Or.inr (by omega)) hX ht))))
    (band_all (band_imp (band_mem (Or.inr (by omega)) ht)
      (band_ex (band_isPartSurjF (Or.inr (by omega)) hX (Or.inr (by omega))))))


end PureFormulas

section Semantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReduct : setLang.Structure M := incl.reduct M

def IsLimOrdZ (η : M) : Prop :=
  IsOrdZ η ∧ (∃ z : M, MemZ z η) ∧ ∀ τ : M, MemZ τ η → ∃ s : M, IsSuccZ s τ ∧ MemZ s η

def IsGoodCol (f A R : M) : Prop :=
  (∀ p : M, MemZ p f → ∃ x y : M, MemZ x A ∧ IsPairZ p x y) ∧
  (∀ x y₁ y₂ : M, PairInZ f x y₁ → PairInZ f x y₂ → y₁ = y₂) ∧
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ R y x → (∃ v : M, PairInZ f x v) → ∃ u : M, PairInZ f y u) ∧
  (∀ x v : M, MemZ x A → PairInZ f x v →
    ∀ z : M, MemZ z v ↔ ∃ y : M, MemZ y A ∧ PairInZ R y x ∧ PairInZ f y z)

def IsRankFunZ (r E X α : M) : Prop :=
  IsOrdZ α ∧
  (∀ x : M, MemZ x X → PairInZ E x x → ∃ ξ : M, MemZ ξ α ∧ PairInZ r x ξ) ∧
  (∀ x ξ₁ ξ₂ : M, MemZ x X → PairInZ E x x → PairInZ r x ξ₁ → PairInZ r x ξ₂ → ξ₁ = ξ₂) ∧
  (∀ ξ : M, MemZ ξ α → ∃ x : M, MemZ x X ∧ PairInZ E x x ∧ PairInZ r x ξ) ∧
  (∀ x y ξ ζ : M, MemZ x X → PairInZ E x x → MemZ y X → PairInZ E y y →
    PairInZ r x ξ → PairInZ r y ζ → (PairInZ E x y ↔ (MemZ ξ ζ ∨ ξ = ζ)))



def IsFlatFunZ (x v : M) : Prop :=
  SubZ x v ∧
  (∀ a : M, MemZ a v → ∃ b : M, MemZ b v ∧ InFlatSecZ x a b) ∧
  (∀ a b₁ b₂ : M, MemZ a v → InFlatSecZ x a b₁ → InFlatSecZ x a b₂ → b₁ = b₂)

def InCanonExtZ (x v y z : M) : Prop :=
  ∃ a b a' b' : M,
    MemZ a v ∧ MemZ b v ∧ InFlatSecZ x a a' ∧ InFlatSecZ x b b' ∧
    (∀ d : M, InFlatFamZ a b d → MemZ d y) ∧
    InFlatFamZ a' b' z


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


private lemma r_isGoodColF (v : ℕ → M) {f A R : ℕ}
    (hf : f < 1000) (hA : A < 1000) (hR : R < 1000) :
    Formula.Realize (isGoodColF f A R) v ↔ IsGoodCol (v f) (v A) (v R) := by
  simp only [isGoodColF, IsGoodCol, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, realize_mem, realize_eq,
    r_isPair (z := 2110) (a := 2111) (b := 2112) _ (by omega)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
    r_pairIn (f := f) (a := 2111) (b := 2112) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2111) (b := 2113) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := R) (a := 2114) (b := 2111) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2114) (b := 2115) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2114) (b := 2116) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2110), Function.update_of_ne (by omega : f ≠ 2111),
    Function.update_of_ne (by omega : f ≠ 2112), Function.update_of_ne (by omega : f ≠ 2113),
    Function.update_of_ne (by omega : f ≠ 2114), Function.update_of_ne (by omega : f ≠ 2115),
    Function.update_of_ne (by omega : f ≠ 2116),
    Function.update_of_ne (by omega : A ≠ 2110), Function.update_of_ne (by omega : A ≠ 2111),
    Function.update_of_ne (by omega : A ≠ 2112), Function.update_of_ne (by omega : A ≠ 2114),
    Function.update_of_ne (by omega : A ≠ 2116),
    Function.update_of_ne (by omega : R ≠ 2111), Function.update_of_ne (by omega : R ≠ 2112),
    Function.update_of_ne (by omega : R ≠ 2114), Function.update_of_ne (by omega : R ≠ 2116),
    Function.update_of_ne (by omega : (2110 : ℕ) ≠ 2111), Function.update_of_ne (by omega : (2110 : ℕ) ≠ 2112),
    Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2112), Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2113),
    Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2114), Function.update_of_ne (by omega : (2111 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : (2112 : ℕ) ≠ 2113), Function.update_of_ne (by omega : (2112 : ℕ) ≠ 2116),
    Function.update_of_ne (by omega : (2114 : ℕ) ≠ 2115), Function.update_of_ne (by omega : (2116 : ℕ) ≠ 2114)]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, fun x y₁ y₂ p1 p2 => h2 x y₁ y₂ ⟨p1, p2⟩,
      fun x y hx hy hr hv => h3 x y ⟨⟨⟨hx, hy⟩, hr⟩, hv⟩,
      fun x u hx hu z => by rw [h4 x u ⟨hx, hu⟩ z]; exact exists_congr fun y => and_assoc⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, fun x y₁ y₂ ⟨p1, p2⟩ => h2 x y₁ y₂ p1 p2⟩,
      fun x y ⟨⟨⟨hx, hy⟩, hr⟩, hv⟩ => h3 x y hx hy hr hv⟩,
      fun x u ⟨hx, hu⟩ z => by rw [h4 x u hx hu z]; exact exists_congr fun y => and_assoc.symm⟩

private lemma r_isRankFunF (v : ℕ → M) {r E X α : ℕ}
    (hr : r < 1000) (hE : E < 1000) (hX : X < 1000) (hα : α < 1000) :
    Formula.Realize (isRankFunF r E X α) v ↔ IsRankFunZ (v r) (v E) (v X) (v α) := by
  simp only [isRankFunF, IsRankFunZ, Formula.realize_inf, realize_all, realize_ex,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_sup, realize_mem, realize_eq,
    r_isOrdF (α := α) _ (Or.inl (by omega)),
    r_pairIn (f := E) (a := 2130) (b := 2130) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := E) (a := 2133) (b := 2133) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := E) (a := 2130) (b := 2133) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := r) (a := 2130) (b := 2131) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := r) (a := 2130) (b := 2132) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := r) (a := 2133) (b := 2132) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  simp only [Function.update_self,
    Function.update_of_ne (by omega : r ≠ 2130), Function.update_of_ne (by omega : r ≠ 2131),
    Function.update_of_ne (by omega : r ≠ 2132), Function.update_of_ne (by omega : r ≠ 2133),
    Function.update_of_ne (by omega : E ≠ 2130), Function.update_of_ne (by omega : E ≠ 2131),
    Function.update_of_ne (by omega : E ≠ 2132), Function.update_of_ne (by omega : E ≠ 2133),
    Function.update_of_ne (by omega : X ≠ 2130), Function.update_of_ne (by omega : X ≠ 2131),
    Function.update_of_ne (by omega : X ≠ 2132), Function.update_of_ne (by omega : X ≠ 2133),
    Function.update_of_ne (by omega : α ≠ 2130), Function.update_of_ne (by omega : α ≠ 2131),
    Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2131), Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2130 : ℕ) ≠ 2133), Function.update_of_ne (by omega : (2131 : ℕ) ≠ 2132),
    Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2131), Function.update_of_ne (by omega : (2133 : ℕ) ≠ 2132)]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨h0,
      fun x hx he => h1 x ⟨hx, he⟩,
      fun x ξ₁ ξ₂ hx he p1 p2 => h2 x ξ₁ ξ₂ ⟨⟨⟨hx, he⟩, p1⟩, p2⟩,
      fun ξ hξ => by simpa [and_assoc] using h3 ξ hξ,
      fun x y ξ ζ hx hxe hy hye px py => h4 x y ξ ζ ⟨⟨⟨⟨⟨hx, hxe⟩, hy⟩, hye⟩, px⟩, py⟩⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨h0, fun x ⟨hx, he⟩ => h1 x hx he⟩,
      fun x ξ₁ ξ₂ ⟨⟨⟨hx, he⟩, p1⟩, p2⟩ => h2 x ξ₁ ξ₂ hx he p1 p2⟩,
      fun ξ hξ => by simpa [and_assoc] using h3 ξ hξ⟩,
      fun x y ξ ζ ⟨⟨⟨⟨⟨hx, hxe⟩, hy⟩, hye⟩, px⟩, py⟩ => h4 x y ξ ζ hx hxe hy hye px py⟩




private lemma r_isFinOrdF (v : ℕ → M) {n : ℕ} (hn : n < 1000 ∨ 2152 ≤ n) :
    Formula.Realize (isFinOrdF n) v ↔ IsFinOrdZ (v n) := by
  simp only [isFinOrdF, IsFinOrdZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_sup, realize_ex, realize_mem, realize_eq,
    r_isOrdF (α := n) _ (by omega), r_isEmpty (x := 2150) _ (by omega),
    r_isSucc (s := 2150) (z := 2151) _ (by omega) (by omega),
    Function.update_self, Function.update_of_ne (by omega : n ≠ 2150),
    Function.update_of_ne (by omega : (2150 : ℕ) ≠ 2151)]

private lemma r_isQRShiftF (v : ℕ → M) {a b : ℕ}
    (ha : a < 1000 ∨ 2152 ≤ a) (hb : b < 1000 ∨ 2152 ≤ b) :
    Formula.Realize (isQRShiftF a b) v ↔ IsQRShiftZ (v a) (v b) := by
  simp only [isQRShiftF, IsQRShiftZ, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    realize_eq, r_isFinOrdF (n := a) _ ha, r_isSucc (s := b) (z := a) _ (by omega) (by omega)]

private lemma r_isQRF0F (v : ℕ → M) {x y : ℕ}
    (hx : x < 1000 ∨ 2154 ≤ x) (hy : y < 1000 ∨ 2154 ≤ y) :
    Formula.Realize (isQRF0F x y) v ↔ IsQRF0Z (v x) (v y) := by
  simp only [isQRF0F, IsQRF0Z, realize_all, Formula.realize_iff, realize_ex, Formula.realize_inf,
    realize_mem, r_isQRShiftF (a := 2153) (b := 2152) _ (Or.inr (by omega)) (Or.inr (by omega)),
    Function.update_self, Function.update_of_ne (by omega : x ≠ 2152),
    Function.update_of_ne (by omega : x ≠ 2153), Function.update_of_ne (by omega : y ≠ 2152),
    Function.update_of_ne (by omega : (2152 : ℕ) ≠ 2153)]

private lemma r_isQRF1F (v : ℕ → M) {x y : ℕ}
    (hx : x < 1000 ∨ 2156 ≤ x) (hy : y < 1000 ∨ 2156 ≤ y) :
    Formula.Realize (isQRF1F x y) v ↔ IsQRF1Z (v x) (v y) := by
  simp only [isQRF1F, IsQRF1Z, realize_all, Formula.realize_iff, Formula.realize_sup, realize_ex,
    Formula.realize_inf, realize_mem, r_isEmpty (x := 2154) _ (by omega),
    r_isQRShiftF (a := 2155) (b := 2154) _ (Or.inr (by omega)) (Or.inr (by omega)),
    Function.update_self, Function.update_of_ne (by omega : x ≠ 2154),
    Function.update_of_ne (by omega : x ≠ 2155), Function.update_of_ne (by omega : y ≠ 2154),
    Function.update_of_ne (by omega : (2154 : ℕ) ≠ 2155)]

private lemma r_isFlatPairF (v : ℕ → M) {p x y : ℕ}
    (hp : p < 1000 ∨ 2159 ≤ p) (hx : x < 1000 ∨ 2159 ≤ x) (hy : y < 1000 ∨ 2159 ≤ y) :
    Formula.Realize (isFlatPairF p x y) v ↔ IsFlatPairZ (v p) (v x) (v y) := by
  simp only [isFlatPairF, IsFlatPairZ, realize_all, Formula.realize_iff, Formula.realize_sup,
    realize_ex, Formula.realize_inf, realize_mem,
    r_isQRF0F (x := 2157) (y := 2156) _ (Or.inr (by omega)) (Or.inr (by omega)),
    r_isQRF1F (x := 2158) (y := 2156) _ (Or.inr (by omega)) (Or.inr (by omega)),
    Function.update_self, Function.update_of_ne (by omega : p ≠ 2156),
    Function.update_of_ne (by omega : x ≠ 2156), Function.update_of_ne (by omega : x ≠ 2157),
    Function.update_of_ne (by omega : y ≠ 2156), Function.update_of_ne (by omega : y ≠ 2158),
    Function.update_of_ne (by omega : (2156 : ℕ) ≠ 2157),
    Function.update_of_ne (by omega : (2156 : ℕ) ≠ 2158)]

private lemma r_inFlatSecF (v : ℕ → M) {a x y : ℕ}
    (ha : a < 1000 ∨ 2160 ≤ a) (hx : x < 1000 ∨ 2160 ≤ x) (hy : y < 1000 ∨ 2160 ≤ y) :
    Formula.Realize (inFlatSecF a x y) v ↔ InFlatSecZ (v a) (v x) (v y) := by
  simp only [inFlatSecF, InFlatSecZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isFlatPairF (p := 2159) (x := x) (y := y) _ (Or.inr (by omega)) (by omega) (by omega),
    Function.update_self, Function.update_of_ne (by omega : a ≠ 2159),
    Function.update_of_ne (by omega : x ≠ 2159), Function.update_of_ne (by omega : y ≠ 2159)]

private lemma r_isFlatSecF (v : ℕ → M) {a x s : ℕ}
    (ha : a < 1000 ∨ 2161 ≤ a) (hx : x < 1000 ∨ 2161 ≤ x) (hs : s < 1000 ∨ 2161 ≤ s) :
    Formula.Realize (isFlatSecF a x s) v ↔ IsFlatSecZ (v a) (v x) (v s) := by
  simp only [isFlatSecF, IsFlatSecZ, realize_all, Formula.realize_iff, realize_mem,
    r_inFlatSecF (a := a) (x := x) (y := 2160) _ (by omega) (by omega) (Or.inr (by omega)),
    Function.update_self, Function.update_of_ne (by omega : a ≠ 2160),
    Function.update_of_ne (by omega : x ≠ 2160), Function.update_of_ne (by omega : s ≠ 2160)]

private lemma r_inFlatFamF (v : ℕ → M) {a b c : ℕ}
    (ha : a < 1000 ∨ 2162 ≤ a) (hb : b < 1000 ∨ 2162 ≤ b) (hc : c < 1000 ∨ 2162 ≤ c) :
    Formula.Realize (inFlatFamF a b c) v ↔ InFlatFamZ (v a) (v b) (v c) := by
  simp only [inFlatFamF, InFlatFamZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isFlatSecF (a := a) (x := 2161) (s := c) _ (by omega) (Or.inr (by omega)) (by omega),
    Function.update_self, Function.update_of_ne (by omega : a ≠ 2161),
    Function.update_of_ne (by omega : b ≠ 2161), Function.update_of_ne (by omega : c ≠ 2161)]

private lemma r_isFlatFunF (v : ℕ → M) {x u : ℕ}
    (hx : x < 1000 ∨ 2165 ≤ x) (hu : u < 1000 ∨ 2165 ≤ u) :
    Formula.Realize (isFlatFunF x u) v ↔ IsFlatFunZ (v x) (v u) := by
  simp only [isFlatFunF, IsFlatFunZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    realize_ex, realize_mem, realize_eq,
    r_subset (x := x) (y := u) _ (by omega) (by omega),
    r_inFlatSecF (a := x) (x := 2162) (y := 2163) _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    r_inFlatSecF (a := x) (x := 2162) (y := 2164) _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    Function.update_self,
    Function.update_of_ne (by omega : x ≠ 2162), Function.update_of_ne (by omega : x ≠ 2163),
    Function.update_of_ne (by omega : x ≠ 2164),
    Function.update_of_ne (by omega : u ≠ 2162), Function.update_of_ne (by omega : u ≠ 2163),
    Function.update_of_ne (by omega : u ≠ 2164),
    Function.update_of_ne (by omega : (2162 : ℕ) ≠ 2163),
    Function.update_of_ne (by omega : (2162 : ℕ) ≠ 2164),
    Function.update_of_ne (by omega : (2163 : ℕ) ≠ 2164), and_imp, and_assoc]

private lemma r_inCanonExtF (v : ℕ → M) {x u y z : ℕ}
    (hx : x < 1000 ∨ 2170 ≤ x) (hu : u < 1000 ∨ 2170 ≤ u)
    (hy : y < 1000 ∨ 2170 ≤ y) (hz : z < 1000 ∨ 2170 ≤ z) :
    Formula.Realize (inCanonExtF x u y z) v ↔ InCanonExtZ (v x) (v u) (v y) (v z) := by
  simp only [inCanonExtF, InCanonExtZ, realize_ex, Formula.realize_inf, realize_all,
    Formula.realize_imp, realize_mem,
    r_inFlatSecF (a := x) (x := 2165) (y := 2167) _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    r_inFlatSecF (a := x) (x := 2166) (y := 2168) _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
    r_inFlatFamF (a := 2165) (b := 2166) (c := 2169) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_inFlatFamF (a := 2167) (b := 2168) (c := z) _ (Or.inr (by omega)) (Or.inr (by omega)) (by omega),
    Function.update_self,
    Function.update_of_ne (by omega : x ≠ 2165), Function.update_of_ne (by omega : x ≠ 2166),
    Function.update_of_ne (by omega : x ≠ 2167), Function.update_of_ne (by omega : x ≠ 2168),
    Function.update_of_ne (by omega : u ≠ 2165), Function.update_of_ne (by omega : u ≠ 2166),
    Function.update_of_ne (by omega : u ≠ 2167), Function.update_of_ne (by omega : u ≠ 2168),
    Function.update_of_ne (by omega : y ≠ 2165), Function.update_of_ne (by omega : y ≠ 2166),
    Function.update_of_ne (by omega : y ≠ 2167), Function.update_of_ne (by omega : y ≠ 2168),
    Function.update_of_ne (by omega : y ≠ 2169),
    Function.update_of_ne (by omega : z ≠ 2165), Function.update_of_ne (by omega : z ≠ 2166),
    Function.update_of_ne (by omega : z ≠ 2167), Function.update_of_ne (by omega : z ≠ 2168),
    Function.update_of_ne (by omega : (2165 : ℕ) ≠ 2166), Function.update_of_ne (by omega : (2165 : ℕ) ≠ 2167),
    Function.update_of_ne (by omega : (2165 : ℕ) ≠ 2168), Function.update_of_ne (by omega : (2165 : ℕ) ≠ 2169),
    Function.update_of_ne (by omega : (2166 : ℕ) ≠ 2167), Function.update_of_ne (by omega : (2166 : ℕ) ≠ 2168),
    Function.update_of_ne (by omega : (2166 : ℕ) ≠ 2169),
    Function.update_of_ne (by omega : (2167 : ℕ) ≠ 2168), and_assoc]

private lemma r_injectsF (v : ℕ → M) {A B : ℕ}
    (hA : A < 1000 ∨ 2174 ≤ A) (hB : B < 1000 ∨ 2174 ≤ B) :
    Formula.Realize (injectsF A B) v ↔ InjectsZ (v A) (v B) := by
  simp only [injectsF, InjectsZ, IsInjZ, realize_ex, Formula.realize_inf, realize_all, Formula.realize_imp,
    realize_mem, realize_eq,
    r_isFunF (f := 2170) (A := A) (B := B) _ (Or.inr (by omega)) (by omega) (by omega),
    r_pairIn (f := 2170) (a := 2171) (b := 2173) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2170) (a := 2172) (b := 2173) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    Function.update_self,
    Function.update_of_ne (by omega : A ≠ 2170), Function.update_of_ne (by omega : A ≠ 2171),
    Function.update_of_ne (by omega : A ≠ 2172), Function.update_of_ne (by omega : A ≠ 2173),
    Function.update_of_ne (by omega : B ≠ 2170),
    Function.update_of_ne (by omega : (2170 : ℕ) ≠ 2171), Function.update_of_ne (by omega : (2170 : ℕ) ≠ 2172),
    Function.update_of_ne (by omega : (2170 : ℕ) ≠ 2173),
    Function.update_of_ne (by omega : (2171 : ℕ) ≠ 2172), Function.update_of_ne (by omega : (2171 : ℕ) ≠ 2173),
    Function.update_of_ne (by omega : (2172 : ℕ) ≠ 2173), and_imp]

private lemma r_isCardF (v : ℕ → M) {κ : ℕ} (hκ : κ < 1000 ∨ 2175 ≤ κ) :
    Formula.Realize (isCardF κ) v ↔ IsCardZ (v κ) := by
  simp only [isCardF, IsCardZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_not, realize_mem,
    r_isOrdF (α := κ) _ (by omega),
    r_injectsF (A := κ) (B := 2174) _ (by omega) (Or.inr (by omega)),
    Function.update_self, Function.update_of_ne (by omega : κ ≠ 2174)]

private lemma r_hasCfGtF (v : ℕ → M) {μ lam : ℕ}
    (hμ : μ < 1000 ∨ 2179 ≤ μ) (hlam : lam < 1000 ∨ 2179 ≤ lam) :
    Formula.Realize (hasCfGtF μ lam) v ↔ HasCfGtZ (v μ) (v lam) := by
  simp only [hasCfGtF, HasCfGtZ, realize_all, Formula.realize_imp, realize_ex, Formula.realize_inf,
    realize_mem,
    r_isFunF (f := 2175) (A := lam) (B := μ) _ (Or.inr (by omega)) (by omega) (by omega),
    r_pairIn (f := 2175) (a := 2177) (b := 2178) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    Function.update_self,
    Function.update_of_ne (by omega : μ ≠ 2175), Function.update_of_ne (by omega : μ ≠ 2176),
    Function.update_of_ne (by omega : lam ≠ 2175), Function.update_of_ne (by omega : lam ≠ 2176),
    Function.update_of_ne (by omega : lam ≠ 2177), Function.update_of_ne (by omega : lam ≠ 2178),
    Function.update_of_ne (by omega : (2175 : ℕ) ≠ 2176), Function.update_of_ne (by omega : (2175 : ℕ) ≠ 2177),
    Function.update_of_ne (by omega : (2175 : ℕ) ≠ 2178),
    Function.update_of_ne (by omega : (2176 : ℕ) ≠ 2177), Function.update_of_ne (by omega : (2176 : ℕ) ≠ 2178),
    Function.update_of_ne (by omega : (2177 : ℕ) ≠ 2178), and_imp]

private lemma r_isRegCardWithWF (v : ℕ → M) {κ w : ℕ}
    (hκ : κ < 1000 ∨ 2180 ≤ κ) (hw : w < 1000 ∨ 2180 ≤ w) :
    Formula.Realize (isRegCardWithWF κ w) v ↔
      IsCardZ (v κ) ∧ SubZ (v w) (v κ) ∧ ∀ α : M, MemZ α (v κ) → HasCfGtZ (v κ) α := by
  simp only [isRegCardWithWF, Formula.realize_inf, realize_all, Formula.realize_imp, realize_mem,
    r_isCardF (κ := κ) _ (by omega), r_subset (x := w) (y := κ) _ (by omega) (by omega),
    r_hasCfGtF (μ := κ) (lam := 2179) _ (by omega) (Or.inr (by omega)),
    Function.update_self, Function.update_of_ne (by omega : κ ≠ 2179), and_assoc]

private lemma r_isThetaF (v : ℕ → M) {t X : ℕ}
    (ht : t < 1000 ∨ 2182 ≤ t) (hX : X < 1000 ∨ 2182 ≤ X) :
    Formula.Realize (isThetaF t X) v ↔ IsThetaZ (v t) (v X) := by
  simp only [isThetaF, IsThetaZ, Formula.realize_inf, Formula.realize_not, realize_ex, realize_all,
    Formula.realize_imp, realize_mem,
    r_isOrdF (α := t) _ (by omega),
    r_isPartSurjF (q := 2180) (X := X) (β := t) _ (Or.inr (by omega)) (by omega) (by omega),
    r_isPartSurjF (q := 2180) (X := X) (β := 2181) _ (Or.inr (by omega)) (by omega) (Or.inr (by omega)),
    Function.update_self,
    Function.update_of_ne (by omega : t ≠ 2180), Function.update_of_ne (by omega : t ≠ 2181),
    Function.update_of_ne (by omega : X ≠ 2180), Function.update_of_ne (by omega : X ≠ 2181),
    Function.update_of_ne (by omega : (2181 : ℕ) ≠ 2180), and_assoc]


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
    (env : ℕ → M) (step : M → M)
    (hstep_r : ∀ (v : ℕ → M) (y₁ y₂ : M),
      (∀ k : ℕ, 30 ≤ k → k < 100 → v k = env k) →
      (Formula.Realize stepF (Function.update (Function.update v 23 y₁) 24 y₂) ↔ y₂ = step y₁))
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
  let va : ℕ → M := Function.update env 2 a₀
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
        y₂ = step y₁ := fun _ _ y₁ y₂ => hstep_r _ y₁ y₂ (fun k hk1 _ => by
      simp [va, Function.update_of_ne (by omega : k ≠ 26), Function.update_of_ne (by omega : k ≠ 22),
        Function.update_of_ne (by omega : k ≠ 20), Function.update_of_ne (by omega : k ≠ 1),
        Function.update_of_ne (by omega : k ≠ 0), Function.update_of_ne (by omega : k ≠ 2)])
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


/-! ### Part 3: Prewellorder rank collapse, Lindenbaum number `θ(X)`, cofinality, and `η ⇀ η × η` -/

def IsStrictWF (A R : M) : Prop :=
  (∀ x : M, MemZ x A → ¬ PairInZ R x x) ∧
  (∀ x y z : M, MemZ x A → MemZ y A → MemZ z A → PairInZ R x y → PairInZ R y z → PairInZ R x z) ∧
  (∀ X : M, SubZ X A → (∃ x : M, MemZ x X) → ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ PairInZ R y m)

def IsPWO (A E : M) : Prop :=
  (∀ x y : M, MemZ x A → MemZ y A → PairInZ E x y ∨ PairInZ E y x) ∧
  (∀ x y z : M, MemZ x A → MemZ y A → MemZ z A → PairInZ E x y → PairInZ E y z → PairInZ E x z) ∧
  (∀ X : M, SubZ X A → (∃ x : M, MemZ x X) →
    ∃ m : M, MemZ m X ∧ ∀ y : M, MemZ y X → ¬ (PairInZ E y m ∧ ¬ PairInZ E m y))

private lemma goodCol_agree {A R f₁ f₂ : M} (hwf : IsStrictWF A R)
    (hf₁ : IsGoodCol f₁ A R) (hf₂ : IsGoodCol f₂ A R) :
    ∀ x v₁ v₂ : M, MemZ x A → PairInZ f₁ x v₁ → PairInZ f₂ x v₂ → v₁ = v₂ := by
  let diffF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (pairIn 2 0 20) ⊓ incl.onBoundedFormula (pairIn 3 0 21) ⊓ ∼(eqJ 20 21)))
  have hSafe : SafeJ diffF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let v : ℕ → M := Function.update (Function.update (fun _ => A) 2 f₁) 3 f₂
  obtain ⟨X, hX⟩ := ax_sepJ hM diffF 0 (by omega) hSafe A v
  have hXspec : ∀ x : M, MemZ x X ↔
      MemZ x A ∧ ∃ v₁ v₂ : M, PairInZ f₁ x v₁ ∧ PairInZ f₂ x v₂ ∧ v₁ ≠ v₂ := fun x => by
    rw [hX x]
    refine and_congr_right fun _ => ?_
    simp only [diffF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_eqJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 3) (a := 0) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, v]
    simp [and_assoc]
  intro x v₁ v₂ hxA p1 p2
  by_contra hne
  obtain ⟨m, hmX, hmin⟩ := hwf.2.2 X (fun z hz => ((hXspec z).mp hz).1)
    ⟨x, (hXspec x).mpr ⟨hxA, v₁, v₂, p1, p2, hne⟩⟩
  obtain ⟨hmA, u₁, u₂, hp1, hp2, hune⟩ := (hXspec m).mp hmX
  refine hune (ax_ext hM u₁ u₂ fun z => ?_)
  rw [hf₁.2.2.2 m u₁ hmA hp1 z, hf₂.2.2.2 m u₂ hmA hp2 z]
  constructor
  · rintro ⟨y, hyA, hrym, hfyz⟩
    obtain ⟨w, hfyw⟩ := hf₂.2.2.1 m y hmA hyA hrym ⟨u₂, hp2⟩
    have hzw : z = w := by
      by_contra hne'
      exact hmin y ((hXspec y).mpr ⟨hyA, z, w, hfyz, hfyw, hne'⟩) hrym
    exact ⟨y, hyA, hrym, hzw ▸ hfyw⟩
  · rintro ⟨y, hyA, hrym, hfyz⟩
    obtain ⟨w, hfyw⟩ := hf₁.2.2.1 m y hmA hyA hrym ⟨u₁, hp1⟩
    have hzw : w = z := by
      by_contra hne'
      exact hmin y ((hXspec y).mpr ⟨hyA, w, z, hfyw, hfyz, hne'⟩) hrym
    exact ⟨y, hyA, hrym, hzw.symm ▸ hfyw⟩

/-- Generic rank collapse for any strict transitive well-founded relation `(A, R)` in pure `ZF`. -/
private lemma strictWF_collapse {A R : M} (hwf : IsStrictWF A R) :
    ∃ f : M,
      (∀ x : M, MemZ x A → ∃ v : M, PairInZ f x v) ∧
      (∀ x v₁ v₂ : M, MemZ x A → PairInZ f x v₁ → PairInZ f x v₂ → v₁ = v₂) ∧
      (∀ x v : M, MemZ x A → PairInZ f x v →
        ∀ z : M, MemZ z v ↔ ∃ y : M, MemZ y A ∧ PairInZ R y x ∧ PairInZ f y z) := by
  let colValF : SFormulaJ :=
    exJ 20 (incl.onBoundedFormula (isGoodColF 20 2 3) ⊓ incl.onBoundedFormula (pairIn 20 0 1))
  have hStepCol : StepSafeJ colValF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isGoodColF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
  let vAR : ℕ → M := Function.update (Function.update (fun _ => A) 2 A) 3 R
  have hcolVal : ∀ x u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u) ↔
      ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := fun x u => by
    simp only [colValF, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isGoodColF (f := 20) (A := 2) (R := 3) _ (by omega) (by omega) (by omega),
      r_pairIn (f := 20) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vAR]
    simp
  have htot : ∀ x : M, MemZ x A → ∃ u : M, ∃ f : M, IsGoodCol f A R ∧ PairInZ f x u := by
    let badF : SFormulaJ := ∼(exJ 1 colValF)
    have hSafeBad : SafeJ badF := bandJ_not (bandJ_exJ (bandJ_mono (by omega) hStepCol))
    obtain ⟨X, hX⟩ := ax_sepJ hM badF 0 (by omega) hSafeBad A vAR
    have hXspec : ∀ x : M, MemZ x X ↔ MemZ x A ∧ ¬ ∃ u f : M, IsGoodCol f A R ∧ PairInZ f x u := fun x => by
      rw [hX x]
      refine and_congr_right fun _ => ?_
      simp only [badF, Formula.realize_not, realize_exJ]
      exact not_congr (exists_congr fun u => hcolVal x u)
    intro x hxA
    by_contra hno
    obtain ⟨m, hmX, hmin⟩ := hwf.2.2 X (fun z hz => ((hXspec z).mp hz).1)
      ⟨x, (hXspec x).mpr ⟨hxA, hno⟩⟩
    obtain ⟨hmA, hmno⟩ := (hXspec m).mp hmX
    let predF : SFormulaJ := incl.onBoundedFormula (pairIn 3 0 4)
    have hSafePred : SafeJ predF :=
      bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨Pred, hPred⟩ := ax_sepJ hM predF 0 (by omega) hSafePred A (Function.update vAR 4 m)
    have hPredSpec : ∀ y : M, MemZ y Pred ↔ MemZ y A ∧ PairInZ R y m := fun y => by
      rw [hPred y]
      simp only [predF, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 0) (b := 4) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vAR]
      simp
    have hPredUniq : ∀ y : M, MemZ y Pred →
        ∃ u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 y) 1 u) ∧
          ∀ u' : M, Formula.Realize colValF (Function.update (Function.update vAR 0 y) 1 u') → u' = u := by
      intro y hyP
      obtain ⟨hyA, hrym⟩ := (hPredSpec y).mp hyP
      have hy_has : ∃ u f : M, IsGoodCol f A R ∧ PairInZ f y u := by
        by_contra hyno; exact hmin y ((hXspec y).mpr ⟨hyA, hyno⟩) hrym
      obtain ⟨u, f, hf, hfyu⟩ := hy_has
      refine ⟨u, (hcolVal y u).mpr ⟨f, hf, hfyu⟩, fun u' hu' => ?_⟩
      obtain ⟨f', hf', hf'yu'⟩ := (hcolVal y u').mp hu'
      exact goodCol_agree hM hwf hf' hf y u' u hyA hf'yu' hfyu
    obtain ⟨g, hg_mem, hg_pair⟩ := ax_graphJ hM colValF hStepCol Pred vAR hPredUniq
    obtain ⟨α, hα⟩ := ax_repl_exactJ hM colValF hStepCol Pred vAR hPredUniq
    obtain ⟨pm, hpm⟩ := exists_kpair hM m α
    obtain ⟨spm, hspm⟩ := exists_sing hM pm
    obtain ⟨g', hg'⟩ := exists_bunion hM g spm
    have hg'_pair : ∀ y u : M, PairInZ g' y u ↔ PairInZ g y u ∨ (y = m ∧ u = α) := fun y u => by
      constructor
      · rintro ⟨p, hp, hpg'⟩
        rcases (hg' p).mp hpg' with hpg | hps
        · exact Or.inl ⟨p, hp, hpg⟩
        · rw [(hspm p).mp hps] at hp; exact Or.inr (kpair_inj hM hp hpm)
      · rintro (⟨p, hp, hpg⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp, (hg' p).mpr (Or.inl hpg)⟩
        · exact ⟨pm, hpm, (hg' pm).mpr (Or.inr ((hspm pm).mpr rfl))⟩
    have hm_not_pred : ¬ MemZ m Pred := fun hmP => hwf.1 m hmA ((hPredSpec m).mp hmP).2
    have hgood : IsGoodCol g' A R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hpg'
        rcases (hg' p).mp hpg' with hpg | hps
        · obtain ⟨y, u, hyP, hp, _⟩ := (hg_mem p).mp hpg
          exact ⟨y, u, ((hPredSpec y).mp hyP).1, hp⟩
        · rw [(hspm p).mp hps]; exact ⟨m, α, hmA, hpm⟩
      · intro y u₁ u₂ h1 h2
        rcases (hg'_pair y u₁).mp h1 with h1g | ⟨hym, hu1⟩
        · obtain ⟨hyP, h1v⟩ := (hg_pair y u₁).mp h1g
          rcases (hg'_pair y u₂).mp h2 with h2g | ⟨hym2, _⟩
          · obtain ⟨_, h2v⟩ := (hg_pair y u₂).mp h2g
            obtain ⟨_, _, huniq⟩ := hPredUniq y hyP
            exact (huniq u₁ h1v).trans (huniq u₂ h2v).symm
          · exact absurd (hym2 ▸ hyP) hm_not_pred
        · rw [hym] at h2
          rcases (hg'_pair m u₂).mp h2 with h2g | ⟨_, hu2⟩
          · exact absurd ((hg_pair m u₂).mp h2g).1 hm_not_pred
          · exact hu1.trans hu2.symm
      · intro x' y hx'A hyA hryx' ⟨v, hxv⟩
        have hyP : MemZ y Pred := by
          rcases (hg'_pair x' v).mp hxv with hxg | ⟨hx'm, _⟩
          · obtain ⟨hx'P, _⟩ := (hg_pair x' v).mp hxg
            exact (hPredSpec y).mpr ⟨hyA, hwf.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
          · rw [hx'm] at hryx'; exact (hPredSpec y).mpr ⟨hyA, hryx'⟩
        obtain ⟨u, hu, _⟩ := hPredUniq y hyP
        exact ⟨u, (hg'_pair y u).mpr (Or.inl ((hg_pair y u).mpr ⟨hyP, hu⟩))⟩
      · intro x' v hx'A hxv z
        rcases (hg'_pair x' v).mp hxv with hxg | ⟨hx'm, hvα⟩
        · obtain ⟨hx'P, hx'v⟩ := (hg_pair x' v).mp hxg
          obtain ⟨f, hf, hfx'v⟩ := (hcolVal x' v).mp hx'v
          rw [hf.2.2.2 x' v hx'A hfx'v z]
          constructor
          · rintro ⟨y, hyA, hryx', hfyz⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr
              ⟨hyA, hwf.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            exact ⟨y, hyA, hryx', (hg'_pair y z).mpr (Or.inl ((hg_pair y z).mpr ⟨hyP, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩))⟩
          · rintro ⟨y, hyA, hryx', hgy⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr
              ⟨hyA, hwf.2.1 y x' m hyA hx'A hmA hryx' ((hPredSpec x').mp hx'P).2⟩
            have hgyg : PairInZ g y z := by
              rcases (hg'_pair y z).mp hgy with h | ⟨hym, _⟩
              · exact h
              · exact absurd (hym ▸ hyP) hm_not_pred
            obtain ⟨_, hyz⟩ := (hg_pair y z).mp hgyg
            obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp hyz
            obtain ⟨u, hfyu⟩ := hf.2.2.1 x' y hx'A hyA hryx' ⟨v, hfx'v⟩
            exact ⟨y, hyA, hryx', goodCol_agree hM hwf hf' hf y z u hyA hf'yz hfyu ▸ hfyu⟩
        · rw [hx'm, hvα, hα z]
          constructor
          · rintro ⟨y, hyP, hyv⟩
            exact ⟨y, ((hPredSpec y).mp hyP).1, ((hPredSpec y).mp hyP).2,
              (hg'_pair y z).mpr (Or.inl ((hg_pair y z).mpr ⟨hyP, hyv⟩))⟩
          · rintro ⟨y, hyA, hrym, hgy⟩
            have hyP : MemZ y Pred := (hPredSpec y).mpr ⟨hyA, hrym⟩
            have hgyg : PairInZ g y z := by
              rcases (hg'_pair y z).mp hgy with h | ⟨hym, _⟩
              · exact h
              · exact absurd (hym ▸ hyP) hm_not_pred
            exact ⟨y, hyP, ((hg_pair y z).mp hgyg).2⟩
    exact hmno ⟨α, g', hgood, (hg'_pair m α).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hAUniq : ∀ x : M, MemZ x A →
      ∃ u : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u) ∧
        ∀ u' : M, Formula.Realize colValF (Function.update (Function.update vAR 0 x) 1 u') → u' = u := by
    intro x hxA
    obtain ⟨u, f, hf, hfxu⟩ := htot x hxA
    refine ⟨u, (hcolVal x u).mpr ⟨f, hf, hfxu⟩, fun u' hu' => ?_⟩
    obtain ⟨f', hf', hf'xu'⟩ := (hcolVal x u').mp hu'
    exact goodCol_agree hM hwf hf' hf x u' u hxA hf'xu' hfxu
  obtain ⟨G, _, hG_pair⟩ := ax_graphJ hM colValF hStepCol A vAR hAUniq
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hxA
    obtain ⟨u, hu, _⟩ := hAUniq x hxA
    exact ⟨u, (hG_pair x u).mpr ⟨hxA, hu⟩⟩
  · intro x v₁ v₂ hxA h1 h2
    obtain ⟨_, _, huniq⟩ := hAUniq x hxA
    exact (huniq v₁ ((hG_pair x v₁).mp h1).2).trans (huniq v₂ ((hG_pair x v₂).mp h2).2).symm
  · intro x v hxA hxv z
    obtain ⟨f, hf, hfxv⟩ := (hcolVal x v).mp ((hG_pair x v).mp hxv).2
    rw [hf.2.2.2 x v hxA hfxv z]
    constructor
    · rintro ⟨y, hyA, hryx, hfyz⟩
      exact ⟨y, hyA, hryx, (hG_pair y z).mpr ⟨hyA, (hcolVal y z).mpr ⟨f, hf, hfyz⟩⟩⟩
    · rintro ⟨y, hyA, hryx, hgyz⟩
      obtain ⟨f', hf', hf'yz⟩ := (hcolVal y z).mp ((hG_pair y z).mp hgyz).2
      obtain ⟨u, hfyu⟩ := hf.2.2.1 x y hxA hyA hryx ⟨v, hfxv⟩
      exact ⟨y, hyA, hryx, goodCol_agree hM hwf hf' hf y z u hyA hf'yz hfyu ▸ hfyu⟩

/-- Every prewellordering `(A, E)` collapses onto a unique rank ordinal `α` via a unique rank surjection `r`. -/
private lemma pwo_rank_collapse {A E : M} (hpwo : IsPWO A E) :
    ∃ α r : M, IsOrdZ α ∧ IsFunZ r A α ∧
      (∀ ξ : M, MemZ ξ α → ∃ x : M, MemZ x A ∧ PairInZ r x ξ) ∧
      (∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
        (PairInZ E x y ↔ (MemZ ξ ζ ∨ ξ = ζ))) ∧
      (∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
        ((PairInZ E x y ∧ ¬ PairInZ E y x) ↔ MemZ ξ ζ)) := by
  obtain ⟨AA, hAA⟩ := exists_cart hM A A
  let strictF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      ∼(incl.onBoundedFormula (pairIn 1 21 20))))
  have hSafeS : SafeJ strictF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_not (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨R, hR⟩ := ax_sepJ hM strictF 0 (by omega) hSafeS AA (Function.update (fun _ => E) 1 E)
  have hR_pair : ∀ x y : M, MemZ x A → MemZ y A →
      (PairInZ R x y ↔ PairInZ E x y ∧ ¬ PairInZ E y x) := fun x y hxA hyA => by
    constructor
    · rintro ⟨p, hp, hpR⟩
      have hp' := ((hR p).mp hpR).2
      simp only [strictF, realize_exJ, Formula.realize_inf, Formula.realize_not,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 21) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hp'
      obtain ⟨a, b, ⟨hpa, h1⟩, h2⟩ := hp'
      simp only [Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpa h1 h2
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp⟩ := exists_kpair hM x y
      refine ⟨p, hp, (hR p).mpr ⟨(hAA p).mpr ⟨x, y, hxA, hyA, hp⟩, ?_⟩⟩
      simp only [strictF, realize_exJ, Formula.realize_inf, Formula.realize_not,
        realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 1) (a := 21) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      exact ⟨x, y, ⟨by simpa using hp, by simpa using h1⟩, by simpa using h2⟩
  have hwf : IsStrictWF A R := by
    refine ⟨fun x hxA hxx => ((hR_pair x x hxA hxA).mp hxx).2 ((hR_pair x x hxA hxA).mp hxx).1,
      fun x y z hxA hyA hzA hxy hyz => ?_, fun X hsub hne => ?_⟩
    · obtain ⟨h1, h1'⟩ := (hR_pair x y hxA hyA).mp hxy
      obtain ⟨h2, h2'⟩ := (hR_pair y z hyA hzA).mp hyz
      refine (hR_pair x z hxA hzA).mpr ⟨hpwo.2.1 x y z hxA hyA hzA h1 h2, fun hzx => ?_⟩
      exact h2' (hpwo.2.1 z x y hzA hxA hyA hzx h1)
    · obtain ⟨m, hmX, hmin⟩ := hpwo.2.2 X hsub hne
      exact ⟨m, hmX, fun y hyX hry => hmin y hyX ((hR_pair y m (hsub y hyX) (hsub m hmX)).mp hry)⟩
  obtain ⟨r, hr_tot, hr_fun, hr_char⟩ := strictWF_collapse hM hwf
  -- Collect range `α := {r(x) | x ∈ A}`.
  let rValF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepR : StepSafeJ rValF :=
    bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let vR : ℕ → M := Function.update (fun _ => r) 2 r
  obtain ⟨α, hα⟩ := ax_repl_exactJ hM rValF hStepR A vR (fun x hxA => by
    obtain ⟨v, hv⟩ := hr_tot x hxA
    refine ⟨v, ?_, fun v' hv' => hr_fun x v' v hxA ?_ hv⟩
    · simpa [rValF, realize_onBoundedFormula_formula, vR,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hv
    · simpa [rValF, realize_onBoundedFormula_formula, vR,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hv')
  have hα_mem : ∀ ξ : M, MemZ ξ α ↔ ∃ x : M, MemZ x A ∧ PairInZ r x ξ := fun ξ => by
    rw [hα ξ]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    simp [rValF, realize_onBoundedFormula_formula, vR,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
  have hval_trans : ∀ x v : M, MemZ x A → PairInZ r x v → IsTransZ v := by
    intro x v hxA hxv z hzv w hwz
    obtain ⟨y, hyA, hryx, hfyz⟩ := (hr_char x v hxA hxv z).mp hzv
    obtain ⟨u, huA, hruy, hfuw⟩ := (hr_char y z hyA hfyz w).mp hwz
    exact (hr_char x v hxA hxv w).mpr ⟨u, huA, hwf.2.1 u y x huA hyA hxA hruy hryx, hfuw⟩
  have hαOrd : IsOrdZ α := by
    refine ⟨fun ξ hξα z hzξ => ?_, fun ξ hξα => ?_⟩
    · obtain ⟨x, hxA, hrx⟩ := (hα_mem ξ).mp hξα
      obtain ⟨y, hyA, _, hfyz⟩ := (hr_char x ξ hxA hrx z).mp hzξ
      exact (hα_mem z).mpr ⟨y, hyA, hfyz⟩
    · obtain ⟨x, hxA, hrx⟩ := (hα_mem ξ).mp hξα
      exact hval_trans x ξ hxA hrx
  have heq_equiv : ∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
      PairInZ E x y → PairInZ E y x → ξ = ζ := by
    intro x y ξ ζ hxA hyA hrx hry hxy hyx
    apply ax_ext hM ξ ζ
    intro z
    rw [hr_char x ξ hxA hrx z, hr_char y ζ hyA hry z]
    refine exists_congr fun u => and_congr_right fun huA => and_congr_left fun _ => ?_
    rw [hR_pair u x huA hxA, hR_pair u y huA hyA]
    exact ⟨fun ⟨hux, hnxu⟩ => ⟨hpwo.2.1 u x y huA hxA hyA hux hxy, fun hyu => hnxu (hpwo.2.1 x y u hxA hyA huA hxy hyu)⟩,
      fun ⟨huy, hnyu⟩ => ⟨hpwo.2.1 u y x huA hyA hxA huy hyx, fun hxu => hnyu (hpwo.2.1 y x u hyA hxA huA hyx hxu)⟩⟩
  have hstrict : ∀ x y ξ ζ : M, MemZ x A → MemZ y A → PairInZ r x ξ → PairInZ r y ζ →
      ((PairInZ E x y ∧ ¬ PairInZ E y x) ↔ MemZ ξ ζ) := by
    intro x y ξ ζ hxA hyA hrx hry
    constructor
    · intro hlt
      exact (hr_char y ζ hyA hry ξ).mpr ⟨x, hxA, (hR_pair x y hxA hyA).mpr hlt, hrx⟩
    · intro hξζ
      rcases hpwo.1 x y hxA hyA with hxy | hyx
      · refine ⟨hxy, fun hyx => ?_⟩
        exact mem_irrefl hM ξ ((heq_equiv x y ξ ζ hxA hyA hrx hry hxy hyx) ▸ hξζ)
      · exfalso
        by_cases hxy : PairInZ E x y
        · exact mem_irrefl hM ξ ((heq_equiv x y ξ ζ hxA hyA hrx hry hxy hyx) ▸ hξζ)
        · have hζξ : MemZ ζ ξ := (hr_char x ξ hxA hrx ζ).mpr ⟨y, hyA, (hR_pair y x hyA hxA).mpr ⟨hyx, hxy⟩, hry⟩
          exact mem_asymm hM hξζ hζξ
  refine ⟨α, r, hαOrd, ⟨fun x hxA => let ⟨v, hv⟩ := hr_tot x hxA; ⟨v, (hα_mem v).mpr ⟨x, hxA, hv⟩, hv⟩, hr_fun⟩,
    fun ξ hξ => (hα_mem ξ).mp hξ, ?_, hstrict⟩
  intro x y ξ ζ hxA hyA hrx hry
  constructor
  · intro hxy
    by_cases hyx : PairInZ E y x
    · exact Or.inr (heq_equiv x y ξ ζ hxA hyA hrx hry hxy hyx)
    · exact Or.inl ((hstrict x y ξ ζ hxA hyA hrx hry).mp ⟨hxy, hyx⟩)
  · rintro (hξζ | rfl)
    · exact ((hstrict x y ξ ζ hxA hyA hrx hry).mpr hξζ).1
    · rcases hpwo.1 x y hxA hyA with hxy | hyx
      · exact hxy
      · by_contra hno
        exact mem_irrefl hM ξ ((hstrict y x ξ ξ hyA hxA hry hrx).mp ⟨hyx, hno⟩)

/-- Uniqueness of `(α, r)` in `IsRankFunZ r E X α`. -/
private lemma rankFun_uniq {r₁ r₂ E X α₁ α₂ : M}
    (h1 : IsRankFunZ r₁ E X α₁) (h2 : IsRankFunZ r₂ E X α₂) :
    α₁ = α₂ ∧ ∀ x ξ₁ ξ₂ : M, MemZ x X → PairInZ E x x → PairInZ r₁ x ξ₁ → PairInZ r₂ x ξ₂ → ξ₁ = ξ₂ := by
  have hagree : ∀ ξ : M, MemZ ξ α₁ → ∀ x ζ : M, MemZ x X → PairInZ E x x →
      PairInZ r₁ x ξ → PairInZ r₂ x ζ → ξ = ζ := by
    let badF : SFormulaJ := exJ 20 (exJ 21
      (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 20) ⊓
        incl.onBoundedFormula (pairIn 3 20 0) ⊓ incl.onBoundedFormula (pairIn 4 20 21) ⊓ ∼(eqJ 0 21)))
    have hSafe : SafeJ badF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    let env : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => X) 1 X) 2 E) 3 r₁) 4 r₂
    obtain ⟨B, hB⟩ := ax_sepJ hM badF 0 (by omega) hSafe α₁ env
    have hB_mem : ∀ ξ : M, MemZ ξ B ↔ MemZ ξ α₁ ∧
        ∃ x ζ : M, MemZ x X ∧ PairInZ E x x ∧ PairInZ r₁ x ξ ∧ PairInZ r₂ x ζ ∧ ξ ≠ ζ := fun ξ => by
      rw [hB ξ]
      refine and_congr_right fun _ => ?_
      simp only [badF, realize_exJ, Formula.realize_inf, Formula.realize_not, realize_memJ, realize_eqJ,
        realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 3) (a := 20) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, env]
      simp [and_assoc]
    intro ξ₀ hξ₀ x₀ ζ₀ hx₀ hxe₀ hr1₀ hr2₀
    by_contra hne₀
    obtain ⟨ξ, hξB, hmin⟩ := ax_found hM B ⟨ξ₀, (hB_mem ξ₀).mpr ⟨hξ₀, x₀, ζ₀, hx₀, hxe₀, hr1₀, hr2₀, hne₀⟩⟩
    obtain ⟨hξα₁, x, ζ, hxX, hxe, hr1x, hr2x, hne⟩ := (hB_mem ξ).mp hξB
    apply hne
    apply ax_ext hM ξ ζ
    intro τ
    constructor
    · intro hτξ
      have hτα₁ : MemZ τ α₁ := h1.1.1 ξ hξα₁ τ hτξ
      obtain ⟨y, hyX, hye, hr1y⟩ := h1.2.2.2.1 τ hτα₁
      obtain ⟨τ', _, hr2y⟩ := h2.2.1 y hyX hye
      have hτeq : τ = τ' := by
        by_contra hne'
        exact hmin τ ⟨hτξ, (hB_mem τ).mpr ⟨hτα₁, y, τ', hyX, hye, hr1y, hr2y, hne'⟩⟩
      have hExy : PairInZ E y x := (h1.2.2.2.2 y x τ ξ hyX hye hxX hxe hr1y hr1x).mpr (Or.inl hτξ)
      have hnExy : ¬ PairInZ E x y := fun h => by
        rcases (h1.2.2.2.2 x y ξ τ hxX hxe hyX hye hr1x hr1y).mp h with h1' | rfl
        · exact mem_asymm hM hτξ h1'
        · exact mem_irrefl hM ξ hτξ
      rcases (h2.2.2.2.2 y x τ' ζ hyX hye hxX hxe hr2y hr2x).mp hExy with hlt | heq
      · exact hτeq ▸ hlt
      · exact absurd ((h2.2.2.2.2 x y ζ τ' hxX hxe hyX hye hr2x hr2y).mpr (Or.inr heq.symm)) hnExy
    · intro hτζ
      obtain ⟨ζ', hζ'α₂, hr2x'⟩ := h2.2.1 x hxX hxe
      have hζα₂ : MemZ ζ α₂ := h2.2.2.1 x ζ ζ' hxX hxe hr2x hr2x' ▸ hζ'α₂
      have hτα₂ : MemZ τ α₂ := h2.1.1 ζ hζα₂ τ hτζ
      obtain ⟨y, hyX, hye, hr2y⟩ := h2.2.2.2.1 τ hτα₂
      obtain ⟨τ', hτ'α₁, hr1y⟩ := h1.2.1 y hyX hye
      have hEyx : PairInZ E y x := (h2.2.2.2.2 y x τ ζ hyX hye hxX hxe hr2y hr2x).mpr (Or.inl hτζ)
      have hnExy : ¬ PairInZ E x y := fun h => by
        rcases (h2.2.2.2.2 x y ζ τ hxX hxe hyX hye hr2x hr2y).mp h with h1' | rfl
        · exact mem_asymm hM hτζ h1'
        · exact mem_irrefl hM ζ hτζ
      have hτ'ξ : MemZ τ' ξ := by
        rcases (h1.2.2.2.2 y x τ' ξ hyX hye hxX hxe hr1y hr1x).mp hEyx with hlt | heq
        · exact hlt
        · exact absurd ((h1.2.2.2.2 x y ξ τ' hxX hxe hyX hye hr1x hr1y).mpr (Or.inr heq.symm)) hnExy
      have hτ'eq : τ' = τ := by
        by_contra hne'
        exact hmin τ' ⟨hτ'ξ, (hB_mem τ').mpr ⟨hτ'α₁, y, τ, hyX, hye, hr1y, hr2y, hne'⟩⟩
      exact hτ'eq ▸ hτ'ξ
  refine ⟨ax_ext hM α₁ α₂ fun ξ => ?_, fun x ξ₁ ξ₂ hx hxe hr1 hr2 => ?_⟩
  · constructor
    · intro hξα₁
      obtain ⟨x, hxX, hxe, hr1x⟩ := h1.2.2.2.1 ξ hξα₁
      obtain ⟨ζ, hζα₂, hr2x⟩ := h2.2.1 x hxX hxe
      exact (hagree ξ hξα₁ x ζ hxX hxe hr1x hr2x) ▸ hζα₂
    · intro hξα₂
      obtain ⟨x, hxX, hxe, hr2x⟩ := h2.2.2.2.1 ξ hξα₂
      obtain ⟨ζ, hζα₁, hr1x⟩ := h1.2.1 x hxX hxe
      exact (hagree ζ hζα₁ x ξ hxX hxe hr1x hr2x).symm ▸ hζα₁
  · obtain ⟨ξ₁', hξ₁'α₁, hr1'⟩ := h1.2.1 x hx hxe
    have hξ₁α₁ : MemZ ξ₁ α₁ := h1.2.2.1 x ξ₁ ξ₁' hx hxe hr1 hr1' ▸ hξ₁'α₁
    exact hagree ξ₁ hξ₁α₁ x ξ₂ hx hxe hr1 hr2


private lemma exists_theta (X : M) : ∃ t : M, IsThetaZ t X := by
  obtain ⟨XX, hXX⟩ := exists_cart hM X X
  obtain ⟨Γ, hΓ⟩ := ax_pow hM XX
  -- Separate `PWO_X = {E ∈ Γ | ∃ r α, IsRankFunZ r E X α}` and collect their unique `α`.
  let hasRkF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isRankFunF 20 0 1 21)))
  have hSafeRk : SafeJ hasRkF :=
    bandJ_exJ (bandJ_exJ (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)))))
  obtain ⟨S, hS⟩ := ax_sepJ hM hasRkF 0 (by omega) hSafeRk Γ (Function.update (fun _ => X) 1 X)
  have hS_mem : ∀ E : M, MemZ E S ↔ MemZ E Γ ∧ ∃ r α : M, IsRankFunZ r E X α := fun E => by
    rw [hS E]
    refine and_congr_right fun _ => ?_
    simp [hasRkF, realize_exJ, realize_onBoundedFormula_formula,
      r_isRankFunF (r := 20) (E := 0) (X := 1) (α := 21) _ (by omega) (by omega) (by omega) (by omega)]
  let rkValF : SFormulaJ := exJ 20 (incl.onBoundedFormula (isRankFunF 20 0 2 1))
  have hStepRk : StepSafeJ rkValF :=
    bandJ_exJ (bandJ_of_band (band_isRankFunF (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))))
  let vX : ℕ → M := Function.update (fun _ => X) 2 X
  have hrkVal : ∀ E α : M, Formula.Realize rkValF (Function.update (Function.update vX 0 E) 1 α) ↔
      ∃ r : M, IsRankFunZ r E X α := fun E α => by
    simp [rkValF, realize_exJ, realize_onBoundedFormula_formula, vX,
      r_isRankFunF (r := 20) (E := 0) (X := 2) (α := 1) _ (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨t, ht⟩ := ax_repl_exactJ hM rkValF hStepRk S vX (fun E hES => by
    obtain ⟨_, r, α, hr⟩ := (hS_mem E).mp hES
    refine ⟨α, (hrkVal E α).mpr ⟨r, hr⟩, fun α' hα' => ?_⟩
    obtain ⟨r', hr'⟩ := (hrkVal E α').mp hα'
    exact (rankFun_uniq hM hr' hr).1)
  have ht_iff : ∀ α : M, MemZ α t ↔ IsOrdZ α ∧ ∃ q : M, IsPartSurjZ q X α := fun α => by
    rw [ht α]
    constructor
    · rintro ⟨E, _, hE⟩
      obtain ⟨r, hr⟩ := (hrkVal E α).mp hE
      -- Restrict `r` to `fld(E) = {x ∈ X | PairInZ E x x}` so it is a partial surjection `X ⇀ α`.
      let fldF : SFormulaJ := incl.onBoundedFormula (pairIn 1 0 0)
      have hSafeF : SafeJ fldF :=
        bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      obtain ⟨Fld, hFld⟩ := ax_sepJ hM fldF 0 (by omega) hSafeF X (Function.update (fun _ => E) 1 E)
      have hFld_m : ∀ x : M, MemZ x Fld ↔ MemZ x X ∧ PairInZ E x x := fun x => by
        rw [hFld x]
        simp [fldF, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      let rF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
      have hStepR : StepSafeJ rF :=
        bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      obtain ⟨q, _, hq_p⟩ := ax_graphJ hM rF hStepR Fld (Function.update (fun _ => r) 2 r) (fun x hxF => by
        obtain ⟨hxX, hxe⟩ := (hFld_m x).mp hxF
        obtain ⟨ξ, _, hrx⟩ := hr.2.1 x hxX hxe
        refine ⟨ξ, ?_, fun ξ' hξ' => hr.2.2.1 x ξ' ξ hxX hxe ?_ hrx⟩
        · simpa [rF, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hrx
        · simpa [rF, realize_onBoundedFormula_formula,
            r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] using hξ')
      have hq_iff : ∀ x ξ : M, PairInZ q x ξ ↔ MemZ x X ∧ PairInZ E x x ∧ PairInZ r x ξ := fun x ξ => by
        rw [hq_p x ξ, hFld_m x]
        simp [rF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, and_assoc]
      refine ⟨hr.1, q, fun x y₁ y₂ _ h1 h2 => ?_, fun ξ hξα => ?_⟩
      · obtain ⟨hxX, hxe, hr1⟩ := (hq_iff x y₁).mp h1
        obtain ⟨_, _, hr2⟩ := (hq_iff x y₂).mp h2
        exact hr.2.2.1 x y₁ y₂ hxX hxe hr1 hr2
      · obtain ⟨x, hxX, hxe, hrx⟩ := hr.2.2.2.1 ξ hξα
        exact ⟨x, hxX, (hq_iff x ξ).mpr ⟨hxX, hxe, hrx⟩⟩
    · rintro ⟨hαOrd, q, hq⟩
      -- Build the prewellorder `E = {⟨x, y⟩ ∈ X × X | ∃ ξ ζ ∈ α, q(x) = ξ ∧ q(y) = ζ ∧ ξ ≤ ζ}`.
      let eF : SFormulaJ := exJ 20 (exJ 21 (exJ 22 (exJ 23
        (incl.onBoundedFormula (isPair 0 20 21) ⊓
          memJ 22 1 ⊓ memJ 23 1 ⊓
          incl.onBoundedFormula (pairIn 2 20 22) ⊓
          incl.onBoundedFormula (pairIn 2 21 23) ⊓
          (memJ 22 23 ⊔ eqJ 22 23)))))
      have hSafeE : SafeJ eF :=
        bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))))
      let vE : ℕ → M := Function.update (Function.update (fun _ => α) 1 α) 2 q
      obtain ⟨E, hE⟩ := ax_sepJ hM eF 0 (by omega) hSafeE XX vE
      have hE_pair : ∀ x y : M, MemZ x X → MemZ y X →
          (PairInZ E x y ↔ ∃ ξ ζ : M, MemZ ξ α ∧ MemZ ζ α ∧ PairInZ q x ξ ∧ PairInZ q y ζ ∧ (MemZ ξ ζ ∨ ξ = ζ)) :=
        fun x y hxX hyX => by
        constructor
        · rintro ⟨p, hp, hpE⟩
          have hp' := ((hE p).mp hpE).2
          simp only [eF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vE] at hp'
          obtain ⟨a, b, ξ, ζ, ⟨⟨⟨⟨⟨hpa, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩ := hp'
          simp only [Function.update_self,
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 22), Function.update_of_ne (by omega : (0 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (1 : ℕ) ≠ 23), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (2 : ℕ) ≠ 22),
            Function.update_of_ne (by omega : (2 : ℕ) ≠ 23), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (20 : ℕ) ≠ 22), Function.update_of_ne (by omega : (20 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (21 : ℕ) ≠ 22), Function.update_of_ne (by omega : (21 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (22 : ℕ) ≠ 23)] at hpa h1 h2 h3 h4 h5
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa
          exact ⟨ξ, ζ, h1, h2, h3, h4, h5⟩
        · rintro ⟨ξ, ζ, hξ, hζ, hqx, hqy, hle⟩
          obtain ⟨p, hp⟩ := exists_kpair hM x y
          refine ⟨p, hp, (hE p).mpr ⟨(hXX p).mpr ⟨x, y, hxX, hyX, hp⟩, ?_⟩⟩
          simp only [eF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
            r_pairIn (f := 2) (a := 20) (b := 22) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
            r_pairIn (f := 2) (a := 21) (b := 23) _ (by omega)
              ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩, vE]
          exact ⟨x, y, ξ, ζ, ⟨⟨⟨⟨⟨by simpa using hp, by simpa using hξ⟩, by simpa using hζ⟩,
            by simpa using hqx⟩, by simpa using hqy⟩, by simpa using hle⟩⟩
      have hE_rk : IsRankFunZ q E X α := by
        refine ⟨hαOrd, fun x hxX hxe => ?_, fun x ξ₁ ξ₂ hxX _ p1 p2 => hq.1 x ξ₁ ξ₂ hxX p1 p2,
          fun ξ hξα => ?_, fun x y ξ ζ hxX hxe hyX hye hqx hqy => ?_⟩
        · obtain ⟨ξ, _, hξα, _, hqx, _, _⟩ := (hE_pair x x hxX hxX).mp hxe
          exact ⟨ξ, hξα, hqx⟩
        · obtain ⟨x, hxX, hqx⟩ := hq.2 ξ hξα
          exact ⟨x, hxX, (hE_pair x x hxX hxX).mpr ⟨ξ, ξ, hξα, hξα, hqx, hqx, Or.inr rfl⟩, hqx⟩
        · rw [hE_pair x y hxX hyX]
          constructor
          · rintro ⟨ξ', ζ', _, _, hqx', hqy', hle⟩
            rw [hq.1 x ξ' ξ hxX hqx' hqx, hq.1 y ζ' ζ hyX hqy' hqy] at hle
            exact hle
          · intro hle
            obtain ⟨ξ', _, hξ'α, _, hqx', _, _⟩ := (hE_pair x x hxX hxX).mp hxe
            obtain ⟨ζ', _, hζ'α, _, hqy', _, _⟩ := (hE_pair y y hyX hyX).mp hye
            exact ⟨ξ, ζ, hq.1 x ξ ξ' hxX hqx hqx' ▸ hξ'α, hq.1 y ζ ζ' hyX hqy hqy' ▸ hζ'α, hqx, hqy, hle⟩
      have hEΓ : MemZ E Γ := (hΓ E).mpr fun p hpE => ((hE p).mp hpE).1
      exact ⟨E, (hS_mem E).mpr ⟨hEΓ, q, α, hE_rk⟩, (hrkVal E α).mpr ⟨q, hE_rk⟩⟩
  have htOrd : IsOrdZ t := by
    refine ⟨fun α hαt β hβα => ?_, fun α hαt => ((ht_iff α).mp hαt).1.1⟩
    obtain ⟨hαOrd, q, hq⟩ := (ht_iff α).mp hαt
    exact (ht_iff β).mpr ⟨ord_mem hαOrd hβα, q, hq.1, fun ξ hξβ => hq.2 ξ (hαOrd.1 β hβα ξ hξβ)⟩
  refine ⟨t, htOrd, fun ⟨q, hq⟩ => ?_, fun β hβt => ((ht_iff β).mp hβt).2⟩
  exact mem_irrefl hM t ((ht_iff t).mpr ⟨htOrd, q, hq⟩)


/-! ### Part 4: Quine-Rosser flat pairing, Even/Odd Periodicity (Theorem 3.10), Lemma 4.4, and Theorem 4.2 -/

private lemma exists_emp (a : M) : ∃ e : M, IsEmpZ e := by
  let falseF : SFormulaJ := ∼(eqJ 0 0)
  have hSafe : SafeJ falseF := bandJ_not (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨e, he⟩ := ax_sepJ hM falseF 0 (by omega) hSafe a (fun _ => a)
  exact ⟨e, fun z hz => by have := ((he z).mp hz).2; simp [falseF, realize_eqJ] at this⟩

private lemma ord_max {α β : M} (hα : IsOrdZ α) (hβ : IsOrdZ β) :
    ∃ γ : M, IsOrdZ γ ∧ (γ = α ∨ γ = β) ∧ (MemZ α γ ∨ α = γ) ∧ (MemZ β γ ∨ β = γ) := by
  rcases ord_trichotomy hM hα hβ with hlt | rfl | hgt
  · exact ⟨β, hβ, Or.inr rfl, Or.inl hlt, Or.inr rfl⟩
  · exact ⟨α, hα, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨α, hα, Or.inl rfl, Or.inr rfl, Or.inl hgt⟩

private lemma succ_inj {s α β : M} (_hα : IsOrdZ α) (_hβ : IsOrdZ β)
    (hs1 : IsSuccZ s α) (hs2 : IsSuccZ s β) : α = β := by
  have h1 : MemZ α β ∨ α = β := (hs2 α).mp ((hs1 α).mpr (Or.inr rfl))
  have h2 : MemZ β α ∨ β = α := (hs1 β).mp ((hs2 β).mpr (Or.inr rfl))
  rcases h1 with hlt | heq
  · rcases h2 with hgt | heq2
    · exact absurd hgt (fun h => mem_asymm hM hlt h)
    · exact heq2.symm
  · exact heq

private lemma finOrd_iff_mem_omega {w n : M} (hw : IsOmegaZ w) :
    IsFinOrdZ n ↔ MemZ n w := by
  have hfw : ∀ k : M, MemZ k w → IsFinOrdZ k := by
    let foF : SFormulaJ := incl.onBoundedFormula (isFinOrdF 0)
    have hSafeFO : SafeJ foF := bandJ_of_band (band_isFinOrdF (Or.inl (by omega)))
    have h := omega_indJ hM hw foF 0 (by omega) hSafeFO (fun _ => w)
      (fun e he => by
        simp only [foF, realize_onBoundedFormula_formula, r_isFinOrdF (n := 0) _ (Or.inl (by omega)),
          Function.update_self]
        refine ⟨ord_emp he, fun m hm => ?_⟩
        rcases hm with hme | rfl
        · exact absurd hme (he m)
        · exact Or.inl he)
      (fun k s _ hs ih => by
        simp only [foF, realize_onBoundedFormula_formula, r_isFinOrdF (n := 0) _ (Or.inl (by omega)),
          Function.update_self] at ih ⊢
        refine ⟨ord_succ ih.1 hs, fun m hm => ?_⟩
        rcases hm with hms | rfl
        · exact ih.2 m ((hs m).mp hms)
        · exact Or.inr ⟨k, hs⟩)
    intro k hkw
    simpa [foF, realize_onBoundedFormula_formula, r_isFinOrdF (n := 0) _ (Or.inl (by omega))] using h k hkw
  refine ⟨fun hfn => ?_, hfw n⟩
  by_contra hnw
  rcases ord_trichotomy hM hfn.1 (omega_ord hM hw) with hlt | rfl | hgt
  · exact hnw hlt
  · rcases hfn.2 n (Or.inr rfl) with hemp | ⟨k, hk⟩
    · obtain ⟨e, _, hew⟩ := hw.1.1; exact hemp e hew
    · have hkn : MemZ k n := (hk k).mpr (Or.inr rfl)
      obtain ⟨s, hs, hsn⟩ := hw.1.2 k hkn
      exact mem_irrefl hM n (succ_uniq hM hs hk ▸ hsn)
  · rcases hfn.2 w (Or.inl hgt) with hemp | ⟨k, hk⟩
    · obtain ⟨e, _, hew⟩ := hw.1.1; exact hemp e hew
    · have hkw : MemZ k w := (hk k).mpr (Or.inr rfl)
      obtain ⟨s, hs, hsw⟩ := hw.1.2 k hkw
      exact mem_irrefl hM w (succ_uniq hM hs hk ▸ hsw)

private lemma j_omega {w : M} (hw : IsOmegaZ w) : jApp w = w := by
  let f : SFormula := all 1 (mem 1 0 ⇔ isFinOrdF 1)
  have h1 : Formula.Realize f (fun _ => w) := by
    simp only [f, realize_all, Formula.realize_iff, realize_mem,
      r_isFinOrdF (n := 1) _ (Or.inl (by omega)),
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
    exact fun n => (finOrd_iff_mem_omega hM hw).symm
  have h2 := (ax_elem hM f (fun _ => w)).mp h1
  simp only [f, realize_all, Formula.realize_iff, realize_mem,
    r_isFinOrdF (n := 1) _ (Or.inl (by omega)), Function.comp,
    Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at h2
  exact ax_ext hM (jApp w) w fun n => (h2 n).trans (finOrd_iff_mem_omega hM hw)

private lemma j_fixes_omega {w : M} (hw : IsOmegaZ w) :
    ∀ n : M, MemZ n w → jApp n = n := by
  let fixF : SFormulaJ := Term.equal (jTerm 0) (Term.var 0)
  have hSafe : SafeJ fixF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  have h := omega_indJ hM hw fixF 0 (by omega) hSafe (fun _ => w)
    (fun e he => by
      simp only [fixF, Formula.realize_equal, realize_jTerm, Term.realize, Function.update_self]
      exact emp_uniq hM (j_emp hM he) he)
    (fun k s _ hs ih => by
      simp only [fixF, Formula.realize_equal, realize_jTerm, Term.realize, Function.update_self] at ih ⊢
      exact succ_uniq hM (ih ▸ j_succ hM hs) hs)
  intro n hnw
  simpa [fixF, Formula.realize_equal, realize_jTerm, Term.realize] using h n hnw

private lemma j_ord_le {α : M} (hα : IsOrdZ α) : MemZ α (jApp α) ∨ α = jApp α := by
  by_contra hno
  have hlt₀ : MemZ (jApp α) α := by
    rcases ord_trichotomy hM hα ((j_ord hM α).mp hα) with h1 | h2 | h3
    · exact absurd (Or.inl h1) hno
    · exact absurd (Or.inr h2) hno
    · exact h3
  obtain ⟨sα, hsα⟩ := exists_succ hM α
  have hsαO : IsOrdZ sα := ord_succ hα hsα
  let downF : SFormulaJ := exJ 20 (Term.equal (jTerm 0) (Term.var 20) ⊓ memJ 20 0)
  have hSafe : SafeJ downF :=
    bandJ_exJ (bandJ_inf (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨B, hB⟩ := ax_sepJ hM downF 0 (by omega) hSafe sα (fun _ => sα)
  have hB_m : ∀ β : M, MemZ β B ↔ MemZ β sα ∧ MemZ (jApp β) β := fun β => by
    rw [hB β]
    refine and_congr_right fun _ => ?_
    simp [downF, realize_exJ, Formula.realize_inf, Formula.realize_equal, realize_jTerm,
      Term.realize, realize_memJ]
  obtain ⟨β, hβB, hmin⟩ := ax_found hM B ⟨α, (hB_m α).mpr ⟨(hsα α).mpr (Or.inr rfl), hlt₀⟩⟩
  obtain ⟨hβsα, hlt⟩ := (hB_m β).mp hβB
  exact hmin (jApp β) ⟨hlt, (hB_m (jApp β)).mpr ⟨hsαO.1 β hβsα (jApp β) hlt, (j_mem hM (jApp β) β).mp hlt⟩⟩

private lemma vat_sub_mem {α v b b' : M} (hv : IsVAtZ v α) (hb : MemZ b v) (hsub : SubZ b' b) :
    MemZ b' v := by
  obtain ⟨δ, hδα, u, hu, hbu⟩ := (vat_mem_iff hM hv).mp hb
  exact (vat_mem_iff hM hv).mpr ⟨δ, hδα, u, hu, fun z hz => hbu z (hsub z hz)⟩

/-! #### Quine-Rosser flat pairing properties -/

private lemma qrShift_ex (a : M) : ∃ b : M, IsQRShiftZ a b := by
  by_cases hf : IsFinOrdZ a
  · obtain ⟨s, hs⟩ := exists_succ hM a; exact ⟨s, Or.inl ⟨hf, hs⟩⟩
  · exact ⟨a, Or.inr ⟨hf, rfl⟩⟩

private lemma qrShift_uniq {a b₁ b₂ : M} (h1 : IsQRShiftZ a b₁) (h2 : IsQRShiftZ a b₂) : b₁ = b₂ := by
  rcases h1 with ⟨hf1, hs1⟩ | ⟨hnf1, rfl⟩
  · rcases h2 with ⟨_, hs2⟩ | ⟨hnf2, _⟩
    · exact succ_uniq hM hs1 hs2
    · exact absurd hf1 hnf2
  · rcases h2 with ⟨hf2, _⟩ | ⟨_, rfl⟩
    · exact absurd hf2 hnf1
    · rfl

private lemma qrShift_inj {w a₁ a₂ b : M} (hw : IsOmegaZ w)
    (h1 : IsQRShiftZ a₁ b) (h2 : IsQRShiftZ a₂ b) : a₁ = a₂ := by
  rcases h1 with ⟨hf1, hs1⟩ | ⟨hnf1, rfl⟩
  · rcases h2 with ⟨hf2, hs2⟩ | ⟨hnf2, rfl⟩
    · exact succ_inj hM hf1.1 hf2.1 hs1 hs2
    · have hb_fin : IsFinOrdZ b := by
        obtain ⟨s, hs, hsw⟩ := hw.1.2 a₁ ((finOrd_iff_mem_omega hM hw).mp hf1)
        exact (finOrd_iff_mem_omega hM hw).mpr (succ_uniq hM hs1 hs ▸ hsw)
      exact absurd hb_fin hnf2
  · rcases h2 with ⟨hf2, hs2⟩ | ⟨_, hEq⟩
    · have hb_fin : IsFinOrdZ b := by
        obtain ⟨s, hs, hsw⟩ := hw.1.2 a₂ ((finOrd_iff_mem_omega hM hw).mp hf2)
        exact (finOrd_iff_mem_omega hM hw).mpr (succ_uniq hM hs2 hs ▸ hsw)
      exact absurd hb_fin hnf1
    · exact hEq

omit hM in
private lemma qrShift_nonemp {a b e : M} (h : IsQRShiftZ a b) (he : IsEmpZ e) : b ≠ e := by
  rintro rfl
  rcases h with ⟨_, hs⟩ | ⟨hnf, rfl⟩
  · exact he a ((hs a).mpr (Or.inr rfl))
  · exact hnf ⟨ord_emp he, fun m hm => by
      rcases hm with hme | rfl; exact absurd hme (he m); exact Or.inl he⟩

private lemma qrF0_ex (x : M) : ∃ y : M, IsQRF0Z x y := by
  let shF : SFormulaJ := incl.onBoundedFormula (isQRShiftF 0 1)
  have hStep : StepSafeJ shF := bandJ_of_band (band_isQRShiftF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨y, hy⟩ := ax_repl_exactJ hM shF hStep x (fun _ => x) (fun a _ => by
    obtain ⟨b, hb⟩ := qrShift_ex hM a
    refine ⟨b, ?_, fun b' hb' => qrShift_uniq hM ?_ hb⟩
    · simpa [shF, realize_onBoundedFormula_formula,
        r_isQRShiftF (a := 0) (b := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hb
    · simpa [shF, realize_onBoundedFormula_formula,
        r_isQRShiftF (a := 0) (b := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hb')
  refine ⟨y, fun u => ?_⟩
  rw [hy u]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  simp [shF, realize_onBoundedFormula_formula,
    r_isQRShiftF (a := 0) (b := 1) _ (Or.inl (by omega)) (Or.inl (by omega))]

private lemma qrF0_uniq {x y₁ y₂ : M} (h1 : IsQRF0Z x y₁) (h2 : IsQRF0Z x y₂) : y₁ = y₂ :=
  ax_ext hM y₁ y₂ fun u => (h1 u).trans (h2 u).symm

omit hM in
private lemma qrF0_no_emp {x y e : M} (h : IsQRF0Z x y) (he : IsEmpZ e) : ¬ MemZ e y := by
  intro hey
  obtain ⟨z, _, hsh⟩ := (h e).mp hey
  exact qrShift_nonemp hsh he rfl

private lemma qrF0_inj {w x₁ x₂ y : M} (hw : IsOmegaZ w)
    (h1 : IsQRF0Z x₁ y) (h2 : IsQRF0Z x₂ y) : x₁ = x₂ := by
  apply ax_ext hM x₁ x₂
  intro z
  constructor
  · intro hz1
    obtain ⟨u, hu⟩ := qrShift_ex hM z
    obtain ⟨z', hz2, hu'⟩ := (h2 u).mp ((h1 u).mpr ⟨z, hz1, hu⟩)
    exact qrShift_inj hM hw hu hu' ▸ hz2
  · intro hz2
    obtain ⟨u, hu⟩ := qrShift_ex hM z
    obtain ⟨z', hz1, hu'⟩ := (h1 u).mp ((h2 u).mpr ⟨z, hz2, hu⟩)
    exact qrShift_inj hM hw hu hu' ▸ hz1

private lemma qrF1_ex (x : M) : ∃ y : M, IsQRF1Z x y := by
  obtain ⟨y0, hy0⟩ := qrF0_ex hM x
  obtain ⟨e, he⟩ := exists_emp hM x
  obtain ⟨se, hse⟩ := exists_sing hM e
  obtain ⟨y, hy⟩ := exists_bunion hM y0 se
  refine ⟨y, fun u => ?_⟩
  rw [hy u, hy0 u, hse u]
  constructor
  · rintro (h | rfl); exact Or.inr h; exact Or.inl he
  · rintro (hu | h); exact Or.inr (emp_uniq hM hu he); exact Or.inl h

private lemma qrF1_uniq {x y₁ y₂ : M} (h1 : IsQRF1Z x y₁) (h2 : IsQRF1Z x y₂) : y₁ = y₂ :=
  ax_ext hM y₁ y₂ fun u => (h1 u).trans (h2 u).symm

omit hM in
private lemma qrF1_has_emp {x y e : M} (h : IsQRF1Z x y) (he : IsEmpZ e) : MemZ e y :=
  (h e).mpr (Or.inl he)

private lemma qrF1_inj {w x₁ x₂ y : M} (hw : IsOmegaZ w)
    (h1 : IsQRF1Z x₁ y) (h2 : IsQRF1Z x₂ y) : x₁ = x₂ := by
  apply ax_ext hM x₁ x₂
  intro z
  constructor
  · intro hz1
    obtain ⟨u, hu⟩ := qrShift_ex hM z
    rcases (h2 u).mp ((h1 u).mpr (Or.inr ⟨z, hz1, hu⟩)) with hue | ⟨z', hz2, hu'⟩
    · exact absurd rfl (qrShift_nonemp hu hue)
    · exact qrShift_inj hM hw hu hu' ▸ hz2
  · intro hz2
    obtain ⟨u, hu⟩ := qrShift_ex hM z
    rcases (h1 u).mp ((h2 u).mpr (Or.inr ⟨z, hz2, hu⟩)) with hue | ⟨z', hz1, hu'⟩
    · exact absurd rfl (qrShift_nonemp hu hue)
    · exact qrShift_inj hM hw hu hu' ▸ hz1

private lemma flatPair_ex (x y : M) : ∃ p : M, IsFlatPairZ p x y := by
  let f0F : SFormulaJ := incl.onBoundedFormula (isQRF0F 0 1)
  have hStep0 : StepSafeJ f0F := bandJ_of_band (band_isQRF0F (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨A, hA⟩ := ax_repl_exactJ hM f0F hStep0 x (fun _ => x) (fun a _ => by
    obtain ⟨u, hu⟩ := qrF0_ex hM a
    refine ⟨u, ?_, fun u' hu' => qrF0_uniq hM ?_ hu⟩
    · simpa [f0F, realize_onBoundedFormula_formula,
        r_isQRF0F (x := 0) (y := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hu
    · simpa [f0F, realize_onBoundedFormula_formula,
        r_isQRF0F (x := 0) (y := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hu')
  let f1F : SFormulaJ := incl.onBoundedFormula (isQRF1F 0 1)
  have hStep1 : StepSafeJ f1F := bandJ_of_band (band_isQRF1F (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨B, hB⟩ := ax_repl_exactJ hM f1F hStep1 y (fun _ => y) (fun b _ => by
    obtain ⟨u, hu⟩ := qrF1_ex hM b
    refine ⟨u, ?_, fun u' hu' => qrF1_uniq hM ?_ hu⟩
    · simpa [f1F, realize_onBoundedFormula_formula,
        r_isQRF1F (x := 0) (y := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hu
    · simpa [f1F, realize_onBoundedFormula_formula,
        r_isQRF1F (x := 0) (y := 1) _ (Or.inl (by omega)) (Or.inl (by omega))] using hu')
  obtain ⟨p, hp⟩ := exists_bunion hM A B
  refine ⟨p, fun u => ?_⟩
  rw [hp u, hA u, hB u]
  refine or_congr (exists_congr fun a => and_congr_right fun _ => ?_)
    (exists_congr fun b => and_congr_right fun _ => ?_)
  · simp [f0F, realize_onBoundedFormula_formula,
      r_isQRF0F (x := 0) (y := 1) _ (Or.inl (by omega)) (Or.inl (by omega))]
  · simp [f1F, realize_onBoundedFormula_formula,
      r_isQRF1F (x := 0) (y := 1) _ (Or.inl (by omega)) (Or.inl (by omega))]

private lemma flatPair_uniq {p₁ p₂ x y : M} (h1 : IsFlatPairZ p₁ x y) (h2 : IsFlatPairZ p₂ x y) : p₁ = p₂ :=
  ax_ext hM p₁ p₂ fun u => (h1 u).trans (h2 u).symm

private lemma flatPair_inj {w p x₁ y₁ x₂ y₂ : M} (hw : IsOmegaZ w)
    (h1 : IsFlatPairZ p x₁ y₁) (h2 : IsFlatPairZ p x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨e, he⟩ := exists_emp hM p
  refine ⟨ax_ext hM x₁ x₂ fun a => ?_, ax_ext hM y₁ y₂ fun b => ?_⟩
  · constructor
    · intro ha1
      obtain ⟨u, hu⟩ := qrF0_ex hM a
      rcases (h2 u).mp ((h1 u).mpr (Or.inl ⟨a, ha1, hu⟩)) with ⟨a', ha2, hu'⟩ | ⟨b', _, hu'⟩
      · exact qrF0_inj hM hw hu hu' ▸ ha2
      · exact absurd (qrF1_has_emp hu' he) (qrF0_no_emp hu he)
    · intro ha2
      obtain ⟨u, hu⟩ := qrF0_ex hM a
      rcases (h1 u).mp ((h2 u).mpr (Or.inl ⟨a, ha2, hu⟩)) with ⟨a', ha1, hu'⟩ | ⟨b', _, hu'⟩
      · exact qrF0_inj hM hw hu hu' ▸ ha1
      · exact absurd (qrF1_has_emp hu' he) (qrF0_no_emp hu he)
  · constructor
    · intro hb1
      obtain ⟨u, hu⟩ := qrF1_ex hM b
      rcases (h2 u).mp ((h1 u).mpr (Or.inr ⟨b, hb1, hu⟩)) with ⟨a', _, hu'⟩ | ⟨b', hb2, hu'⟩
      · exact absurd (qrF1_has_emp hu he) (qrF0_no_emp hu' he)
      · exact qrF1_inj hM hw hu hu' ▸ hb2
    · intro hb2
      obtain ⟨u, hu⟩ := qrF1_ex hM b
      rcases (h1 u).mp ((h2 u).mpr (Or.inr ⟨b, hb2, hu⟩)) with ⟨a', _, hu'⟩ | ⟨b', hb1, hu'⟩
      · exact absurd (qrF1_has_emp hu he) (qrF0_no_emp hu' he)
      · exact qrF1_inj hM hw hu hu' ▸ hb1

private lemma j_flatPair (p x y : M) :
    IsFlatPairZ p x y ↔ IsFlatPairZ (jApp p) (jApp x) (jApp y) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => y) 0 p) 1 x
  have h := ax_elem hM (isFlatPairF 0 1 2) v
  rw [r_isFlatPairF (p := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    r_isFlatPairF (p := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h
  simpa [v, Function.comp] using h

private lemma j_inFlatSec (a x y : M) :
    InFlatSecZ a x y ↔ InFlatSecZ (jApp a) (jApp x) (jApp y) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => y) 0 a) 1 x
  have h := ax_elem hM (inFlatSecF 0 1 2) v
  rw [r_inFlatSecF (a := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    r_inFlatSecF (a := 0) (x := 1) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h
  simpa [v, Function.comp] using h

private lemma j_isFlatSec (a x s : M) :
    IsFlatSecZ a x s ↔ IsFlatSecZ (jApp a) (jApp x) (jApp s) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => s) 0 a) 1 x
  have h := ax_elem hM (isFlatSecF 0 1 2) v
  rw [r_isFlatSecF (a := 0) (x := 1) (s := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    r_isFlatSecF (a := 0) (x := 1) (s := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h
  simpa [v, Function.comp] using h

private lemma j_inFlatFam (a b c : M) :
    InFlatFamZ a b c ↔ InFlatFamZ (jApp a) (jApp b) (jApp c) := by
  let v : ℕ → M := Function.update (Function.update (fun _ => c) 0 a) 1 b
  have h := ax_elem hM (inFlatFamF 0 1 2) v
  rw [r_inFlatFamF (a := 0) (b := 1) (c := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    r_inFlatFamF (a := 0) (b := 1) (c := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))] at h
  simpa [v, Function.comp] using h

private lemma qrShift_mem_vat_ge_omega {w δ u a b : M} (hw : IsOmegaZ w) (hδ : IsOrdZ δ)
    (hle : MemZ w δ ∨ w = δ) (hu : IsVAtZ u δ) (hsh : IsQRShiftZ a b) :
    MemZ a u ↔ MemZ b u := by
  rcases hsh with ⟨hfa, hs⟩ | ⟨_, rfl⟩
  · have haw : MemZ a w := (finOrd_iff_mem_omega hM hw).mp hfa
    obtain ⟨s', hs', hs'w⟩ := hw.1.2 a haw
    have hbw : MemZ b w := succ_uniq hM hs hs' ▸ hs'w
    have hw_sub_u : SubZ w u := fun n hnw => by
      rcases hle with hlt | rfl
      · exact ord_sub_vat hM hu n (hδ.1 w hlt n hnw)
      · exact ord_sub_vat hM hu n hnw
    exact ⟨fun _ => hw_sub_u b hbw, fun _ => hw_sub_u a haw⟩
  · exact Iff.rfl

private lemma qrF0_F1_mem_vat_ge_omega {w δ u a y : M} (hw : IsOmegaZ w) (hδ : IsOrdZ δ)
    (hle : MemZ w δ ∨ w = δ) (hu : IsVAtZ u δ)
    (hf : IsQRF0Z a y ∨ IsQRF1Z a y) : MemZ a u ↔ MemZ y u := by
  have hwO : IsOrdZ w := omega_ord hM hw
  obtain ⟨e, he, hew⟩ := hw.1.1
  have hsh_back : ∀ {α v z t : M}, IsVAtZ v α → IsQRShiftZ z t → MemZ t v → MemZ z v := by
    intro α v z t hv hsh ht
    rcases hsh with ⟨_, hs⟩ | ⟨_, rfl⟩
    · exact vat_trans hM hv t ht z ((hs z).mpr (Or.inr rfl))
    · exact ht
  rcases hle with hlt | rfl
  · -- Case `w ∈ δ`.
    constructor
    · intro hau
      obtain ⟨β, hβδ, vβ, hvβ, haβ⟩ := (vat_mem_iff hM hu).mp hau
      obtain ⟨γ, hγO, hγeq, hβγ, hwγ⟩ := ord_max hM (ord_mem hδ hβδ) hwO
      have hγδ : MemZ γ δ := by rcases hγeq with rfl | rfl; exact hβδ; exact hlt
      obtain ⟨vγ, hvγ⟩ := vat_ex hM hγO
      have haγ : SubZ a vγ := fun z hza => vat_mono hM (ord_mem hδ hβδ) hγO hβγ hvβ hvγ z (haβ z hza)
      have heγ : MemZ e vγ := ord_sub_vat hM hvγ e (by rcases hwγ with h1 | rfl; exact hγO.1 w h1 e hew; exact hew)
      have hyγ : SubZ y vγ := by
        intro t hty
        rcases hf with hf0 | hf1
        · obtain ⟨z, hza, hsh⟩ := (hf0 t).mp hty
          exact (qrShift_mem_vat_ge_omega hM hw hγO hwγ hvγ hsh).mp (haγ z hza)
        · rcases (hf1 t).mp hty with hte | ⟨z, hza, hsh⟩
          · exact emp_uniq hM hte he ▸ heγ
          · exact (qrShift_mem_vat_ge_omega hM hw hγO hwγ hvγ hsh).mp (haγ z hza)
      exact (vat_mem_iff hM hu).mpr ⟨γ, hγδ, vγ, hvγ, hyγ⟩
    · intro hyu
      obtain ⟨β, hβδ, vβ, hvβ, hyβ⟩ := (vat_mem_iff hM hu).mp hyu
      refine (vat_mem_iff hM hu).mpr ⟨β, hβδ, vβ, hvβ, fun z hza => ?_⟩
      obtain ⟨t, ht⟩ := qrShift_ex hM z
      have hty : MemZ t y := by
        rcases hf with hf0 | hf1
        · exact (hf0 t).mpr ⟨z, hza, ht⟩
        · exact (hf1 t).mpr (Or.inr ⟨z, hza, ht⟩)
      exact hsh_back hvβ ht (hyβ t hty)
  · -- Case `δ = w`.
    constructor
    · intro hau
      obtain ⟨k, hkw, vk, hvk, hak⟩ := (vat_mem_iff hM hu).mp hau
      have hkO : IsOrdZ k := ord_mem hwO hkw
      obtain ⟨sk, hsk, hskw⟩ := hw.1.2 k hkw
      have hskO : IsOrdZ sk := ord_succ hkO hsk
      obtain ⟨vsk, hvsk⟩ := vat_ex hM hskO
      have hesk : MemZ e vsk := (vat_step hM hkO hsk hvk hvsk e).mpr (fun z hz => absurd hz (he z))
      have hysk : SubZ y vsk := by
        intro t hty
        have hsh_step : ∀ z : M, MemZ z a → IsQRShiftZ z t → MemZ t vsk := by
          intro z hza hsh
          have hzk : MemZ z vk := hak z hza
          rcases hsh with ⟨_, hs⟩ | ⟨_, rfl⟩
          · exact (vat_step hM hkO hsk hvk hvsk t).mpr fun q hqt => by
              rcases (hs q).mp hqt with hqz | rfl
              · exact vat_trans hM hvk z hzk q hqz
              · exact hzk
          · exact vat_mono hM hkO hskO (Or.inl ((hsk k).mpr (Or.inr rfl))) hvk hvsk t hzk
        rcases hf with hf0 | hf1
        · obtain ⟨z, hza, hsh⟩ := (hf0 t).mp hty; exact hsh_step z hza hsh
        · rcases (hf1 t).mp hty with hte | ⟨z, hza, hsh⟩
          · exact emp_uniq hM hte he ▸ hesk
          · exact hsh_step z hza hsh
      exact (vat_mem_iff hM hu).mpr ⟨sk, hskw, vsk, hvsk, hysk⟩
    · intro hyu
      obtain ⟨k, hkw, vk, hvk, hyk⟩ := (vat_mem_iff hM hu).mp hyu
      refine (vat_mem_iff hM hu).mpr ⟨k, hkw, vk, hvk, fun z hza => ?_⟩
      obtain ⟨t, ht⟩ := qrShift_ex hM z
      have hty : MemZ t y := by
        rcases hf with hf0 | hf1
        · exact (hf0 t).mpr ⟨z, hza, ht⟩
        · exact (hf1 t).mpr (Or.inr ⟨z, hza, ht⟩)
      exact hsh_back hvk ht (hyk t hty)

private lemma flatPair_mem_vat {w α v p x y : M} (hw : IsOmegaZ w) (hα : IsOrdZ α)
    (hle : MemZ w α ∨ w = α) (hv : IsVAtZ v α) (hp : IsFlatPairZ p x y) :
    MemZ p v ↔ MemZ x v ∧ MemZ y v := by
  have hwO : IsOrdZ w := omega_ord hM hw
  rcases hle with hlt | rfl
  · -- Case `w ∈ α`.
    constructor
    · intro hpv
      obtain ⟨δ, hδα, u, hu, hpu⟩ := (vat_mem_iff hM hv).mp hpv
      obtain ⟨γ, hγO, hγeq, hδγ, hwγ⟩ := ord_max hM (ord_mem hα hδα) hwO
      have hγα : MemZ γ α := by rcases hγeq with rfl | rfl; exact hδα; exact hlt
      obtain ⟨vγ, hvγ⟩ := vat_ex hM hγO
      have hpγ : SubZ p vγ := fun q hqp => vat_mono hM (ord_mem hα hδα) hγO hδγ hu hvγ q (hpu q hqp)
      refine ⟨(vat_mem_iff hM hv).mpr ⟨γ, hγα, vγ, hvγ, fun a hax => ?_⟩,
              (vat_mem_iff hM hv).mpr ⟨γ, hγα, vγ, hvγ, fun b hby => ?_⟩⟩
      · obtain ⟨q, hq⟩ := qrF0_ex hM a
        exact (qrF0_F1_mem_vat_ge_omega hM hw hγO hwγ hvγ (Or.inl hq)).mpr (hpγ q ((hp q).mpr (Or.inl ⟨a, hax, hq⟩)))
      · obtain ⟨q, hq⟩ := qrF1_ex hM b
        exact (qrF0_F1_mem_vat_ge_omega hM hw hγO hwγ hvγ (Or.inr hq)).mpr (hpγ q ((hp q).mpr (Or.inr ⟨b, hby, hq⟩)))
    · rintro ⟨hxv, hyv⟩
      obtain ⟨δ₁, hδ₁α, u₁, hu₁, hx1⟩ := (vat_mem_iff hM hv).mp hxv
      obtain ⟨δ₂, hδ₂α, u₂, hu₂, hy2⟩ := (vat_mem_iff hM hv).mp hyv
      obtain ⟨γ₀, hγ₀O, hγ₀eq, h1, h2⟩ := ord_max hM (ord_mem hα hδ₁α) (ord_mem hα hδ₂α)
      have hγ₀α : MemZ γ₀ α := by rcases hγ₀eq with rfl | rfl; exact hδ₁α; exact hδ₂α
      obtain ⟨γ, hγO, hγeq, hγ₀γ, hwγ⟩ := ord_max hM hγ₀O hwO
      have hγα : MemZ γ α := by rcases hγeq with rfl | rfl; exact hγ₀α; exact hlt
      obtain ⟨vγ, hvγ⟩ := vat_ex hM hγO
      have h1' : MemZ δ₁ γ ∨ δ₁ = γ := by
        rcases h1 with hlt1 | rfl
        · rcases hγ₀γ with hlt2 | rfl; exact Or.inl (hγO.1 γ₀ hlt2 δ₁ hlt1); exact Or.inl hlt1
        · exact hγ₀γ
      have h2' : MemZ δ₂ γ ∨ δ₂ = γ := by
        rcases h2 with hlt1 | rfl
        · rcases hγ₀γ with hlt2 | rfl; exact Or.inl (hγO.1 γ₀ hlt2 δ₂ hlt1); exact Or.inl hlt1
        · exact hγ₀γ
      refine (vat_mem_iff hM hv).mpr ⟨γ, hγα, vγ, hvγ, fun q hqp => ?_⟩
      rcases (hp q).mp hqp with ⟨a, hax, hq⟩ | ⟨b, hby, hq⟩
      · exact (qrF0_F1_mem_vat_ge_omega hM hw hγO hwγ hvγ (Or.inl hq)).mp
          (vat_mono hM (ord_mem hα hδ₁α) hγO h1' hu₁ hvγ a (hx1 a hax))
      · exact (qrF0_F1_mem_vat_ge_omega hM hw hγO hwγ hvγ (Or.inr hq)).mp
          (vat_mono hM (ord_mem hα hδ₂α) hγO h2' hu₂ hvγ b (hy2 b hby))
  · -- Case `α = w`.
    constructor
    · intro hpv
      obtain ⟨k, hkw, vk, hvk, hpk⟩ := (vat_mem_iff hM hv).mp hpv
      have hfin_back : ∀ {a q : M}, (IsQRF0Z a q ∨ IsQRF1Z a q) → MemZ q vk → MemZ a vk := by
        intro a q hf hqk
        obtain ⟨m, hmk, vm, hvm, hqm⟩ := (vat_mem_iff hM hvk).mp hqk
        refine (vat_mem_iff hM hvk).mpr ⟨m, hmk, vm, hvm, fun z hza => ?_⟩
        obtain ⟨t, ht⟩ := qrShift_ex hM z
        have htq : MemZ t q := by
          rcases hf with hf0 | hf1; exact (hf0 t).mpr ⟨z, hza, ht⟩; exact (hf1 t).mpr (Or.inr ⟨z, hza, ht⟩)
        rcases ht with ⟨_, hs⟩ | ⟨_, rfl⟩
        · exact vat_trans hM hvm t (hqm t htq) z ((hs z).mpr (Or.inr rfl))
        · exact hqm t htq
      refine ⟨(vat_mem_iff hM hv).mpr ⟨k, hkw, vk, hvk, fun a hax => ?_⟩,
              (vat_mem_iff hM hv).mpr ⟨k, hkw, vk, hvk, fun b hby => ?_⟩⟩
      · obtain ⟨q, hq⟩ := qrF0_ex hM a
        exact hfin_back (Or.inl hq) (hpk q ((hp q).mpr (Or.inl ⟨a, hax, hq⟩)))
      · obtain ⟨q, hq⟩ := qrF1_ex hM b
        exact hfin_back (Or.inr hq) (hpk q ((hp q).mpr (Or.inr ⟨b, hby, hq⟩)))
    · rintro ⟨hxv, hyv⟩
      obtain ⟨k₁, hk₁w, vk₁, hvk₁, hx1⟩ := (vat_mem_iff hM hv).mp hxv
      obtain ⟨k₂, hk₂w, vk₂, hvk₂, hy2⟩ := (vat_mem_iff hM hv).mp hyv
      obtain ⟨k, hkO, hkeq, h1, h2⟩ := ord_max hM (ord_mem hwO hk₁w) (ord_mem hwO hk₂w)
      have hkw : MemZ k w := by rcases hkeq with rfl | rfl; exact hk₁w; exact hk₂w
      obtain ⟨s1, hs1, hs1w⟩ := hw.1.2 k hkw
      obtain ⟨s2, hs2, hs2w⟩ := hw.1.2 s1 hs1w
      have hs1O : IsOrdZ s1 := ord_succ hkO hs1
      have hs2O : IsOrdZ s2 := ord_succ hs1O hs2
      obtain ⟨vk, hvk⟩ := vat_ex hM hkO
      obtain ⟨vs1, hvs1⟩ := vat_ex hM hs1O
      obtain ⟨vs2, hvs2⟩ := vat_ex hM hs2O
      obtain ⟨e, he, _⟩ := hw.1.1
      have hes1 : MemZ e vs1 := (vat_step hM hkO hs1 hvk hvs1 e).mpr (fun z hz => absurd hz (he z))
      have hfin_fwd : ∀ {a q : M}, MemZ a vk → (IsQRF0Z a q ∨ IsQRF1Z a q) → MemZ q vs2 := by
        intro a q hak hf
        refine (vat_step hM hs1O hs2 hvs1 hvs2 q).mpr fun t htq => ?_
        have hstep : ∀ z : M, MemZ z a → IsQRShiftZ z t → MemZ t vs1 := by
          intro z hza hsh
          have hzk : MemZ z vk := vat_trans hM hvk a hak z hza
          rcases hsh with ⟨_, hs⟩ | ⟨_, rfl⟩
          · exact (vat_step hM hkO hs1 hvk hvs1 t).mpr fun r hrt => by
              rcases (hs r).mp hrt with hrz | rfl
              · exact vat_trans hM hvk z hzk r hrz
              · exact hzk
          · exact vat_mono hM hkO hs1O (Or.inl ((hs1 k).mpr (Or.inr rfl))) hvk hvs1 t hzk
        rcases hf with hf0 | hf1
        · obtain ⟨z, hza, hsh⟩ := (hf0 t).mp htq; exact hstep z hza hsh
        · rcases (hf1 t).mp htq with hte | ⟨z, hza, hsh⟩
          · exact emp_uniq hM hte he ▸ hes1
          · exact hstep z hza hsh
      refine (vat_mem_iff hM hv).mpr ⟨s2, hs2w, vs2, hvs2, fun q hqp => ?_⟩
      rcases (hp q).mp hqp with ⟨a, hax, hq⟩ | ⟨b, hby, hq⟩
      · exact hfin_fwd (vat_mono hM (ord_mem hwO hk₁w) hkO h1 hvk₁ hvk a (hx1 a hax)) (Or.inl hq)
      · exact hfin_fwd (vat_mono hM (ord_mem hwO hk₂w) hkO h2 hvk₂ hvk b (hy2 b hby)) (Or.inr hq)

private lemma flatSec_ex_mem_vat {w α v a : M} (hw : IsOmegaZ w) (hα : IsOrdZ α)
    (hle : MemZ w α ∨ w = α) (hv : IsVAtZ v α) (ha : MemZ a v) (x : M) :
    ∃ s : M, IsFlatSecZ a x s ∧ MemZ s v := by
  let secF : SFormulaJ := incl.onBoundedFormula (inFlatSecF 1 2 0)
  have hSafe : SafeJ secF :=
    bandJ_of_band (band_inFlatSecF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  let env : ℕ → M := Function.update (Function.update (fun _ => x) 1 a) 2 x
  obtain ⟨s, hs⟩ := ax_sepJ hM secF 0 (by omega) hSafe v env
  have hs_iff : ∀ y : M, MemZ y s ↔ MemZ y v ∧ InFlatSecZ a x y := fun y => by
    rw [hs y]
    refine and_congr_right fun _ => ?_
    simp only [secF, env, realize_onBoundedFormula_formula,
      r_inFlatSecF (a := 1) (x := 2) (y := 0) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simp [Function.update]
  have hs_sec : IsFlatSecZ a x s := fun y => by
    rw [hs_iff y]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨p, hp, hpa⟩ := h
    exact ((flatPair_mem_vat hM hw hα hle hv hp).mp (vat_trans hM hv a ha p hpa)).2
  have hs_v : MemZ s v := by
    have hwO : IsOrdZ w := omega_ord hM hw
    obtain ⟨δ, hδα, u, hu, hau⟩ := (vat_mem_iff hM hv).mp ha
    rcases hle with hlt | rfl
    · obtain ⟨γ, hγO, hγeq, hδγ, hwγ⟩ := ord_max hM (ord_mem hα hδα) hwO
      have hγα : MemZ γ α := by rcases hγeq with rfl | rfl; exact hδα; exact hlt
      obtain ⟨vγ, hvγ⟩ := vat_ex hM hγO
      refine (vat_mem_iff hM hv).mpr ⟨γ, hγα, vγ, hvγ, fun y hys => ?_⟩
      obtain ⟨p, hp, hpa⟩ := (hs_sec y).mp hys
      exact ((flatPair_mem_vat hM hw hγO hwγ hvγ hp).mp
        (vat_mono hM (ord_mem hα hδα) hγO hδγ hu hvγ p (hau p hpa))).2
    · refine (vat_mem_iff hM hv).mpr ⟨δ, hδα, u, hu, fun y hys => ?_⟩
      obtain ⟨p, hp, hpa⟩ := (hs_sec y).mp hys
      have hpu : MemZ p u := hau p hpa
      obtain ⟨m, hmδ, vm, hvm, hpm⟩ := (vat_mem_iff hM hu).mp hpu
      refine (vat_mem_iff hM hu).mpr ⟨m, hmδ, vm, hvm, fun b hby => ?_⟩
      obtain ⟨q, hq⟩ := qrF1_ex hM b
      have hqvm : MemZ q vm := hpm q ((hp q).mpr (Or.inr ⟨b, hby, hq⟩))
      obtain ⟨r, hrm, vr, hvr, hqr⟩ := (vat_mem_iff hM hvm).mp hqvm
      refine (vat_mem_iff hM hvm).mpr ⟨r, hrm, vr, hvr, fun z hzb => ?_⟩
      obtain ⟨t, ht⟩ := qrShift_ex hM z
      have htvr : MemZ t vr := hqr t ((hq t).mpr (Or.inr ⟨z, hzb, ht⟩))
      rcases ht with ⟨_, hsz⟩ | ⟨_, rfl⟩
      · exact vat_trans hM hvr t htvr z ((hsz z).mpr (Or.inr rfl))
      · exact htvr
  exact ⟨s, hs_sec, hs_v⟩

/-! #### Goldberg-Schlutzenberg Lemma 3.8, Lemma 3.9, and Theorem 3.10 -/

/-- Lemma 3.8: If `j ↾ V_α` is cofinal, then `j ↾ V_{α+1} = (j ↾ V_α)^+`. -/
private lemma canonExt_of_cofinal {α s₁ v v₁ : M} (hα : IsOrdZ α)
    (hjα : jApp α = α) (hv : IsVAtZ v α) (hs₁ : IsSuccZ s₁ α) (hv₁ : IsVAtZ v₁ s₁)
    (hcof : ∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c) :
    ∀ X c : M, MemZ X v₁ →
      (MemZ c (jApp X) ↔
        ∃ a b : M, MemZ a v ∧ MemZ b v ∧
          (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
          InFlatFamZ (jApp a) (jApp b) c) := by
  have hjv : jApp v = v := vat_uniq hM (hjα ▸ (j_vat hM v α).mp hv) hv
  have hjs₁ : jApp s₁ = s₁ := succ_uniq hM (hjα ▸ j_succ hM hs₁) hs₁
  have hjv₁ : jApp v₁ = v₁ := vat_uniq hM (hjs₁ ▸ (j_vat hM v₁ s₁).mp hv₁) hv₁
  intro X c hXv₁
  constructor
  · intro hc
    have hcv : MemZ c v :=
      (vat_step hM hα hs₁ hv hv₁ (jApp X)).mp (hjv₁ ▸ (j_mem hM X v₁).mp hXv₁) c hc
    obtain ⟨a, b, hav, hbv, hcfam⟩ := hcof c hcv
    -- Separate `b' = {x ∈ b | ∀ s, IsFlatSecZ a x s → MemZ s X}` (`SubZ b' b`, so `MemZ b' v`).
    let subSecF : SFormulaJ := allJ 20 (incl.onBoundedFormula (isFlatSecF 1 0 20) ⟹ memJ 20 2)
    have hSafe : SafeJ subSecF :=
      bandJ_allJ (bandJ_imp (bandJ_of_band (band_isFlatSecF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
    let env : ℕ → M := Function.update (Function.update (fun _ => X) 1 a) 2 X
    obtain ⟨b', hb'⟩ := ax_sepJ hM subSecF 0 (by omega) hSafe b env
    have hb'_m : ∀ x : M, MemZ x b' ↔ MemZ x b ∧ ∀ s : M, IsFlatSecZ a x s → MemZ s X := fun x => by
      rw [hb' x]
      refine and_congr_right fun _ => ?_
      simp only [subSecF, env, realize_allJ, Formula.realize_imp, realize_memJ,
        realize_onBoundedFormula_formula,
        r_isFlatSecF (a := 1) (x := 0) (s := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp [Function.update]
    have hb'v : MemZ b' v := vat_sub_mem hM hv hbv (fun x hx => ((hb'_m x).mp hx).1)
    -- Push the characterization of `b'` across `j` via `ax_elem`!
    let b'DefF : SFormula :=
      all 10 (mem 10 0 ⇔ (mem 10 1 ⊓ all 11 (isFlatSecF 2 10 11 ⟹ mem 11 3)))
    have hb'Def_r : ∀ env' : ℕ → M, Formula.Realize b'DefF env' ↔
        ∀ x : M, MemZ x (env' 0) ↔ MemZ x (env' 1) ∧ ∀ s : M, IsFlatSecZ (env' 2) x s → MemZ s (env' 3) :=
      fun env' => by
        simp only [b'DefF, realize_all, Formula.realize_iff, Formula.realize_inf, Formula.realize_imp,
          realize_mem, r_isFlatSecF (a := 2) (x := 10) (s := 11) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), Function.update_of_ne (by omega : (2 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 11), Function.update_of_ne (by omega : (3 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 11), Function.update_of_ne (by omega : (10 : ℕ) ≠ 11)]
    let v0 : ℕ → M := Function.update (Function.update (Function.update (fun _ => X) 0 b') 1 b) 2 a
    have hjb'_m : ∀ x : M, MemZ x (jApp b') ↔ MemZ x (jApp b) ∧ ∀ s : M, IsFlatSecZ (jApp a) x s → MemZ s (jApp X) := by
      have h := (hb'Def_r (jApp ∘ v0)).mp ((ax_elem hM b'DefF v0).mp ((hb'Def_r v0).mpr (by simpa [v0] using hb'_m)))
      simpa [v0, Function.comp] using h
    refine ⟨a, b', hav, hb'v, ?_, ?_⟩
    · rintro d ⟨x, hxb', hsec⟩; exact ((hb'_m x).mp hxb').2 d hsec
    · obtain ⟨x, hxjb, hsec⟩ := hcfam
      refine ⟨x, (hjb'_m x).mpr ⟨hxjb, fun s hs => ?_⟩, hsec⟩
      have hseq : s = c := ax_ext hM s c fun y => (hs y).trans (hsec y).symm
      exact hseq ▸ hc
  · rintro ⟨a, b, _, _, hsub, hcfam⟩
    let subFamF : SFormula := all 10 (inFlatFamF 0 1 10 ⟹ mem 10 2)
    have hsub_r : ∀ env' : ℕ → M, Formula.Realize subFamF env' ↔
        ∀ d : M, InFlatFamZ (env' 0) (env' 1) d → MemZ d (env' 2) := fun env' => by
      simp only [subFamF, realize_all, Formula.realize_imp, realize_mem,
        r_inFlatFamF (a := 0) (b := 1) (c := 10) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), Function.update_of_ne (by omega : (2 : ℕ) ≠ 10)]
    let v0 : ℕ → M := Function.update (Function.update (fun _ => X) 0 a) 1 b
    have hj_sub := (hsub_r (jApp ∘ v0)).mp ((ax_elem hM subFamF v0).mp ((hsub_r v0).mpr (by simpa [v0] using hsub)))
    simpa [v0, Function.comp] using hj_sub c hcfam

/-- Lemma 3.9: If `j ↾ V_{α+1} = (j ↾ V_α)^+`, then `j ↾ V_{α+2}` is cofinal! -/
private lemma cofinal_step2_of_canonExt {w α s₁ s₂ v v₁ v₂ : M} (hw : IsOmegaZ w)
    (hα : IsOrdZ α) (hle : MemZ w α ∨ w = α) (hjα : jApp α = α)
    (hv : IsVAtZ v α) (hs₁ : IsSuccZ s₁ α) (hv₁ : IsVAtZ v₁ s₁)
    (hs₂ : IsSuccZ s₂ s₁) (hv₂ : IsVAtZ v₂ s₂)
    (hcan : ∀ X c : M, MemZ X v₁ →
      (MemZ c (jApp X) ↔
        ∃ a b : M, MemZ a v ∧ MemZ b v ∧
          (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
          InFlatFamZ (jApp a) (jApp b) c)) :
    ∀ C : M, MemZ C v₂ → ∃ A B : M, MemZ A v₂ ∧ MemZ B v₂ ∧ InFlatFamZ (jApp A) (jApp B) C := by
  have hs₁O : IsOrdZ s₁ := ord_succ hα hs₁
  have hw_lt_s₁ : MemZ w s₁ := by
    rcases hle with hlt | rfl
    · exact (hs₁ w).mpr (Or.inl hlt)
    · exact (hs₁ w).mpr (Or.inr rfl)
  have hjv : jApp v = v := vat_uniq hM (hjα ▸ (j_vat hM v α).mp hv) hv
  have hjs₁ : jApp s₁ = s₁ := succ_uniq hM (hjα ▸ j_succ hM hs₁) hs₁
  have hjv₁ : jApp v₁ = v₁ := vat_uniq hM (hjs₁ ▸ (j_vat hM v₁ s₁).mp hv₁) hv₁
  -- Build `B = {x ∈ v₁ | IsFlatFunZ x v}` (so `MemZ B v₂` and `jApp B = B`).
  let bF : SFormulaJ := incl.onBoundedFormula (isFlatFunF 0 1)
  have hSafeB : SafeJ bF := bandJ_of_band (band_isFlatFunF (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨B, hB⟩ := ax_sepJ hM bF 0 (by omega) hSafeB v₁ (Function.update (fun _ => v) 1 v)
  have hB_m : ∀ x : M, MemZ x B ↔ MemZ x v₁ ∧ IsFlatFunZ x v := fun x => by
    rw [hB x]
    refine and_congr_right fun _ => ?_
    simp [bF, realize_onBoundedFormula_formula,
      r_isFlatFunF (x := 0) (u := 1) _ (Or.inl (by omega)) (Or.inl (by omega))]
  have hBv₂ : MemZ B v₂ := (vat_step hM hs₁O hs₂ hv₁ hv₂ B).mpr fun x hx => ((hB_m x).mp hx).1
  have hjB : jApp B = B := by
    let bfDef : SFormula := all 10 (mem 10 0 ⇔ (mem 10 1 ⊓ isFlatFunF 10 2))
    have hbf_r : ∀ env' : ℕ → M, Formula.Realize bfDef env' ↔
        ∀ x : M, MemZ x (env' 0) ↔ MemZ x (env' 1) ∧ IsFlatFunZ x (env' 2) := fun env' => by
      simp only [bfDef, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_isFlatFunF (x := 10) (u := 2) _ (Or.inl (by omega)) (Or.inl (by omega)),
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), Function.update_of_ne (by omega : (2 : ℕ) ≠ 10)]
    let v0 : ℕ → M := Function.update (Function.update (fun _ => v) 0 B) 1 v₁
    have h := (hbf_r (jApp ∘ v0)).mp ((ax_elem hM bfDef v0).mp ((hbf_r v0).mpr (by simpa [v0] using hB_m)))
    exact ax_ext hM (jApp B) B fun x => by
      have hx := h x; simp [v0, Function.comp, hjv₁, hjv] at hx; rw [hx, hB_m x]
  -- Build the flat graph `wj = {⌈a, j(a)⌉ | a ∈ v}` (`MemZ wj B`).
  let wjF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ exJ 21 (Term.equal (jTerm 20) (Term.var 21) ⊓
    incl.onBoundedFormula (isFlatPairF 0 20 21)))
  have hSafeWJ : SafeJ wjF :=
    bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_exJ (bandJ_inf (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))
  obtain ⟨wj, hwj⟩ := ax_sepJ hM wjF 0 (by omega) hSafeWJ v (Function.update (fun _ => v) 1 v)
  have hwj_m : ∀ p : M, MemZ p wj ↔ MemZ p v ∧ ∃ a : M, MemZ a v ∧ IsFlatPairZ p a (jApp a) := fun p => by
    rw [hwj p]
    refine and_congr_right fun _ => ?_
    simp [wjF, realize_exJ, Formula.realize_inf, realize_memJ, Formula.realize_equal, realize_jTerm,
      Term.realize, realize_onBoundedFormula_formula,
      r_isFlatPairF (p := 0) (x := 20) (y := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
  have hwj_sec : ∀ a b : M, InFlatSecZ wj a b ↔ MemZ a v ∧ b = jApp a := fun a b => by
    constructor
    · rintro ⟨p, hp, hpwj⟩
      obtain ⟨_, a', ha'v, hp'⟩ := (hwj_m p).mp hpwj
      obtain ⟨rfl, rfl⟩ := flatPair_inj hM hw hp hp'
      exact ⟨ha'v, rfl⟩
    · rintro ⟨hav, rfl⟩
      obtain ⟨p, hp⟩ := flatPair_ex hM a (jApp a)
      have hpv : MemZ p v := (flatPair_mem_vat hM hw hα hle hv hp).mpr ⟨hav, hjv ▸ (j_mem hM a v).mp hav⟩
      exact ⟨p, hp, (hwj_m p).mpr ⟨hpv, a, hav, hp⟩⟩
  have hwjB : MemZ wj B := by
    refine (hB_m wj).mpr ⟨(vat_step hM hα hs₁ hv hv₁ wj).mpr (fun p hp => ((hwj_m p).mp hp).1),
      fun p hp => ((hwj_m p).mp hp).1,
      fun a hav => ⟨jApp a, hjv ▸ (j_mem hM a v).mp hav, (hwj_sec a (jApp a)).mpr ⟨hav, rfl⟩⟩,
      fun a b₁ b₂ _ h1 h2 => ((hwj_sec a b₁).mp h1).2.trans ((hwj_sec a b₂).mp h2).2.symm⟩
  -- For any `C ∈ v₂`, separate `A = {⌈x, y⌉ ∈ v₁ | x ∈ B ∧ y ∈ v₁ ∧ ∃ z, (∀ t, t ∈ z ↔ InCanonExtZ x v y t) ∧ z ∈ C}`.
  intro C hCv₂
  let aBodyF (pVar bVar v1Var vVar cVar : ℕ) : SFormula :=
    ex 20 (ex 21 (mem 20 bVar ⊓ mem 21 v1Var ⊓ isFlatPairF pVar 20 21 ⊓
      ex 22 (all 23 (mem 23 22 ⇔ inCanonExtF 20 vVar 21 23) ⊓ mem 22 cVar)))
  have hBandAB : ∀ {pVar bVar v1Var vVar cVar : ℕ},
      pVar < 100 → bVar < 100 → v1Var < 100 → vVar < 100 → cVar < 100 →
      Band 500 (aBodyF pVar bVar v1Var vVar cVar) := fun hp hb hv1 hv0 hc =>
    band_ex (band_ex (band_inf (band_inf (band_inf
      (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
      (band_mem (Or.inl (by omega)) (Or.inl (by omega))))
      (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (band_ex (band_inf (band_all (band_iff (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (band_inCanonExtF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (band_mem (Or.inl (by omega)) (Or.inl (by omega)))))))
  have hr_AB : ∀ (env' : ℕ → M),
      Formula.Realize (aBodyF 10 1 2 3 4) env' ↔
        ∃ x y : M, MemZ x (env' 1) ∧ MemZ y (env' 2) ∧ IsFlatPairZ (env' 10) x y ∧
          ∃ z : M, (∀ t : M, MemZ t z ↔ InCanonExtZ x (env' 3) y t) ∧ MemZ z (env' 4) := fun env' => by
    simp only [aBodyF, realize_ex, Formula.realize_inf, realize_all, Formula.realize_iff, realize_mem,
      r_isFlatPairF (p := 10) (x := 20) (y := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_inCanonExtF (x := 20) (u := 3) (y := 21) (z := 23) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      Function.update_self,
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 21), Function.update_of_ne (by omega : (3 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 23), Function.update_of_ne (by omega : (4 : ℕ) ≠ 20),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 21), Function.update_of_ne (by omega : (4 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (10 : ℕ) ≠ 20), Function.update_of_ne (by omega : (10 : ℕ) ≠ 21),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (20 : ℕ) ≠ 23), Function.update_of_ne (by omega : (21 : ℕ) ≠ 22),
      Function.update_of_ne (by omega : (21 : ℕ) ≠ 23), Function.update_of_ne (by omega : (22 : ℕ) ≠ 23),
      and_assoc]
  let envA : ℕ → M := Function.update (Function.update (Function.update (Function.update (fun _ => C) 1 B) 2 v₁) 3 v) 4 C
  obtain ⟨A, hA⟩ := ax_sepJ hM (incl.onBoundedFormula (aBodyF 10 1 2 3 4)) 10 (by omega)
    (bandJ_of_band (hBandAB (by omega) (by omega) (by omega) (by omega) (by omega))) v₁ envA
  have hA_m : ∀ p : M, MemZ p A ↔ MemZ p v₁ ∧
      ∃ x y : M, MemZ x B ∧ MemZ y v₁ ∧ IsFlatPairZ p x y ∧
        ∃ z : M, (∀ t : M, MemZ t z ↔ InCanonExtZ x v y t) ∧ MemZ z C := fun p => by
    rw [hA p]
    refine and_congr_right fun _ => ?_
    rw [realize_onBoundedFormula_formula, hr_AB]
    simp [envA, Function.update]
  have hAv₂ : MemZ A v₂ := (vat_step hM hs₁O hs₂ hv₁ hv₂ A).mpr fun p hp => ((hA_m p).mp hp).1
  -- Push the defining equivalence of `A` across `j` via `ax_elem`!
  let aDefF : SFormula := all 10 (mem 10 0 ⇔ (mem 10 2 ⊓ aBodyF 10 1 2 3 4))
  let v0 : ℕ → M := Function.update envA 0 A
  have hjA_m : ∀ p : M, MemZ p (jApp A) ↔ MemZ p v₁ ∧
      ∃ x y : M, MemZ x B ∧ MemZ y v₁ ∧ IsFlatPairZ p x y ∧
        ∃ z : M, (∀ t : M, MemZ t z ↔ InCanonExtZ x v y t) ∧ MemZ z (jApp C) := by
    have h1 : Formula.Realize aDefF v0 := by
      simp only [aDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_AB]
      intro p
      simp only [v0, envA, Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 10)]
      simp only [Function.update, hA_m p]; simp
    have h2 := (ax_elem hM aDefF v0).mp h1
    simp only [aDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_AB] at h2
    intro p
    have hp := h2 p
    simp only [v0, envA, Function.comp, Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 10),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 10),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 10),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 10)] at hp
    simpa [Function.update, hjB, hjv₁, hjv] using hp
  -- Show `IsFlatSecZ (jApp A) wj C`, hence `InFlatFamZ (jApp A) (jApp B) C`!
  refine ⟨A, B, hAv₂, hBv₂, wj, hjB.symm ▸ hwjB, fun y => ?_⟩
  have hcan_wj : ∀ y' : M, MemZ y' v₁ → ∀ t : M, InCanonExtZ wj v y' t ↔ MemZ t (jApp y') := by
    intro y' hy'v₁ t
    rw [hcan y' t hy'v₁]
    constructor
    · rintro ⟨a, b, a', b', hav, hbv, ha', hb', hsub, hfam⟩
      have ha'eq : a' = jApp a := ((hwj_sec a a').mp ha').2
      have hb'eq : b' = jApp b := ((hwj_sec b b').mp hb').2
      exact ⟨a, b, hav, hbv, hsub, ha'eq ▸ hb'eq ▸ hfam⟩
    · rintro ⟨a, b, hav, hbv, hsub, hfam⟩
      exact ⟨a, b, jApp a, jApp b, hav, hbv, (hwj_sec a (jApp a)).mpr ⟨hav, rfl⟩,
        (hwj_sec b (jApp b)).mpr ⟨hbv, rfl⟩, hsub, hfam⟩
  constructor
  · intro hyC
    have hyv₁ : MemZ y v₁ := (vat_step hM hs₁O hs₂ hv₁ hv₂ C).mp hCv₂ y hyC
    obtain ⟨p, hp⟩ := flatPair_ex hM wj y
    have hpv₁ : MemZ p v₁ := (flatPair_mem_vat hM hw hs₁O (Or.inl hw_lt_s₁) hv₁ hp).mpr ⟨((hB_m wj).mp hwjB).1, hyv₁⟩
    refine ⟨p, hp, (hjA_m p).mpr ⟨hpv₁, wj, y, hwjB, hyv₁, hp, jApp y, fun t => (hcan_wj y hyv₁ t).symm,
      (j_mem hM y C).mp hyC⟩⟩
  · rintro ⟨p, hp, hpjA⟩
    obtain ⟨_, x', y', _, hy'v₁, hp', z, hz_spec, hzjC⟩ := (hjA_m p).mp hpjA
    obtain ⟨rfl, rfl⟩ := flatPair_inj hM hw hp hp'
    have hzeq : z = jApp y := ax_ext hM z (jApp y) fun t => (hz_spec t).trans (hcan_wj y hy'v₁ t)
    exact (j_mem hM y C).mpr (hzeq ▸ hzjC)

/-- Base case of Theorem 3.10: for any `j`-fixed limit ordinal `η ≥ ω`, `j ↾ V_η` is cofinal! -/
private lemma cofinal_limit [Nonempty M] {w η v : M} (hw : IsOmegaZ w) (hηLim : IsLimOrdZ η)
    (hle : MemZ w η ∨ w = η) (_hjη : jApp η = η) (hv : IsVAtZ v η) :
    ∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c := by
  have hwO : IsOrdZ w := omega_ord hM hw
  rcases hle with hlt | rfl
  · -- Case `w ∈ η`.
    intro c hcv
    obtain ⟨γ₀, hγ₀η, u₀, hu₀, hcu₀⟩ := (vat_mem_iff hM hv).mp hcv
    obtain ⟨γ, hγO, hγeq, hγ₀γ, hwγ⟩ := ord_max hM (ord_mem hηLim.1 hγ₀η) hwO
    have hγη : MemZ γ η := by rcases hγeq with rfl | rfl; exact hγ₀η; exact hlt
    obtain ⟨sγ, hsγ, hsγη⟩ := hηLim.2.2 γ hγη
    obtain ⟨s2, hs2, hs2η⟩ := hηLim.2.2 sγ hsγη
    have hsγO : IsOrdZ sγ := ord_succ hγO hsγ
    have hs2O : IsOrdZ s2 := ord_succ hsγO hs2
    obtain ⟨vγ, hvγ⟩ := vat_ex hM hγO
    obtain ⟨vsγ, hvsγ⟩ := vat_ex hM hsγO
    obtain ⟨vs2, hvs2⟩ := vat_ex hM hs2O
    have hcvγ : MemZ c vsγ :=
      (vat_step hM hγO hsγ hvγ hvsγ c).mpr fun z hz => vat_mono hM (ord_mem hηLim.1 hγ₀η) hγO hγ₀γ hu₀ hvγ z (hcu₀ z hz)
    have hvsγ_in_v : MemZ vsγ v :=
      vat_mono hM hs2O hηLim.1 (Or.inl hs2η) hvs2 hv vsγ ((vat_step hM hsγO hs2 hvsγ hvs2 vsγ).mpr fun _ h => h)
    -- Separate `a = {⌈x, y⌉ ∈ vsγ | x ∈ vsγ ∧ y ∈ x}` (`MemZ a vs2 ⊆ v`).
    let memPairF (pVar uVar : ℕ) : SFormula :=
      ex 20 (ex 21 (mem 20 uVar ⊓ mem 21 20 ⊓ isFlatPairF pVar 20 21))
    have hBandMP : Band 500 (memPairF 0 1) :=
      band_ex (band_ex (band_inf (band_inf
        (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (band_mem (Or.inl (by omega)) (Or.inl (by omega))))
        (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    have hr_MP : ∀ env' : ℕ → M, Formula.Realize (memPairF 0 1) env' ↔
        ∃ x y : M, MemZ x (env' 1) ∧ MemZ y x ∧ IsFlatPairZ (env' 0) x y := fun env' => by
      simp only [memPairF, realize_ex, Formula.realize_inf, realize_mem,
        r_isFlatPairF (p := 0) (x := 20) (y := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        and_assoc]
    obtain ⟨a, ha⟩ := ax_sepJ hM (incl.onBoundedFormula (memPairF 0 1)) 0 (by omega)
      (bandJ_of_band hBandMP) vsγ (Function.update (fun _ => vsγ) 1 vsγ)
    have ha_m : ∀ p : M, MemZ p a ↔ MemZ p vsγ ∧ ∃ x y : M, MemZ x vsγ ∧ MemZ y x ∧ IsFlatPairZ p x y := fun p => by
      rw [ha p]; refine and_congr_right fun _ => ?_; rw [realize_onBoundedFormula_formula, hr_MP]; simp
    have hav : MemZ a v :=
      vat_mono hM hs2O hηLim.1 (Or.inl hs2η) hvs2 hv a
        ((vat_step hM hsγO hs2 hvsγ hvs2 a).mpr fun p hp => ((ha_m p).mp hp).1)
    -- Push `a`'s definition across `j` via `ax_elem`.
    let aDefF : SFormula := all 0 (mem 0 2 ⇔ (mem 0 1 ⊓ memPairF 0 1))
    let v0 : ℕ → M := Function.update (Function.update (fun _ => vsγ) 1 vsγ) 2 a
    have hja_m : ∀ p : M, MemZ p (jApp a) ↔
        MemZ p (jApp vsγ) ∧ ∃ x y : M, MemZ x (jApp vsγ) ∧ MemZ y x ∧ IsFlatPairZ p x y := by
      have h1 : Formula.Realize aDefF v0 := by
        simp only [aDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_MP]
        intro p; simpa [v0] using ha_m p
      have h2 := (ax_elem hM aDefF v0).mp h1
      simp only [aDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_MP] at h2
      intro p; simpa [v0, Function.comp] using h2 p
    have hjvsγ_vat : IsVAtZ (jApp vsγ) (jApp sγ) := (j_vat hM vsγ sγ).mp hvsγ
    have hsγ_le_jsγ : MemZ sγ (jApp sγ) ∨ sγ = jApp sγ := j_ord_le hM hsγO
    have hjsγO : IsOrdZ (jApp sγ) := (j_ord hM sγ).mp hsγO
    have hw_lt_sγ : MemZ w sγ := by
      rcases hwγ with h1 | rfl
      · exact (hsγ w).mpr (Or.inl h1)
      · exact (hsγ w).mpr (Or.inr rfl)
    have hw_lt_jsγ : MemZ w (jApp sγ) := by
      rcases hsγ_le_jsγ with h1 | hEq
      · exact hjsγO.1 sγ h1 w hw_lt_sγ
      · exact hEq ▸ hw_lt_sγ
    have hcjvsγ : MemZ c (jApp vsγ) := vat_mono hM hsγO hjsγO hsγ_le_jsγ hvsγ hjvsγ_vat c hcvγ
    refine ⟨a, vsγ, hav, hvsγ_in_v, c, hcjvsγ, fun y => ?_⟩
    constructor
    · intro hyc
      have hyjvsγ : MemZ y (jApp vsγ) := vat_trans hM hjvsγ_vat c hcjvsγ y hyc
      obtain ⟨p, hp⟩ := flatPair_ex hM c y
      have hpjvsγ : MemZ p (jApp vsγ) :=
        (flatPair_mem_vat hM hw hjsγO (Or.inl hw_lt_jsγ) hjvsγ_vat hp).mpr ⟨hcjvsγ, hyjvsγ⟩
      exact ⟨p, hp, (hja_m p).mpr ⟨hpjvsγ, c, y, hcjvsγ, hyc, hp⟩⟩
    · rintro ⟨p, hp, hpja⟩
      obtain ⟨_, x', y', _, hy'x', hp'⟩ := (hja_m p).mp hpja
      obtain ⟨rfl, rfl⟩ := flatPair_inj hM hw hp hp'
      exact hy'x'
  · -- Case `η = w`: `j` fixes every element of `V_w` since `w ∈ κ₀ = crit(j)`!
    obtain ⟨w', _, κ₀, _, hcrit, _, hfixVκ₀, _, _, _, _, _, _⟩ :=
      KunenZF.reinhardt_critical_seq_measurable hM
    have hweq : w' = w := ax_ext hM w' w fun n => ⟨fun h => hcrit.1.2 w hw.1 n h, fun h => hw.2 w' hcrit.1.1 n h⟩
    have hw_lt_κ₀ : MemZ w κ₀ := by
      rcases ord_trichotomy hM hwO hcrit.2.1.1 with h1 | h2 | h3
      · exact h1
      · exact absurd (h2 ▸ j_omega hM hw) hcrit.2.1.2.1
      · exact absurd (j_fixes_omega hM hw κ₀ h3) hcrit.2.1.2.1
    obtain ⟨vκ₀, hvκ₀⟩ := vat_ex hM hcrit.2.1.1
    have hv_fix : ∀ z : M, MemZ z v → jApp z = z := fun z hzv =>
      hfixVκ₀ vκ₀ z hvκ₀ (vat_mono hM hwO hcrit.2.1.1 (Or.inl hw_lt_κ₀) hv hvκ₀ z hzv)
    obtain ⟨e, he, hew⟩ := hw.1.1
    intro c hcv
    obtain ⟨k, hkw, vk, hvk, hck⟩ := (vat_mem_iff hM hv).mp hcv
    have hkO : IsOrdZ k := ord_mem hwO hkw
    obtain ⟨s1, hs1, hs1w⟩ := hw.1.2 k hkw; have hs1O : IsOrdZ s1 := ord_succ hkO hs1
    obtain ⟨s2, hs2, hs2w⟩ := hw.1.2 s1 hs1w; have hs2O : IsOrdZ s2 := ord_succ hs1O hs2
    obtain ⟨s3, hs3, hs3w⟩ := hw.1.2 s2 hs2w; have hs3O : IsOrdZ s3 := ord_succ hs2O hs3
    obtain ⟨s4, hs4, hs4w⟩ := hw.1.2 s3 hs3w; have hs4O : IsOrdZ s4 := ord_succ hs3O hs4
    obtain ⟨vs1, hvs1⟩ := vat_ex hM hs1O
    obtain ⟨vs2, hvs2⟩ := vat_ex hM hs2O
    obtain ⟨vs3, hvs3⟩ := vat_ex hM hs3O
    obtain ⟨vs4, hvs4⟩ := vat_ex hM hs4O
    have hes1 : MemZ e vs1 := (vat_step hM hkO hs1 hvk hvs1 e).mpr (fun z hz => absurd hz (he z))
    obtain ⟨b, hb⟩ := exists_sing hM e
    have hbv : MemZ b v := vat_mono hM hs2O hwO (Or.inl hs2w) hvs2 hv b
      ((vat_step hM hs1O hs2 hvs1 hvs2 b).mpr fun z hz => (hb z).mp hz ▸ hes1)
    let epF : SFormulaJ := exJ 20 (memJ 20 1 ⊓ incl.onBoundedFormula (isFlatPairF 0 2 20))
    have hSafeEP : SafeJ epF :=
      bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let envEP : ℕ → M := Function.update (Function.update (fun _ => e) 1 c) 2 e
    obtain ⟨a, ha⟩ := ax_sepJ hM epF 0 (by omega) hSafeEP vs3 envEP
    have ha_m : ∀ p : M, MemZ p a ↔ MemZ p vs3 ∧ ∃ y : M, MemZ y c ∧ IsFlatPairZ p e y := fun p => by
      rw [ha p]
      refine and_congr_right fun _ => ?_
      simp only [epF, envEP, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isFlatPairF (p := 0) (x := 2) (y := 20) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp [Function.update]
    have hav : MemZ a v := vat_mono hM hs4O hwO (Or.inl hs4w) hvs4 hv a
      ((vat_step hM hs3O hs4 hvs3 hvs4 a).mpr fun p hp => ((ha_m p).mp hp).1)
    refine ⟨a, b, hav, hbv, e, (hv_fix b hbv).symm ▸ (hb e).mpr rfl, fun y => ?_⟩
    rw [hv_fix a hav]
    constructor
    · intro hyc
      obtain ⟨p, hp⟩ := flatPair_ex hM e y
      have hpvs3 : MemZ p vs3 := by
        refine (vat_step hM hs2O hs3 hvs2 hvs3 p).mpr fun q hqp => ?_
        rcases (hp q).mp hqp with ⟨u, hue, _⟩ | ⟨u, huy, hq⟩
        · exact absurd hue (he u)
        · refine (vat_step hM hs1O hs2 hvs1 hvs2 q).mpr fun t htq => ?_
          rcases (hq t).mp htq with hte | ⟨z, hzu, hsh⟩
          · exact emp_uniq hM hte he ▸ hes1
          · have hzk : MemZ z vk := vat_trans hM hvk u (vat_trans hM hvk y (hck y hyc) u huy) z hzu
            rcases hsh with ⟨_, hs⟩ | ⟨_, rfl⟩
            · exact (vat_step hM hkO hs1 hvk hvs1 t).mpr fun r hrt => by
                rcases (hs r).mp hrt with hrz | rfl
                · exact vat_trans hM hvk z hzk r hrz
                · exact hzk
            · exact vat_mono hM hkO hs1O (Or.inl ((hs1 k).mpr (Or.inr rfl))) hvk hvs1 t hzk
      exact ⟨p, hp, (ha_m p).mpr ⟨hpvs3, y, hyc, hp⟩⟩
    · rintro ⟨p, hp, hpa⟩
      obtain ⟨_, y', hy'c, hp'⟩ := (ha_m p).mp hpa
      obtain ⟨_, rfl⟩ := flatPair_inj hM hw hp hp'
      exact hy'c

/-- Goldberg-Schlutzenberg Theorem 3.10: for every infinite `j`-fixed even ordinal `ε`,
`j ↾ V_ε` is cofinal and `j ↾ V_{ε+1} = (j ↾ V_ε)^+`. -/
private lemma even_cofinal_and_canonExt [Nonempty M] {w ε v v₁ : M} (hw : IsOmegaZ w)
    (hEven : IsEvenOrdZ ε) (hwle : MemZ w ε ∨ w = ε) (hjε : jApp ε = ε)
    (hv : IsVAtZ v ε) (hs₁_ex : ∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) :
    (∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c) ∧
    (∀ X c : M, MemZ X v₁ →
      (MemZ c (jApp X) ↔
        ∃ a b : M, MemZ a v ∧ MemZ b v ∧
          (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
          InFlatFamZ (jApp a) (jApp b) c)) := by
  have hwO : IsOrdZ w := omega_ord hM hw
  obtain ⟨hεO, η, n, h, hηO, hηLim0, hnFin, hh_fun, hh_0, hh_step, hh_n⟩ := hEven
  have hnw : MemZ n w := (finOrd_iff_mem_omega hM hw).mp hnFin
  -- Step 1: Every `k ≤ n` has a unique ordinal value `h(k)`!
  let valOrdF : SFormulaJ :=
    (memJ 0 2 ⊔ eqJ 0 2) ⟹ exJ 20 (incl.onBoundedFormula (isOrdF 20) ⊓ incl.onBoundedFormula (pairIn 1 0 20))
  have hSafeVO : SafeJ valOrdF :=
    bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_exJ (bandJ_inf (bandJ_of_band (band_isOrdF (Or.inl (by omega))))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  let envVO : ℕ → M := Function.update (Function.update (fun _ => n) 1 h) 2 n
  have hvo_r : ∀ k : M, Formula.Realize valOrdF (Function.update envVO 0 k) ↔
      ((MemZ k n ∨ k = n) → ∃ a : M, IsOrdZ a ∧ PairInZ h k a) := fun k => by
    simp only [valOrdF, envVO, Formula.realize_imp, Formula.realize_sup, realize_memJ, realize_eqJ,
      realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
      r_isOrdF (α := 20) _ (Or.inl (by omega)),
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update]
  have hh_ord : ∀ k : M, MemZ k w → (MemZ k n ∨ k = n) → ∃ a : M, IsOrdZ a ∧ PairInZ h k a := by
    intro k hkw hkle
    refine (hvo_r k).mp (omega_indJ hM hw valOrdF 0 (by omega) hSafeVO envVO ?_ ?_ k hkw) hkle
    · intro e he; exact (hvo_r e).mpr fun _ => ⟨η, hηO, hh_0 e he⟩
    · intro k' sk hkw' hsk ih
      refine (hvo_r sk).mpr fun hskle => ?_
      have hk'n : MemZ k' n := by
        rcases hskle with hlt | rfl
        · exact hnFin.1.1 sk hlt k' ((hsk k').mpr (Or.inr rfl))
        · exact (hsk k').mpr (Or.inr rfl)
      obtain ⟨a, haO, hka⟩ := (hvo_r k').mp ih (Or.inl hk'n)
      obtain ⟨b, hb⟩ := exists_succ hM a
      obtain ⟨c, hc⟩ := exists_succ hM b
      exact ⟨c, ord_succ (ord_succ haO hb) hc, hh_step k' sk a b c hk'n hsk hka hb hc⟩
  -- Step 2: `η` cannot be empty (otherwise `h(k) ∈ w` for all `k ≤ n`, contradicting `w ≤ ε`), so `IsLimOrdZ η` and `w ≤ η`!
  have hη_ne : ¬ IsEmpZ η := by
    intro hηEmp
    let finValF : SFormulaJ :=
      (memJ 0 2 ⊔ eqJ 0 2) ⟹ allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ memJ 20 3)
    have hSafeFV : SafeJ finValF :=
      bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_allJ (bandJ_imp
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let envFV : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 1 h) 2 n) 3 w
    have hfv_r : ∀ k : M, Formula.Realize finValF (Function.update envFV 0 k) ↔
        ((MemZ k n ∨ k = n) → ∀ a : M, PairInZ h k a → MemZ a w) := fun k => by
      simp only [finValF, envFV, Formula.realize_imp, Formula.realize_sup, realize_allJ,
        realize_memJ, realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    have hεw : MemZ ε w :=
      (hfv_r n).mp (omega_indJ hM hw finValF 0 (by omega) hSafeFV envFV
        (fun e he => (hfv_r e).mpr fun hle a ha => by
          obtain ⟨e', he', he'w⟩ := hw.1.1
          exact (hh_fun e a η hle ha (hh_0 e he)).symm ▸ (emp_uniq hM hηEmp he').symm ▸ he'w)
        (fun k' sk hkw' hsk ih => (hfv_r sk).mpr fun hskle c hc => by
          have hk'n : MemZ k' n := by
            rcases hskle with hlt | rfl
            · exact hnFin.1.1 sk hlt k' ((hsk k').mpr (Or.inr rfl))
            · exact (hsk k').mpr (Or.inr rfl)
          obtain ⟨a, _, hka⟩ := hh_ord k' hkw' (Or.inl hk'n)
          have haw : MemZ a w := (hfv_r k').mp ih (Or.inl hk'n) a hka
          obtain ⟨b, hb, hbw⟩ := hw.1.2 a haw
          obtain ⟨c', hc', hc'w⟩ := hw.1.2 b hbw
          exact (hh_fun sk c c' hskle hc (hh_step k' sk a b c' hk'n hsk hka hb hc')).symm ▸ hc'w)
        n hnw) (Or.inr rfl) ε hh_n
    rcases hwle with hlt | rfl
    · exact mem_asymm hM hlt hεw
    · exact mem_irrefl hM w hεw
  have hηLim : IsLimOrdZ η := by
    rcases hηLim0 with hEmp | hLim
    · exact absurd hEmp hη_ne
    · refine ⟨hηO, ?_, hLim⟩
      by_contra hno; exact hη_ne fun z hz => hno ⟨z, hz⟩
  have hw_le_η : MemZ w η ∨ w = η := by
    rcases ord_trichotomy hM hwO hηO with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      obtain ⟨k, hkw⟩ : ∃ k : M, MemZ k w ∧ k = η := ⟨η, h3, rfl⟩
      rcases ((finOrd_iff_mem_omega hM hw).mpr h3).2 η (Or.inr rfl) with hemp | ⟨p, hp⟩
      · exact hη_ne hemp
      · obtain ⟨t, ht, htη⟩ := hηLim.2.2 p ((hp p).mpr (Or.inr rfl))
        exact mem_irrefl hM η (succ_uniq hM ht hp ▸ htη)
  -- Step 3: `j` fixes `h(k)` for every `k ≤ n` (backward propagation from `jApp ε = ε`)!
  have hh_fix : ∀ k a : M, MemZ k w → (MemZ k n ∨ k = n) → PairInZ h k a → jApp a = a := by
    intro k₀ a₀ hk₀w hk₀le hk₀a₀
    by_contra hne₀
    let badF : SFormulaJ :=
      ((memJ 0 2 ⊔ eqJ 0 2) ⊓ (memJ 3 0 ⊔ eqJ 3 0)) ⟹
        allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ ∼(Term.equal (jTerm 20) (Term.var 20)))
    have hSafeBad : SafeJ badF :=
      bandJ_imp (bandJ_inf
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_allJ (bandJ_imp
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_not (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))))))
    let envBad : ℕ → M := Function.update (Function.update (Function.update (fun _ => k₀) 1 h) 2 n) 3 k₀
    have hbad_r : ∀ k : M, Formula.Realize badF (Function.update envBad 0 k) ↔
        ((MemZ k n ∨ k = n) → (MemZ k₀ k ∨ k₀ = k) → ∀ a : M, PairInZ h k a → jApp a ≠ a) := fun k => by
      simp only [badF, envBad, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
        realize_allJ, Formula.realize_not, realize_memJ, realize_eqJ, Formula.realize_equal,
        realize_jTerm, Term.realize, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update, and_imp]
    have hbad_n : jApp ε ≠ ε :=
      (hbad_r n).mp (omega_indJ hM hw badF 0 (by omega) hSafeBad envBad
        (fun e he => (hbad_r e).mpr fun hle hk₀e a ha => by
          have hk₀eq : k₀ = e := by
            rcases hk₀e with hlt | rfl; exact absurd hlt (he k₀); rfl
          subst hk₀eq
          exact (hh_fun k₀ a a₀ hle ha hk₀a₀).symm ▸ hne₀)
        (fun k' sk hkw' hsk ih => (hbad_r sk).mpr fun hskle hk₀sk c hc => by
          rcases hk₀sk with hlt | rfl
          · have hk'n : MemZ k' n := by
              rcases hskle with hlt2 | rfl
              · exact hnFin.1.1 sk hlt2 k' ((hsk k').mpr (Or.inr rfl))
              · exact (hsk k').mpr (Or.inr rfl)
            obtain ⟨a, haO, hka⟩ := hh_ord k' hkw' (Or.inl hk'n)
            have hne_a : jApp a ≠ a := (hbad_r k').mp ih (Or.inl hk'n) ((hsk k₀).mp hlt) a hka
            obtain ⟨b, hb⟩ := exists_succ hM a
            obtain ⟨c', hc'⟩ := exists_succ hM b
            have hceq : c = c' := hh_fun sk c c' hskle hc (hh_step k' sk a b c' hk'n hsk hka hb hc')
            subst hceq
            intro hjc
            have hjb : jApp b = b := succ_inj hM ((j_ord hM b).mp (ord_succ haO hb)) (ord_succ haO hb) (hjc ▸ j_succ hM hc') hc'
            exact hne_a (succ_inj hM ((j_ord hM a).mp haO) haO (hjb ▸ j_succ hM hb) hb)
          · exact (hh_fun k₀ c a₀ hskle hc hk₀a₀).symm ▸ hne₀)
        n hnw) (Or.inr rfl) hk₀le ε hh_n
    exact hbad_n hjε
  -- Step 4: Forward `omega_indJ` on `k ∈ w` (`k ≤ n`) proving cofinality at `h(k)` and canonical extension at `h(k) + 1`!
  let cofCanProp (a : M) : Prop :=
    ∀ u u₁ : M, IsVAtZ u a → (∃ s : M, IsSuccZ s a ∧ IsVAtZ u₁ s) →
      (∀ c : M, MemZ c u → ∃ x y : M, MemZ x u ∧ MemZ y u ∧ InFlatFamZ (jApp x) (jApp y) c) ∧
      (∀ X c : M, MemZ X u₁ →
        (MemZ c (jApp X) ↔
          ∃ x y : M, MemZ x u ∧ MemZ y u ∧
            (∀ d : M, InFlatFamZ x y d → MemZ d X) ∧
            InFlatFamZ (jApp x) (jApp y) c))
  let cofF (uVar : ℕ) : SFormulaJ :=
    allJ 30 (memJ 30 uVar ⟹ exJ 31 (exJ 32 (memJ 31 uVar ⊓ memJ 32 uVar ⊓
      exJ 33 (exJ 34 (Term.equal (jTerm 31) (Term.var 33) ⊓ Term.equal (jTerm 32) (Term.var 34) ⊓
        incl.onBoundedFormula (inFlatFamF 33 34 30))))))
  let canF (uVar u1Var : ℕ) : SFormulaJ :=
    allJ 30 (allJ 31 (memJ 30 u1Var ⟹
      (exJ 32 (Term.equal (jTerm 30) (Term.var 32) ⊓ memJ 31 32) ⇔
       exJ 33 (exJ 34 (memJ 33 uVar ⊓ memJ 34 uVar ⊓
         allJ 35 (incl.onBoundedFormula (inFlatFamF 33 34 35) ⟹ memJ 35 30) ⊓
         exJ 36 (exJ 37 (Term.equal (jTerm 33) (Term.var 36) ⊓ Term.equal (jTerm 34) (Term.var 37) ⊓
           incl.onBoundedFormula (inFlatFamF 36 37 31))))))))
  let indF : SFormulaJ :=
    (memJ 0 2 ⊔ eqJ 0 2) ⟹
      allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹
        allJ 21 (allJ 22 (allJ 23
          ((incl.onBoundedFormula (isVAtF 21 20) ⊓ incl.onBoundedFormula (isSucc 22 20) ⊓
            incl.onBoundedFormula (isVAtF 23 22)) ⟹
           (cofF 21 ⊓ canF 21 23)))))
  have hSafeInd : SafeJ indF :=
    bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_imp
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp
          (bandJ_inf (bandJ_inf
            (bandJ_of_band (band_isVAtF (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_of_band (band_isSucc (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_isVAtF (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_inf
            (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
                (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
                  (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
                  (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))))
                  (bandJ_of_band (band_inFlatFamF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))))))
            (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
              (bandJ_iff
                (bandJ_exJ (bandJ_inf (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
                  (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
                (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
                  (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
                  (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
                  (bandJ_allJ (bandJ_imp
                    (bandJ_of_band (band_inFlatFamF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
                    (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
                  (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
                    (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega)))
                    (bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))))
                    (bandJ_of_band (band_inFlatFamF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))))))))))))))
  let envInd : ℕ → M := Function.update (Function.update (fun _ => n) 1 h) 2 n
  have hind_r : ∀ k : M, Formula.Realize indF (Function.update envInd 0 k) ↔
      ((MemZ k n ∨ k = n) → ∀ a : M, PairInZ h k a → cofCanProp a) := fun k => by
    simp only [indF, cofF, canF, cofCanProp, envInd, Formula.realize_imp, Formula.realize_sup,
      Formula.realize_inf, Formula.realize_iff, realize_allJ, realize_exJ, realize_memJ,
      realize_eqJ, Formula.realize_equal, realize_jTerm, Term.realize, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isVAtF (u := 21) (α := 20) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_isSucc (s := 22) (z := 20) _ (by omega) (by omega),
      r_isVAtF (u := 23) (α := 22) _ (Or.inl (by omega)) (Or.inl (by omega)),
      r_inFlatFamF (a := 33) (b := 34) (c := 30) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_inFlatFamF (a := 33) (b := 34) (c := 35) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_inFlatFamF (a := 36) (b := 37) (c := 31) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    simp [Function.update, and_imp, and_assoc]
    refine imp_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => ?_
    constructor
    · intro H u u₁ hu s hs hu₁; exact H u s u₁ hu hs hu₁
    · intro H u s u₁ hu hs hu₁; exact H u u₁ hu s hs hu₁
  -- Also note `w ≤ h(k)` for all `k ≤ n` (`η ≤ h(k)` by simple `omega_indJ`!).
  have hh_ge_η : ∀ k a : M, MemZ k w → (MemZ k n ∨ k = n) → PairInZ h k a → (MemZ w a ∨ w = a) := by
    let geF : SFormulaJ :=
      (memJ 0 2 ⊔ eqJ 0 2) ⟹ allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ (memJ 3 20 ⊔ eqJ 3 20))
    have hSafeGE : SafeJ geF :=
      bandJ_imp (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_allJ (bandJ_imp
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    let envGE : ℕ → M := Function.update (Function.update (Function.update (fun _ => w) 1 h) 2 n) 3 w
    have hge_r : ∀ k : M, Formula.Realize geF (Function.update envGE 0 k) ↔
        ((MemZ k n ∨ k = n) → ∀ a : M, PairInZ h k a → (MemZ w a ∨ w = a)) := fun k => by
      simp only [geF, envGE, Formula.realize_imp, Formula.realize_sup, realize_allJ, realize_memJ,
        realize_eqJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    intro k a hkw hkle hka
    refine (hge_r k).mp (omega_indJ hM hw geF 0 (by omega) hSafeGE envGE ?_ ?_ k hkw) hkle a hka
    · intro e he
      exact (hge_r e).mpr fun hle a' ha' => (hh_fun e a' η hle ha' (hh_0 e he)).symm ▸ hw_le_η
    · intro k' sk hkw' hsk ih
      refine (hge_r sk).mpr fun hskle c hc => ?_
      have hk'n : MemZ k' n := by
        rcases hskle with hlt | rfl
        · exact hnFin.1.1 sk hlt k' ((hsk k').mpr (Or.inr rfl))
        · exact (hsk k').mpr (Or.inr rfl)
      obtain ⟨a', ha'O, hka'⟩ := hh_ord k' hkw' (Or.inl hk'n)
      have hwa' : MemZ w a' ∨ w = a' := (hge_r k').mp ih (Or.inl hk'n) a' hka'
      obtain ⟨b, hb⟩ := exists_succ hM a'
      obtain ⟨c', hc'⟩ := exists_succ hM b
      have hceq : c = c' := hh_fun sk c c' hskle hc (hh_step k' sk a' b c' hk'n hsk hka' hb hc')
      subst hceq
      have hwb : MemZ w b := (hb w).mpr hwa'
      exact Or.inl ((hc' w).mpr (Or.inl hwb))
  have hind_all := omega_indJ hM hw indF 0 (by omega) hSafeInd envInd
    (fun e he => (hind_r e).mpr fun hle a ha u u₁ hu ⟨s, hs, hu₁⟩ => by
      have haeq : a = η := hh_fun e a η hle ha (hh_0 e he)
      subst a
      have hjη : jApp η = η := hh_fix e η (by obtain ⟨e', he', he'w⟩ := hw.1.1; exact emp_uniq hM he he' ▸ he'w) hle ha
      have hcof := cofinal_limit hM hw hηLim hw_le_η hjη hu
      exact ⟨hcof, canonExt_of_cofinal hM hηLim.1 hjη hu hs hu₁ hcof⟩)
    (fun k' sk hkw' hsk ih => (hind_r sk).mpr fun hskle c hc u u₁ hu ⟨s, hs, hu₁⟩ => by
      have hk'n : MemZ k' n := by
        rcases hskle with hlt | rfl
        · exact hnFin.1.1 sk hlt k' ((hsk k').mpr (Or.inr rfl))
        · exact (hsk k').mpr (Or.inr rfl)
      obtain ⟨a, haO, hka⟩ := hh_ord k' hkw' (Or.inl hk'n)
      obtain ⟨b, hb⟩ := exists_succ hM a
      obtain ⟨c', hc'⟩ := exists_succ hM b
      have hceq : c = c' := hh_fun sk c c' hskle hc (hh_step k' sk a b c' hk'n hsk hka hb hc')
      subst hceq
      have hja : jApp a = a := hh_fix k' a hkw' (Or.inl hk'n) hka
      have hwa : MemZ w a ∨ w = a := hh_ge_η k' a hkw' (Or.inl hk'n) hka
      obtain ⟨va, hva⟩ := vat_ex hM haO
      obtain ⟨vb, hvb⟩ := vat_ex hM (ord_succ haO hb)
      have hcan_a := ((hind_r k').mp ih (Or.inl hk'n) a hka va vb hva ⟨b, hb, hvb⟩).2
      have hcof_c := cofinal_step2_of_canonExt hM hw haO hwa hja hva hb hvb hc' hu hcan_a
      have hjc : jApp c = c := hh_fix sk c (by obtain ⟨s', hs', hs'w⟩ := hw.1.2 k' hkw'; exact succ_uniq hM hsk hs' ▸ hs'w) hskle hc
      exact ⟨hcof_c, canonExt_of_cofinal hM (ord_succ (ord_succ haO hb) hc') hjc hu hs hu₁ hcof_c⟩)
    n hnw
  exact (hind_r n).mp hind_all (Or.inr rfl) ε hh_n v v₁ hv hs₁_ex

private lemma evenOrd_succ2 {w ε s₁ s₂ : M} (hw : IsOmegaZ w) (hEven : IsEvenOrdZ ε)
    (hs₁ : IsSuccZ s₁ ε) (hs₂ : IsSuccZ s₂ s₁) : IsEvenOrdZ s₂ := by
  obtain ⟨hεO, η, n, h, hηO, hηLim0, hnFin, hh_fun, hh_0, hh_step, hh_n⟩ := hEven
  have hnw : MemZ n w := (finOrd_iff_mem_omega hM hw).mp hnFin
  obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
  have hsnFin : IsFinOrdZ sn := (finOrd_iff_mem_omega hM hw).mpr hsnw
  -- Restrict `h` to `k ∈ sn` (i.e. `k ≤ n`) before adjoining `⟨sn, s₂⟩` to avoid any junk at `sn`!
  let keepF : SFormulaJ := exJ 20 (exJ 21 (memJ 20 1 ⊓ incl.onBoundedFormula (isPair 0 20 21)))
  have hSafeK : SafeJ keepF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨h₀, hh₀⟩ := ax_sepJ hM keepF 0 (by omega) hSafeK h (Function.update (fun _ => sn) 1 sn)
  have hh₀_p : ∀ k a : M, PairInZ h₀ k a ↔ MemZ k sn ∧ PairInZ h k a := fun k a => by
    constructor
    · rintro ⟨p, hp, hph₀⟩
      obtain ⟨hph, hkf⟩ := (hh₀ p).mp hph₀
      simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hkf
      obtain ⟨k', a', hk'sn, hp'⟩ := hkf
      simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hk'sn hp'
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
      exact ⟨hk'sn, p, hp, hph⟩
    · rintro ⟨hksn, p, hp, hph⟩
      refine ⟨p, hp, (hh₀ p).mpr ⟨hph, ?_⟩⟩
      simp only [keepF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      exact ⟨k, a, by simpa using hksn, by simpa using hp⟩
  obtain ⟨psn, hpsn⟩ := exists_kpair hM sn s₂
  obtain ⟨spsn, hspsn⟩ := exists_sing hM psn
  obtain ⟨h', hh'⟩ := exists_bunion hM h₀ spsn
  have hh'_p : ∀ k a : M, PairInZ h' k a ↔ (MemZ k sn ∧ PairInZ h k a) ∨ (k = sn ∧ a = s₂) := fun k a => by
    constructor
    · rintro ⟨p, hp, hph'⟩
      rcases (hh' p).mp hph' with h1 | h2
      · exact Or.inl ((hh₀_p k a).mp ⟨p, hp, h1⟩)
      · rw [(hspsn p).mp h2] at hp; exact Or.inr (kpair_inj hM hp hpsn)
    · rintro (⟨hksn, hka⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨p, hp, hph₀⟩ := (hh₀_p k a).mpr ⟨hksn, hka⟩
        exact ⟨p, hp, (hh' p).mpr (Or.inl hph₀)⟩
      · exact ⟨psn, hpsn, (hh' psn).mpr (Or.inr ((hspsn psn).mpr rfl))⟩
  refine ⟨ord_succ (ord_succ hεO hs₁) hs₂, η, sn, h', hηO, hηLim0, hsnFin, ?_, ?_, ?_,
    (hh'_p sn s₂).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro k a₁ a₂ _ h1 h2
    rcases (hh'_p k a₁).mp h1 with ⟨hksn, h1'⟩ | ⟨rfl, rfl⟩
    · rcases (hh'_p k a₂).mp h2 with ⟨_, h2'⟩ | ⟨rfl, _⟩
      · exact hh_fun k a₁ a₂ ((hsn k).mp hksn) h1' h2'
      · exact absurd hksn (mem_irrefl hM k)
    · rcases (hh'_p k a₂).mp h2 with ⟨hksn, _⟩ | ⟨_, rfl⟩
      · exact absurd hksn (mem_irrefl hM k)
      · rfl
  · intro e he
    have hesn : MemZ e sn := by
      rcases ord_trichotomy hM (ord_emp he) hsnFin.1 with hlt | rfl | hgt
      · exact hlt
      · exact absurd ((hsn n).mpr (Or.inr rfl)) (he n)
      · exact absurd hgt (he sn)
    exact (hh'_p e η).mpr (Or.inl ⟨hesn, hh_0 e he⟩)
  · intro k sk a b c hksn hsk hka hb hc
    have hkle : MemZ k n ∨ k = n := (hsn k).mp hksn
    have hka' : PairInZ h k a := by
      rcases (hh'_p k a).mp hka with ⟨_, h1⟩ | ⟨rfl, _⟩
      · exact h1
      · exact absurd hksn (mem_irrefl hM k)
    rcases hkle with hkn | rfl
    · have hsksn : MemZ sk sn := by
        rcases ord_succ_le_of_lt hM (ord_mem hnFin.1 hkn) hnFin.1 hsk hkn with hlt | rfl
        · exact (hsn sk).mpr (Or.inl hlt)
        · exact (hsn sk).mpr (Or.inr rfl)
      exact (hh'_p sk c).mpr (Or.inl ⟨hsksn, hh_step k sk a b c hkn hsk hka' hb hc⟩)
    · have haeq : a = ε := hh_fun k a ε (Or.inr rfl) hka' hh_n
      have hbeq : b = s₁ := succ_uniq hM (haeq ▸ hb) hs₁
      have hceq : c = s₂ := succ_uniq hM (hbeq ▸ hc) hs₂
      exact (hh'_p sk c).mpr (Or.inr ⟨succ_uniq hM hsk hsn, hceq⟩)

private lemma j_theta {t X : M} (ht : IsThetaZ t X) : IsThetaZ (jApp t) (jApp X) := by
  let v : ℕ → M := Function.update (fun _ => X) 0 t
  have h := (ax_elem hM (isThetaF 0 1) v).mp
    ((r_isThetaF (M := M) v (t := 0) (X := 1) (Or.inl (by omega)) (Or.inl (by omega))).mpr (by simpa [v] using ht))
  have h' := (r_isThetaF (M := M) (jApp ∘ v) (t := 0) (X := 1) (Or.inl (by omega)) (Or.inl (by omega))).mp h
  simpa [v, Function.comp] using h'

private lemma theta_uniq {t₁ t₂ X : M} (h1 : IsThetaZ t₁ X) (h2 : IsThetaZ t₂ X) : t₁ = t₂ := by
  rcases ord_trichotomy hM h1.1 h2.1 with hlt | heq | hgt
  · exact absurd (h2.2.2 t₁ hlt) h1.2.1
  · exact heq
  · exact absurd (h1.2.2 t₂ hgt) h2.2.1

private lemma ord_partSurj_lt_theta {α t X : M} (hα : IsOrdZ α) (ht : IsThetaZ t X)
    (hsurj : ∃ q : M, IsPartSurjZ q X α) : MemZ α t := by
  rcases ord_trichotomy hM hα ht.1 with hlt | rfl | hgt
  · exact hlt
  · exact absurd hsurj ht.2.1
  · obtain ⟨q, hq⟩ := hsurj
    exact absurd ⟨q, hq.1, fun ξ hξt => hq.2 ξ (hα.1 t hgt ξ hξt)⟩ ht.2.1

/-- Main proof of Camp 3e-1: Goldberg-Schlutzenberg Theorem 3.10 + Goldberg Corollaries 3.11-3.12,
Theorem 3.13, Lemma 4.4, and Theorem 4.2 in pure `ZF(j)`. -/
private lemma reinhardt_even_odd_periodicity_proof [Nonempty M] :
    ∀ ε v v₁ : M,
      IsEvenOrdZ ε →
      (∃ w : M, IsOmegaZ w ∧ (MemZ w ε ∨ w = ε)) →
      jApp ε = ε →
      IsVAtZ v ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      (∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c) ∧
      (∀ X c : M, MemZ X v₁ →
        (MemZ c (jApp X) ↔
          ∃ a b : M, MemZ a v ∧ MemZ b v ∧
            (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
            InFlatFamZ (jApp a) (jApp b) c)) ∧
      (∀ κ₀ s₁ s₂ v₂ θ₂ θ₃ : M,
        IsCritPointJ κ₀ → MemZ κ₀ ε →
        IsSuccZ s₁ ε → IsSuccZ s₂ s₁ → IsVAtZ v₂ s₂ →
        IsThetaZ θ₂ v₁ → IsThetaZ θ₃ v₂ →
        (∀ δ ν : M, MemZ δ θ₃ → MemZ ν (jApp δ) →
          ∃ α β g : M, MemZ α θ₂ ∧ MemZ β (jApp α) ∧ IsFunZ g α δ ∧ PairInZ (jApp g) β ν) ∧
        (∃ R τ : M,
          (∀ δ : M, MemZ δ R ↔ MemZ θ₂ δ ∧ MemZ δ θ₃ ∧ IsRegularCardZ δ) ∧
          MemZ τ κ₀ ∧ InjectsZ R τ)) := by
  intro ε v v₁ hEven ⟨w, hw, hwle⟩ hjε hv hs₁_ex
  have hwO : IsOrdZ w := omega_ord hM hw
  have hεO : IsOrdZ ε := hEven.1
  obtain ⟨hcof, hcan⟩ := even_cofinal_and_canonExt hM hw hEven hwle hjε hv hs₁_ex
  refine ⟨hcof, hcan, fun κ₀ s₁ s₂ v₂ θ₂ θ₃ hcrit hκ₀ε hs₁ hs₂ hv₂ hθ₂ hθ₃ => ?_⟩
  obtain ⟨s₁', hs₁', hv₁'⟩ := hs₁_ex
  have hs₁eq : s₁' = s₁ := succ_uniq hM hs₁' hs₁
  have hv₁ : IsVAtZ v₁ s₁ := hs₁eq ▸ hv₁'
  have hs₁O : IsOrdZ s₁ := ord_succ hεO hs₁
  have hs₂O : IsOrdZ s₂ := ord_succ hs₁O hs₂
  have hjs₁ : jApp s₁ = s₁ := succ_uniq hM (hjε ▸ j_succ hM hs₁) hs₁
  have hjs₂ : jApp s₂ = s₂ := succ_uniq hM (hjs₁ ▸ j_succ hM hs₂) hs₂
  have hjv₁ : jApp v₁ = v₁ := vat_uniq hM (hjs₁ ▸ (j_vat hM v₁ s₁).mp hv₁) hv₁
  have hjv₂ : jApp v₂ = v₂ := vat_uniq hM (hjs₂ ▸ (j_vat hM v₂ s₂).mp hv₂) hv₂
  have hjθ₂ : jApp θ₂ = θ₂ := theta_uniq hM (hjv₁ ▸ j_theta hM hθ₂) hθ₂
  have hjθ₃ : jApp θ₃ = θ₃ := theta_uniq hM (hjv₂ ▸ j_theta hM hθ₃) hθ₃
  have hEven2 : IsEvenOrdZ s₂ := evenOrd_succ2 hM hw hEven hs₁ hs₂
  have hw_lt_s₂ : MemZ w s₂ := (hs₂ w).mpr (Or.inl ((hs₁ w).mpr hwle))
  obtain ⟨s₃, hs₃⟩ := exists_succ hM s₂
  obtain ⟨v₃, hv₃⟩ := vat_ex hM (ord_succ hs₂O hs₃)
  have hcof2 := (even_cofinal_and_canonExt hM hw hEven2 (Or.inl hw_lt_s₂) hjs₂ hv₂ ⟨s₃, hs₃, hv₃⟩).1
  -- Part 3a: Goldberg Lemma 4.4 at `ε + 2`!
  have hLemma44 : ∀ δ ν : M, MemZ δ θ₃ → MemZ ν (jApp δ) →
      ∃ α β g : M, MemZ α θ₂ ∧ MemZ β (jApp α) ∧ IsFunZ g α δ ∧ PairInZ (jApp g) β ν := by
    intro δ ν hδθ₃ hνjδ
    have hδO : IsOrdZ δ := ord_mem hθ₃.1 hδθ₃
    obtain ⟨q, hq⟩ := hθ₃.2.2 δ hδθ₃
    -- Push `IsPartSurjZ q v₂ δ` across `j`: `IsPartSurjZ (jApp q) v₂ (jApp δ)`.
    have hjq : IsPartSurjZ (jApp q) v₂ (jApp δ) := by
      let vq : ℕ → M := Function.update (Function.update (fun _ => δ) 0 q) 1 v₂
      have h1 := (ax_elem hM (isPartSurjF 0 1 2) vq).mp
        ((r_isPartSurjF (M := M) vq (q := 0) (X := 1) (β := 2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).mpr
          (by simpa [vq] using hq))
      have h2 := (r_isPartSurjF (M := M) (jApp ∘ vq) (q := 0) (X := 1) (β := 2)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).mp h1
      simpa [vq, Function.comp, hjv₂] using h2
    obtain ⟨a, hav₂, hqaν⟩ := hjq.2 ν hνjδ
    obtain ⟨A, B, hAv₂, hBv₂, x, hxjB, hsec_a⟩ := hcof2 a hav₂
    -- Separate `D = {ξ ∈ δ | ∃ u ∈ B, ∃ c, IsFlatSecZ A u c ∧ PairInZ q c ξ}`!
    let dElemF (xiVar bVar aVar qVar : ℕ) : SFormula :=
      ex 20 (ex 21 (mem 20 bVar ⊓ isFlatSecF aVar 20 21 ⊓ pairIn qVar 21 xiVar))
    have hBandDE : Band 500 (dElemF 0 1 2 3) :=
      band_ex (band_ex (band_inf (band_inf
        (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (band_isFlatSecF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    have hr_DE : ∀ env' : ℕ → M, Formula.Realize (dElemF 0 1 2 3) env' ↔
        ∃ u c : M, MemZ u (env' 1) ∧ IsFlatSecZ (env' 2) u c ∧ PairInZ (env' 3) c (env' 0) := fun env' => by
      simp only [dElemF, realize_ex, Formula.realize_inf, realize_mem,
        r_isFlatSecF (a := 2) (x := 20) (s := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 3) (a := 21) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        Function.update_self,
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 20), Function.update_of_ne (by omega : (0 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 20), Function.update_of_ne (by omega : (1 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 20), Function.update_of_ne (by omega : (2 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 20), Function.update_of_ne (by omega : (3 : ℕ) ≠ 21),
        Function.update_of_ne (by omega : (20 : ℕ) ≠ 21), and_assoc]
    let envD : ℕ → M := Function.update (Function.update (Function.update (fun _ => q) 1 B) 2 A) 3 q
    obtain ⟨D, hD⟩ := ax_sepJ hM (incl.onBoundedFormula (dElemF 0 1 2 3)) 0 (by omega)
      (bandJ_of_band hBandDE) δ envD
    have hD_m : ∀ ξ : M, MemZ ξ D ↔ MemZ ξ δ ∧ ∃ u c : M, MemZ u B ∧ IsFlatSecZ A u c ∧ PairInZ q c ξ := fun ξ => by
      rw [hD ξ]; refine and_congr_right fun _ => ?_; rw [realize_onBoundedFormula_formula, hr_DE]; simp [envD, Function.update]
    -- Push `D`'s definition across `j` to see `MemZ ν (jApp D)`!
    have hνjD : MemZ ν (jApp D) := by
      let dDefF : SFormula := all 0 (mem 0 4 ⇔ (mem 0 5 ⊓ dElemF 0 1 2 3))
      let v0 : ℕ → M := Function.update (Function.update envD 4 D) 5 δ
      have h1 : Formula.Realize dDefF v0 := by
        simp only [dDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_DE]
        intro ξ
        have hξ := hD_m ξ
        simp only [v0, envD, Function.update_self,
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 5), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 4), Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
          Function.update_of_ne (by omega : (3 : ℕ) ≠ 5), Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
          Function.update_of_ne (by omega : (4 : ℕ) ≠ 5), Function.update_of_ne (by omega : (5 : ℕ) ≠ 0)]
        simpa [Function.update] using hξ
      have h2 := (ax_elem hM dDefF v0).mp h1
      simp only [dDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_DE] at h2
      have hν := h2 ν
      simp only [v0, envD, Function.comp, Function.update_self,
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 5), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 4), Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 5), Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (4 : ℕ) ≠ 5), Function.update_of_ne (by omega : (5 : ℕ) ≠ 0)] at hν
      simp only [Function.update] at hν
      exact hν.mpr ⟨hνjδ, x, a, hxjB, hsec_a, hqaν⟩
    -- Collapse `(D, ≤)` via `pwo_rank_collapse` to `(α, r)` and invert `r` to `g : α ≃ D ⊆ δ`!
    obtain ⟨DD, hDD⟩ := exists_cart hM D D
    let leF : SFormulaJ := exJ 20 (exJ 21
      (incl.onBoundedFormula (isPair 0 20 21) ⊓ (memJ 20 21 ⊔ eqJ 20 21)))
    have hSafeLe : SafeJ leF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    obtain ⟨Ele, hEle⟩ := ax_sepJ hM leF 0 (by omega) hSafeLe DD (fun _ => D)
    have hEle_p : ∀ u₁ u₂ : M, MemZ u₁ D → MemZ u₂ D → (PairInZ Ele u₁ u₂ ↔ MemZ u₁ u₂ ∨ u₁ = u₂) :=
      fun u₁ u₂ h1 h2 => by
        constructor
        · rintro ⟨p, hp, hpE⟩
          have hp' := ((hEle p).mp hpE).2
          simp only [leF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hp'
          obtain ⟨a', b', hpa', hab'⟩ := hp'
          simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
            Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpa' hab'
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa'
          exact hab'
        · intro huv
          obtain ⟨p, hp⟩ := exists_kpair hM u₁ u₂
          refine ⟨p, hp, (hEle p).mpr ⟨(hDD p).mpr ⟨u₁, u₂, h1, h2, hp⟩, ?_⟩⟩
          simp only [leF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
          exact ⟨u₁, u₂, by simpa using hp, by simpa using huv⟩
    have hD_sub_δ : SubZ D δ := fun ξ hξ => ((hD_m ξ).mp hξ).1
    have hpwo : IsPWO D Ele := by
      refine ⟨fun u₁ u₂ h1 h2 => ?_, fun u₁ u₂ u₃ h1 h2 h3 h12 h23 => ?_, fun X hXD hXne => ?_⟩
      · rcases ord_trichotomy hM (ord_mem hδO (hD_sub_δ u₁ h1)) (ord_mem hδO (hD_sub_δ u₂ h2)) with hlt | heq | hgt
        · exact Or.inl ((hEle_p u₁ u₂ h1 h2).mpr (Or.inl hlt))
        · exact Or.inl ((hEle_p u₁ u₂ h1 h2).mpr (Or.inr heq))
        · exact Or.inr ((hEle_p u₂ u₁ h2 h1).mpr (Or.inl hgt))
      · refine (hEle_p u₁ u₃ h1 h3).mpr ?_
        rcases (hEle_p u₁ u₂ h1 h2).mp h12 with ha' | rfl
        · rcases (hEle_p u₂ u₃ h2 h3).mp h23 with hb' | rfl
          · exact Or.inl ((ord_mem hδO (hD_sub_δ u₃ h3)).1 u₂ hb' u₁ ha')
          · exact Or.inl ha'
        · exact (hEle_p u₁ u₃ h1 h3).mp h23
      · obtain ⟨m, hmX, hmin⟩ := ax_found hM X hXne
        refine ⟨m, hmX, fun y hyX ⟨hym, hnmy⟩ => ?_⟩
        rcases (hEle_p y m (hXD y hyX) (hXD m hmX)).mp hym with hlt | rfl
        · exact hmin y ⟨hlt, hyX⟩
        · exact hnmy ((hEle_p y y (hXD y hyX) (hXD y hyX)).mpr (Or.inr rfl))
    obtain ⟨α, r, hαO, hr_fun, hr_surj, hr_le, _⟩ := pwo_rank_collapse hM hpwo
    have hr_inj : ∀ u₁ u₂ ξ : M, MemZ u₁ D → MemZ u₂ D → PairInZ r u₁ ξ → PairInZ r u₂ ξ → u₁ = u₂ := by
      intro u₁ u₂ ξ h1 h2 hr1 hr2
      have h12 := (hEle_p u₁ u₂ h1 h2).mp ((hr_le u₁ u₂ ξ ξ h1 h2 hr1 hr2).mpr (Or.inr rfl))
      have h21 := (hEle_p u₂ u₁ h2 h1).mp ((hr_le u₂ u₁ ξ ξ h2 h1 hr2 hr1).mpr (Or.inr rfl))
      rcases h12 with hlt | rfl
      · rcases h21 with hgt | hEq
        · exact absurd hgt (fun h => mem_asymm hM hlt h)
        · exact hEq.symm
      · rfl
    -- Build `g : α → δ` (`PairInZ g β ξ ↔ β ∈ α ∧ ξ ∈ D ∧ PairInZ r ξ β`).
    let invF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
    have hStepInv : StepSafeJ invF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    let envInv : ℕ → M := Function.update (Function.update (fun _ => r) 2 D) 3 r
    obtain ⟨g, _, hgp⟩ := ax_graphJ hM invF hStepInv α envInv (fun β hβα => by
      obtain ⟨ξ, hξD, hrξ⟩ := hr_surj β hβα
      refine ⟨ξ, ?_, fun ξ' hξ' => hr_inj ξ' ξ β ?_ hξD ?_ hrξ⟩
      · simp only [invF, envInv, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update]; exact ⟨hξD, hrξ⟩
      · simp only [invF, envInv, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hξ'
        simp [Function.update] at hξ'; exact hξ'.1
      · simp only [invF, envInv, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hξ'
        simp [Function.update] at hξ'; exact hξ'.2)
    have hg_iff : ∀ β ξ : M, PairInZ g β ξ ↔ MemZ β α ∧ MemZ ξ D ∧ PairInZ r ξ β := fun β ξ => by
      rw [hgp β ξ]
      simp only [invF, envInv, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    have hg_fun : IsFunZ g α δ :=
      ⟨fun β hβα => let ⟨ξ, hξD, hrξ⟩ := hr_surj β hβα; ⟨ξ, hD_sub_δ ξ hξD, (hg_iff β ξ).mpr ⟨hβα, hξD, hrξ⟩⟩,
       fun β ξ₁ ξ₂ _ h1 h2 =>
         hr_inj ξ₁ ξ₂ β ((hg_iff β ξ₁).mp h1).2.1 ((hg_iff β ξ₂).mp h2).2.1
           ((hg_iff β ξ₁).mp h1).2.2 ((hg_iff β ξ₂).mp h2).2.2⟩
    -- Prove `MemZ α θ₂` by building a partial surjection `q' : v₁ ⇀ α` (via `B ⊆ v₁`)!
    have hB_sub_v₁ : SubZ B v₁ := (vat_step hM hs₁O hs₂ hv₁ hv₂ B).mp hBv₂
    obtain ⟨v₁α, hv₁α⟩ := exists_cart hM v₁ α
    let q'F : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓
      memJ 20 1 ⊓ exJ 22 (exJ 23 (incl.onBoundedFormula (isFlatSecF 2 20 22) ⊓
        incl.onBoundedFormula (pairIn 3 22 23) ⊓ memJ 23 4 ⊓ incl.onBoundedFormula (pairIn 5 23 21)))))
    have hSafeQ' : SafeJ q'F :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_of_band (band_isFlatSecF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))
    let envQ' : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (fun _ => r) 1 B) 2 A) 3 q) 4 D) 5 r
    obtain ⟨q', hq'⟩ := ax_sepJ hM q'F 0 (by omega) hSafeQ' v₁α envQ'
    have hq'_pair : ∀ u β : M, PairInZ q' u β ↔
        MemZ u v₁ ∧ MemZ β α ∧ MemZ u B ∧ ∃ c ξ : M, IsFlatSecZ A u c ∧ PairInZ q c ξ ∧ MemZ ξ D ∧ PairInZ r ξ β := by
      intro u β
      have hq'F_r : ∀ pr : M, Formula.Realize q'F (Function.update envQ' 0 pr) ↔
          ∃ u' β' : M, IsPairZ pr u' β' ∧ MemZ u' B ∧
            ∃ c ξ : M, IsFlatSecZ A u' c ∧ PairInZ q c ξ ∧ MemZ ξ D ∧ PairInZ r ξ β' := fun pr => by
        simp only [q'F, envQ', realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
          r_isFlatSecF (a := 2) (x := 20) (s := 22) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          r_pairIn (f := 3) (a := 22) (b := 23) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 5) (a := 23) (b := 21) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update, and_assoc]
      constructor
      · rintro ⟨pr, hpr, hprq⟩
        obtain ⟨hprC, hprF⟩ := (hq' pr).mp hprq
        obtain ⟨u₁, β₁, hu₁, hβ₁, hpr₁⟩ := (hv₁α pr).mp hprC
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr₁
        obtain ⟨u₂, β₂, hpr₂, rest⟩ := (hq'F_r pr).mp hprF
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr₂
        exact ⟨hu₁, hβ₁, rest⟩
      · rintro ⟨hu, hβ, rest⟩
        obtain ⟨pr, hpr⟩ := exists_kpair hM u β
        exact ⟨pr, hpr, (hq' pr).mpr ⟨(hv₁α pr).mpr ⟨u, β, hu, hβ, hpr⟩, (hq'F_r pr).mpr ⟨u, β, hpr, rest⟩⟩⟩
    have hq'_ps : IsPartSurjZ q' v₁ α := by
      refine ⟨fun u β₁ β₂ _ h1 h2 => ?_, fun β hβα => ?_⟩
      · obtain ⟨_, _, _, c₁, ξ₁, hsec1, hq1, hξ1D, hr1⟩ := (hq'_pair u β₁).mp h1
        obtain ⟨_, _, _, c₂, ξ₂, hsec2, hq2, _, hr2⟩ := (hq'_pair u β₂).mp h2
        have hceq : c₁ = c₂ := ax_ext hM c₁ c₂ fun y => (hsec1 y).trans (hsec2 y).symm
        subst hceq
        have hc₁v₂ : MemZ c₁ v₂ := by
          obtain ⟨s', hs', hs'v₂⟩ := flatSec_ex_mem_vat hM hw hs₂O (Or.inl hw_lt_s₂) hv₂ hAv₂ u
          exact (ax_ext hM c₁ s' fun y => (hsec1 y).trans (hs' y).symm) ▸ hs'v₂
        have hξeq : ξ₁ = ξ₂ := hq.1 c₁ ξ₁ ξ₂ hc₁v₂ hq1 hq2
        subst hξeq
        exact hr_fun.2 ξ₁ β₁ β₂ hξ1D hr1 hr2
      · obtain ⟨ξ, hξD, hrξ⟩ := hr_surj β hβα
        obtain ⟨_, u, c, huB, hsec, hqc⟩ := (hD_m ξ).mp hξD
        exact ⟨u, hB_sub_v₁ u huB, (hq'_pair u β).mpr ⟨hB_sub_v₁ u huB, hβα, huB, c, ξ, hsec, hqc, hξD, hrξ⟩⟩
    have hαθ₂ : MemZ α θ₂ := ord_partSurj_lt_theta hM hαO hθ₂ ⟨q', hq'_ps⟩
    -- Push `∀ ξ ∈ D, ∃ β ∈ α, PairInZ g β ξ` across `j` to get `β ∈ jApp α` with `PairInZ (jApp g) β ν`!
    let surjDF : SFormula := all 10 (mem 10 0 ⟹ ex 11 (mem 11 1 ⊓ pairIn 2 11 10))
    let vS : ℕ → M := Function.update (Function.update (fun _ => g) 0 D) 1 α
    have hsurjD_r : ∀ env' : ℕ → M, Formula.Realize surjDF env' ↔
        ∀ ξ : M, MemZ ξ (env' 0) → ∃ β : M, MemZ β (env' 1) ∧ PairInZ (env' 2) β ξ := fun env' => by
      simp only [surjDF, realize_all, Formula.realize_imp, realize_ex, Formula.realize_inf, realize_mem,
        r_pairIn (f := 2) (a := 11) (b := 10) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), Function.update_of_ne (by omega : (1 : ℕ) ≠ 11),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 10), Function.update_of_ne (by omega : (2 : ℕ) ≠ 11),
        Function.update_of_ne (by omega : (10 : ℕ) ≠ 11)]
    have hsurjD : ∀ ξ : M, MemZ ξ D → ∃ β : M, MemZ β α ∧ PairInZ g β ξ := fun ξ hξD => by
      obtain ⟨β, hβα, hrξ⟩ := hr_fun.1 ξ hξD
      exact ⟨β, hβα, (hg_iff β ξ).mpr ⟨hβα, hξD, hrξ⟩⟩
    have hj_surjD := (hsurjD_r (jApp ∘ vS)).mp ((ax_elem hM surjDF vS).mp ((hsurjD_r vS).mpr (by simpa [vS] using hsurjD)))
    simp only [vS, Function.comp, Function.update] at hj_surjD
    obtain ⟨β, hβjα, hgjβν⟩ := hj_surjD ν hνjD
    exact ⟨α, β, g, hαθ₂, hβjα, hg_fun, hgjβν⟩
  -- Part 3b: Goldberg Theorem 4.2 (`R = {δ ∈ (θ₂, θ₃) | IsRegularCardZ δ}` injects into some `τ ∈ κ₀`)!
  have hreg_iff : ∀ δ : M, IsRegularCardZ δ ↔
      IsCardZ δ ∧ SubZ w δ ∧ ∀ α : M, MemZ α δ → HasCfGtZ δ α := fun δ => by
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · rintro ⟨w', hw', hsub⟩
      exact (ax_ext hM w' w fun n => ⟨fun h => hw'.2 w hw.1 n h, fun h => hw.2 w' hw'.1 n h⟩) ▸ hsub
    · intro hsub; exact ⟨w, hw, hsub⟩
  let rF : SFormulaJ := memJ 1 0 ⊓ incl.onBoundedFormula (isRegCardWithWF 0 2)
  have hSafeR : SafeJ rF :=
    bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_isRegCardWithWF (Or.inl (by omega)) (Or.inl (by omega))))
  let envR : ℕ → M := Function.update (Function.update (fun _ => w) 1 θ₂) 2 w
  obtain ⟨R, hR0⟩ := ax_sepJ hM rF 0 (by omega) hSafeR θ₃ envR
  have hR_m : ∀ δ : M, MemZ δ R ↔ MemZ θ₂ δ ∧ MemZ δ θ₃ ∧ IsRegularCardZ δ := fun δ => by
    rw [hR0 δ, hreg_iff δ]
    simp only [rF, envR, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isRegCardWithWF (κ := 0) (w := 2) _ (Or.inl (by omega)) (Or.inl (by omega))]
    simp [Function.update]
    tauto
  have hjR : jApp R = R := by
    let rDefF : SFormula := all 0 (mem 0 3 ⇔ (mem 0 4 ⊓ mem 1 0 ⊓ isRegCardWithWF 0 2))
    let v0 : ℕ → M := Function.update (Function.update envR 3 R) 4 θ₃
    have h1 : Formula.Realize rDefF v0 := by
      simp only [rDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
        r_isRegCardWithWF (κ := 0) (w := 2) _ (Or.inl (by omega)) (Or.inl (by omega))]
      intro δ
      have hδ := hR0 δ
      simp only [rF, envR, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isRegCardWithWF (κ := 0) (w := 2) _ (Or.inl (by omega)) (Or.inl (by omega))] at hδ
      simp only [v0, envR, Function.update] at hδ ⊢
      simpa [and_assoc] using hδ
    have h2 := (ax_elem hM rDefF v0).mp h1
    simp only [rDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem,
      r_isRegCardWithWF (κ := 0) (w := 2) _ (Or.inl (by omega)) (Or.inl (by omega))] at h2
    refine ax_ext hM (jApp R) R fun δ => ?_
    have hδ := h2 δ
    simp only [v0, envR, Function.comp, Function.update_self,
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
      hjθ₂, hjθ₃, j_omega hM hw] at hδ
    rw [hδ, hR_m δ, hreg_iff δ]; tauto
  -- Collapse `(R, ≤)` via `pwo_rank_collapse` to `(τ, rR)`!
  obtain ⟨RR, hRR⟩ := exists_cart hM R R
  let leRF : SFormulaJ := exJ 20 (exJ 21
    (incl.onBoundedFormula (isPair 0 20 21) ⊓ (memJ 20 21 ⊔ eqJ 20 21)))
  have hSafeLeR : SafeJ leRF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨ER, hER⟩ := ax_sepJ hM leRF 0 (by omega) hSafeLeR RR (fun _ => R)
  have hER_p : ∀ u₁ u₂ : M, MemZ u₁ R → MemZ u₂ R → (PairInZ ER u₁ u₂ ↔ MemZ u₁ u₂ ∨ u₁ = u₂) :=
    fun u₁ u₂ h1 h2 => by
      constructor
      · rintro ⟨p, hp, hpE⟩
        have hp' := ((hER p).mp hpE).2
        simp only [leRF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hp'
        obtain ⟨a', b', hpa', hab'⟩ := hp'
        simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpa' hab'
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa'
        exact hab'
      · intro huv
        obtain ⟨p, hp⟩ := exists_kpair hM u₁ u₂
        refine ⟨p, hp, (hER p).mpr ⟨(hRR p).mpr ⟨u₁, u₂, h1, h2, hp⟩, ?_⟩⟩
        simp only [leRF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        exact ⟨u₁, u₂, by simpa using hp, by simpa using huv⟩
  have hR_sub_θ₃ : SubZ R θ₃ := fun δ hδ => ((hR_m δ).mp hδ).2.1
  have hpwoR : IsPWO R ER := by
    refine ⟨fun u₁ u₂ h1 h2 => ?_, fun u₁ u₂ u₃ h1 h2 h3 h12 h23 => ?_, fun X hXR hXne => ?_⟩
    · rcases ord_trichotomy hM (ord_mem hθ₃.1 (hR_sub_θ₃ u₁ h1)) (ord_mem hθ₃.1 (hR_sub_θ₃ u₂ h2)) with hlt | heq | hgt
      · exact Or.inl ((hER_p u₁ u₂ h1 h2).mpr (Or.inl hlt))
      · exact Or.inl ((hER_p u₁ u₂ h1 h2).mpr (Or.inr heq))
      · exact Or.inr ((hER_p u₂ u₁ h2 h1).mpr (Or.inl hgt))
    · refine (hER_p u₁ u₃ h1 h3).mpr ?_
      rcases (hER_p u₁ u₂ h1 h2).mp h12 with ha' | rfl
      · rcases (hER_p u₂ u₃ h2 h3).mp h23 with hb' | rfl
        · exact Or.inl ((ord_mem hθ₃.1 (hR_sub_θ₃ u₃ h3)).1 u₂ hb' u₁ ha')
        · exact Or.inl ha'
      · exact (hER_p u₁ u₃ h1 h3).mp h23
    · obtain ⟨m, hmX, hmin⟩ := ax_found hM X hXne
      refine ⟨m, hmX, fun y hyX ⟨hym, hnmy⟩ => ?_⟩
      rcases (hER_p y m (hXR y hyX) (hXR m hmX)).mp hym with hlt | rfl
      · exact hmin y ⟨hlt, hyX⟩
      · exact hnmy ((hER_p y y (hXR y hyX) (hXR y hyX)).mpr (Or.inr rfl))
  obtain ⟨τ, rR, hτO, hrR_fun, hrR_surj, hrR_le, hrR_lt⟩ := pwo_rank_collapse hM hpwoR
  have hrR_inj : ∀ u₁ u₂ ξ : M, MemZ u₁ R → MemZ u₂ R → PairInZ rR u₁ ξ → PairInZ rR u₂ ξ → u₁ = u₂ := by
    intro u₁ u₂ ξ h1 h2 hr1 hr2
    have h12 := (hER_p u₁ u₂ h1 h2).mp ((hrR_le u₁ u₂ ξ ξ h1 h2 hr1 hr2).mpr (Or.inr rfl))
    have h21 := (hER_p u₂ u₁ h2 h1).mp ((hrR_le u₂ u₁ ξ ξ h2 h1 hr2 hr1).mpr (Or.inr rfl))
    rcases h12 with hlt | rfl
    · rcases h21 with hgt | hEq
      · exact absurd hgt (fun h => mem_asymm hM hlt h)
      · exact hEq.symm
    · rfl
  -- Show `jApp ER = ER`, hence `IsRankFunZ (jApp rR) ER R (jApp τ)` and `jApp τ = τ`!
  have hjER : jApp ER = ER := by
    let erDefF : SFormula := all 0 (mem 0 1 ⇔ ex 20 (ex 21
      (mem 20 2 ⊓ mem 21 2 ⊓ isPair 0 20 21 ⊓ (mem 20 21 ⊔ eq 20 21))))
    have her_r : ∀ env' : ℕ → M, Formula.Realize erDefF env' ↔
        ∀ p : M, MemZ p (env' 1) ↔ ∃ u₁ u₂ : M, MemZ u₁ (env' 2) ∧ MemZ u₂ (env' 2) ∧
          IsPairZ p u₁ u₂ ∧ (MemZ u₁ u₂ ∨ u₁ = u₂) := fun env' => by
      simp only [erDefF, realize_all, Formula.realize_iff, realize_ex, Formula.realize_inf,
        Formula.realize_sup, realize_mem, realize_eq,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (1 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 20),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21),
        and_assoc]
    have hER_char : ∀ p : M, MemZ p ER ↔ ∃ u₁ u₂ : M, MemZ u₁ R ∧ MemZ u₂ R ∧ IsPairZ p u₁ u₂ ∧ (MemZ u₁ u₂ ∨ u₁ = u₂) := by
      intro p; rw [hER p, hRR p]
      constructor
      · rintro ⟨⟨u₁, u₂, h1, h2, hp⟩, hpF⟩
        simp only [leRF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hpF
        obtain ⟨a', b', hpa', hab'⟩ := hpF
        simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpa' hab'
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa'
        exact ⟨u₁, u₂, h1, h2, hp, hab'⟩
      · rintro ⟨u₁, u₂, h1, h2, hp, huv⟩
        refine ⟨⟨u₁, u₂, h1, h2, hp⟩, ?_⟩
        simp only [leRF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        exact ⟨u₁, u₂, by simpa using hp, by simpa using huv⟩
    let v0 : ℕ → M := Function.update (Function.update (fun _ => R) 1 ER) 2 R
    have h := (her_r (jApp ∘ v0)).mp ((ax_elem hM erDefF v0).mp ((her_r v0).mpr (by simpa [v0] using hER_char)))
    exact ax_ext hM (jApp ER) ER fun p => by simpa [v0, Function.comp, hjR, hER_char p] using h p
  have hrR_rk : IsRankFunZ rR ER R τ :=
    ⟨hτO, fun u hu _ => hrR_fun.1 u hu, fun u ξ₁ ξ₂ hu _ h1 h2 => hrR_fun.2 u ξ₁ ξ₂ hu h1 h2,
     fun ξ hξ => let ⟨u, hu, hru⟩ := hrR_surj ξ hξ; ⟨u, hu, (hER_p u u hu hu).mpr (Or.inr rfl), hru⟩,
     fun u₁ u₂ ξ₁ ξ₂ h1 _ h2 _ hr1 hr2 => hrR_le u₁ u₂ ξ₁ ξ₂ h1 h2 hr1 hr2⟩
  have hjrR_rk : IsRankFunZ (jApp rR) ER R (jApp τ) := by
    let v0 : ℕ → M := Function.update (Function.update (Function.update (fun _ => τ) 0 rR) 1 ER) 2 R
    have h1 := (ax_elem hM (isRankFunF 0 1 2 3) v0).mp
      ((r_isRankFunF (M := M) v0 (r := 0) (E := 1) (X := 2) (α := 3) (by omega) (by omega) (by omega) (by omega)).mpr
        (by simpa [v0] using hrR_rk))
    have h2 := (r_isRankFunF (M := M) (jApp ∘ v0) (r := 0) (E := 1) (X := 2) (α := 3)
      (by omega) (by omega) (by omega) (by omega)).mp h1
    simpa [v0, Function.comp, hjER, hjR] using h2
  have ⟨hjτ, hjrR_eq⟩ := rankFun_uniq hM hjrR_rk hrR_rk
  -- Prove `MemZ τ κ₀`!
  have hτ_lt_κ₀ : MemZ τ κ₀ := by
    rcases ord_trichotomy hM hτO hcrit.1 with hlt | heq | hgt
    · exact hlt
    · exact absurd (heq ▸ hjτ) hcrit.2.1
    · exfalso
      obtain ⟨δ, hδR, hrδ⟩ := hrR_surj κ₀ hgt
      obtain ⟨hθ₂δ, hδθ₃, hδReg⟩ := (hR_m δ).mp hδR
      have hδO : IsOrdZ δ := hδReg.1.1
      have hjδR : MemZ (jApp δ) R := hjR ▸ (j_mem hM δ R).mp hδR
      have hjδReg : IsRegularCardZ (jApp δ) := ((hR_m (jApp δ)).mp hjδR).2.2
      have hκ₀_lt_jκ₀ : MemZ κ₀ (jApp κ₀) := by
        rcases j_ord_le hM hcrit.1 with h1 | h2
        · exact h1
        · exact absurd h2.symm hcrit.2.1
      have hr_jδ_jκ₀ : PairInZ (jApp rR) (jApp δ) (jApp κ₀) := (j_pairIn hM rR δ κ₀).mp hrδ
      have hr_jδ_in_rR : PairInZ rR (jApp δ) (jApp κ₀) := by
        obtain ⟨ξ', _, hξ'⟩ := hrR_fun.1 (jApp δ) hjδR
        have heq := hjrR_eq (jApp δ) (jApp κ₀) ξ' hjδR ((hER_p _ _ hjδR hjδR).mpr (Or.inr rfl)) hr_jδ_jκ₀ hξ'
        exact heq ▸ hξ'
      have hδ_lt_jδ : MemZ δ (jApp δ) := by
        obtain ⟨h1, h2⟩ := (hrR_lt δ (jApp δ) κ₀ (jApp κ₀) hδR hjδR hrδ hr_jδ_in_rR).mpr hκ₀_lt_jκ₀
        rcases (hER_p δ (jApp δ) hδR hjδR).mp h1 with hlt' | heq
        · exact hlt'
        · exact absurd (heq ▸ (hER_p δ δ hδR hδR).mpr (Or.inr rfl)) h2
      -- Build `σ = ⋃ {j(ξ) | ξ ∈ δ}` and show `MemZ σ (jApp δ)` by `HasCfGtZ (jApp δ) δ`!
      let jValF : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
      have hStepJV : StepSafeJ jValF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
      obtain ⟨jImg, hjImg⟩ := ax_repl_exactJ hM jValF hStepJV δ (fun _ => δ) (fun ξ _ =>
        ⟨jApp ξ, by simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
            Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)],
         fun y hy => by
           simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
             Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hy
           exact hy.symm⟩)
      have hjImg_m : ∀ y : M, MemZ y jImg ↔ ∃ ξ : M, MemZ ξ δ ∧ y = jApp ξ := fun y => by
        rw [hjImg y]
        refine exists_congr fun ξ => and_congr_right fun _ => ?_
        simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), eq_comm]
      obtain ⟨jMap, _, hjMap⟩ := ax_graphJ hM jValF hStepJV δ (fun _ => δ) (fun ξ _ =>
        ⟨jApp ξ, by simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
            Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)],
         fun y hy => by
           simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
             Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hy
           exact hy.symm⟩)
      have hjMap_p : ∀ ξ y : M, PairInZ jMap ξ y ↔ MemZ ξ δ ∧ y = jApp ξ := fun ξ y => by
        rw [hjMap ξ y]
        refine and_congr_right fun _ => ?_
        simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), eq_comm]
      have hjMap_fun : IsFunZ jMap δ (jApp δ) :=
        ⟨fun ξ hξδ => ⟨jApp ξ, (j_mem hM ξ δ).mp hξδ, (hjMap_p ξ (jApp ξ)).mpr ⟨hξδ, rfl⟩⟩,
         fun ξ y₁ y₂ _ h1 h2 => ((hjMap_p ξ y₁).mp h1).2.trans ((hjMap_p ξ y₂).mp h2).2.symm⟩
      obtain ⟨γ, hγjδ, hγbd⟩ := hjδReg.2.2 δ hδ_lt_jδ jMap hjMap_fun
      obtain ⟨σ, hσ⟩ := ax_union hM jImg
      have hσO : IsOrdZ σ := ord_union (fun y hy => by
        obtain ⟨ξ, hξδ, rfl⟩ := (hjImg_m y).mp hy; exact ord_mem hjδReg.1.1 ((j_mem hM ξ δ).mp hξδ)) hσ
      have hσ_sub_γ : SubZ σ γ := by
        intro z hzσ
        obtain ⟨y, hyI, hzy⟩ := (hσ z).mp hzσ
        obtain ⟨ξ, hξδ, rfl⟩ := (hjImg_m y).mp hyI
        exact (ord_mem hjδReg.1.1 hγjδ).1 (jApp ξ) (hγbd ξ (jApp ξ) hξδ ((hjMap_p ξ (jApp ξ)).mpr ⟨hξδ, rfl⟩)) z hzy
      have hσ_lt_jδ : MemZ σ (jApp δ) := by
        rcases ord_le_of_sub hM hσO (ord_mem hjδReg.1.1 hγjδ) hσ_sub_γ with hlt' | rfl
        · exact hjδReg.1.1.1 γ hγjδ σ hlt'
        · exact hγjδ
      -- Apply Lemma 4.4 to `δ ∈ θ₃` and `σ ∈ j(δ)`!
      obtain ⟨α, β, g, hαθ₂, hβjα, hgfun, hgjβσ⟩ := hLemma44 δ σ hδθ₃ hσ_lt_jδ
      have hαδ : MemZ α δ := hδO.1 θ₂ hθ₂δ α hαθ₂
      obtain ⟨ρ, hρδ, hρbd⟩ := hδReg.2.2 α hαδ g hgfun
      -- Push `∀ ξ y, MemZ ξ α → PairInZ g ξ y → MemZ y ρ` across `j`!
      let bdF : SFormula := all 10 (all 11 ((mem 10 0 ⊓ pairIn 1 10 11) ⟹ mem 11 2))
      have hbd_r : ∀ env' : ℕ → M, Formula.Realize bdF env' ↔
          ∀ ξ y : M, MemZ ξ (env' 0) → PairInZ (env' 1) ξ y → MemZ y (env' 2) := fun env' => by
        simp only [bdF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
          r_pairIn (f := 1) (a := 10) (b := 11) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 11), Function.update_of_ne (by omega : (1 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 11), Function.update_of_ne (by omega : (2 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (2 : ℕ) ≠ 11), Function.update_of_ne (by omega : (10 : ℕ) ≠ 11),
          and_imp]
      let vB : ℕ → M := Function.update (Function.update (fun _ => ρ) 0 α) 1 g
      have hjbd := (hbd_r (jApp ∘ vB)).mp ((ax_elem hM bdF vB).mp ((hbd_r vB).mpr (by simpa [vB] using hρbd)))
      simp only [vB, Function.comp, Function.update] at hjbd
      have hσ_lt_jρ : MemZ σ (jApp ρ) := hjbd β σ hβjα hgjβσ
      -- Yet `succ ρ ∈ δ` (since `δ` is an infinite regular cardinal!), so `j(ρ) ∈ j(succ ρ) ∈ jImg`, giving `j(ρ) ∈ σ`!
      have hsρδ : ∃ sρ : M, IsSuccZ sρ ρ ∧ MemZ sρ δ := by
        obtain ⟨sρ, hsρ⟩ := exists_succ hM ρ
        rcases ord_succ_le_of_lt hM (ord_mem hδO hρδ) hδO hsρ hρδ with hlt' | hEq
        · exact ⟨sρ, hsρ, hlt'⟩
        · exfalso
          -- `δ = succ ρ` contradicts `HasCfGtZ δ e_1` (or `HasCfGtZ δ w` via constant function `ρ`!)
          have hw_lt_δ : MemZ w δ := by
            rcases ord_le_of_sub hM hwO hδO ((hreg_iff δ).mp hδReg).2.1 with hlt' | rfl
            · exact hlt'
            · -- `δ = w` contradicts `MemZ θ₂ δ` since `w ∈ θ₂` (as `w ⊆ v₁`)!
              have hw_lt_θ₂ : MemZ w θ₂ := by
                have hw_sub_v₁ : SubZ w v₁ := fun n hnw =>
                  ord_sub_vat hM hv₁ n ((hs₁ n).mpr (Or.inl (by
                    rcases hwle with h1 | rfl; exact hεO.1 w h1 n hnw; exact hnw)))
                let idF : SFormulaJ := eqJ 1 0
                have hStepId : StepSafeJ idF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
                obtain ⟨qid, _, hqp⟩ := ax_graphJ hM idF hStepId w (fun _ => w) (fun n _ =>
                  ⟨n, by simp [idF, realize_eqJ], fun y hy => by simpa [idF, realize_eqJ] using hy⟩)
                have hq_iff : ∀ a b : M, PairInZ qid a b ↔ MemZ a w ∧ b = a := fun a b => by
                  rw [hqp a b]; simp [idF, realize_eqJ]
                exact ord_partSurj_lt_theta hM hwO hθ₂ ⟨qid,
                  fun x y₁ y₂ _ h1 h2 => ((hq_iff x y₁).mp h1).2.trans ((hq_iff x y₂).mp h2).2.symm,
                  fun n hnw => ⟨n, hw_sub_v₁ n hnw, (hq_iff n n).mpr ⟨hnw, rfl⟩⟩⟩
              exact absurd (hδO.1 θ₂ hθ₂δ w hw_lt_θ₂) (mem_irrefl hM w)
          let constF : SFormulaJ := eqJ 1 2
          have hStepC : StepSafeJ constF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
          obtain ⟨gc, _, hgcp⟩ := ax_graphJ hM constF hStepC w (Function.update (fun _ => ρ) 2 ρ) (fun _ _ =>
            ⟨ρ, by simp [constF, realize_eqJ], fun y hy => by simpa [constF, realize_eqJ] using hy⟩)
          have hgc_iff : ∀ n y : M, PairInZ gc n y ↔ MemZ n w ∧ y = ρ := fun n y => by
            rw [hgcp n y]; simp [constF, realize_eqJ]
          obtain ⟨t, htδ, htbd⟩ := hδReg.2.2 w hw_lt_δ gc
            ⟨fun n hnw => ⟨ρ, hρδ, (hgc_iff n ρ).mpr ⟨hnw, rfl⟩⟩,
             fun n y₁ y₂ _ h1 h2 => ((hgc_iff n y₁).mp h1).2.trans ((hgc_iff n y₂).mp h2).2.symm⟩
          obtain ⟨e0, _, he0w⟩ := hw.1.1
          have hρt : MemZ ρ t := htbd e0 ρ he0w ((hgc_iff e0 ρ).mpr ⟨he0w, rfl⟩)
          rcases (hsρ t).mp (hEq ▸ htδ) with hlt' | rfl
          · exact mem_asymm hM hρt hlt'
          · exact mem_irrefl hM t hρt
      obtain ⟨sρ, hsρ, hsρδ⟩ := hsρδ
      have hjρ_lt_σ : MemZ (jApp ρ) σ :=
        (hσ (jApp ρ)).mpr ⟨jApp sρ, (hjImg_m (jApp sρ)).mpr ⟨sρ, hsρδ, rfl⟩,
          (j_mem hM ρ sρ).mp ((hsρ ρ).mpr (Or.inr rfl))⟩
      exact mem_asymm hM hσ_lt_jρ hjρ_lt_σ
  exact ⟨hLemma44, R, τ, hR_m, hτ_lt_κ₀, rR, hrR_fun, hrR_inj⟩

end Semantics

end GoldbergPeriodicityProof

theorem solution {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ ε v v₁ : M,
      IsEvenOrdZ ε →
      (∃ w : M, IsOmegaZ w ∧ (MemZ w ε ∨ w = ε)) →
      jApp ε = ε →
      IsVAtZ v ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      (∀ c : M, MemZ c v → ∃ a b : M, MemZ a v ∧ MemZ b v ∧ InFlatFamZ (jApp a) (jApp b) c) ∧
      (∀ X c : M, MemZ X v₁ →
        (MemZ c (jApp X) ↔
          ∃ a b : M, MemZ a v ∧ MemZ b v ∧
            (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧
            InFlatFamZ (jApp a) (jApp b) c)) ∧
      (∀ κ₀ s₁ s₂ v₂ θ₂ θ₃ : M,
        IsCritPointJ κ₀ → MemZ κ₀ ε →
        IsSuccZ s₁ ε → IsSuccZ s₂ s₁ → IsVAtZ v₂ s₂ →
        IsThetaZ θ₂ v₁ → IsThetaZ θ₃ v₂ →
        (∀ δ ν : M, MemZ δ θ₃ → MemZ ν (jApp δ) →
          ∃ α β g : M, MemZ α θ₂ ∧ MemZ β (jApp α) ∧ IsFunZ g α δ ∧ PairInZ (jApp g) β ν) ∧
        (∃ R τ : M,
          (∀ δ : M, MemZ δ R ↔ MemZ θ₂ δ ∧ MemZ δ θ₃ ∧ IsRegularCardZ δ) ∧
          MemZ τ κ₀ ∧ InjectsZ R τ)) :=
  GoldbergPeriodicityProof.reinhardt_even_odd_periodicity_proof hM
