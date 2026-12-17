-- Prove2me | solution 1 for KunenZF.reinhardt_no_surjection_seq_even
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-12-17T07:32:07.15173+00:00
-- url     : https://prove2.me/submissions/5ee45f55-e3b1-4f2b-9067-34c2e3ba419a

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical
import Definitions.hex_72.hex_9b.Def_KunenZF_periodicity
import Theorems.hex_4d.hex_62.Thm_KunenZF_reinhardt_critical_seq_measurable
import Theorems.hex_9f.hex_02.Thm_KunenZF_reinhardt_even_odd_periodicity

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language ContinuumHypothesis ContinuumHypothesis.SFormula
open KunenZF KunenZF.SFormulaJ

namespace GoldbergBarrierProof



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

/-! #### Lindenbaum-number helpers -/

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

end Semantics

/-! ### Part 5: Pure `{∈}` formulas for Camp 3e-2 (Goldberg Theorem 3.32) -/

noncomputable section BarrierFormulas

/-- `i = {⌈a, b⌉ | a ∈ v ∧ ⟨a, b⟩ ∈ k}` (bound vars `2182..2184`). -/
def isFlatRestrF (i k v : ℕ) : SFormula :=
  all 2182 (mem 2182 i ⇔ ex 2183 (ex 2184 (mem 2183 v ⊓ pairIn k 2183 2184 ⊓ isFlatPairF 2182 2183 2184)))

/-- `k : v₁ → v₁` maps `v` into `v` and satisfies the canonical extension formula `(k ↾ v)^+` on `v₁`
(bound vars `2190..2199`). -/
def isCanonExtFunF (k v v1 : ℕ) : SFormula :=
  isFunF k v1 v1 ⊓
  all 2190 (all 2191 ((mem 2190 v ⊓ pairIn k 2190 2191) ⟹ mem 2191 v)) ⊓
  all 2192 (all 2193 (all 2194
    ((mem 2192 v1 ⊓ pairIn k 2192 2193) ⟹
      (mem 2194 2193 ⇔
        ex 2195 (ex 2196 (ex 2197 (ex 2198
          (mem 2195 v ⊓ mem 2196 v ⊓ pairIn k 2195 2197 ⊓ pairIn k 2196 2198 ⊓
           all 2199 (inFlatFamF 2195 2196 2199 ⟹ mem 2199 2192) ⊓
           inFlatFamF 2197 2198 2194))))))))

/-- `f` is strictly `∈`-increasing on `A` (bound vars `2200..2203`). -/
def isStrictIncF (f A : ℕ) : SFormula :=
  all 2200 (all 2201 (all 2202 (all 2203
    ((mem 2200 A ⊓ mem 2201 A ⊓ mem 2200 2201 ⊓ pairIn f 2200 2202 ⊓ pairIn f 2201 2203) ⟹
      mem 2202 2203))))

/-- `ℓ` is `ω`-continuous on `θ` for strictly increasing `s : w → θ` (bound vars `2204..2215`). -/
def isOmegaContF (l w th : ℕ) : SFormula :=
  all 2204 (all 2205 (all 2206
    ((isFunF 2204 w th ⊓ isStrictIncF 2204 w ⊓
      all 2207 (mem 2207 2205 ⇔ ex 2208 (ex 2209 (mem 2208 w ⊓ pairIn 2204 2208 2209 ⊓ mem 2207 2209))) ⊓
      all 2210 (mem 2210 2206 ⇔ ex 2211 (ex 2212 (ex 2213 (mem 2211 w ⊓ pairIn 2204 2211 2212 ⊓ pairIn l 2212 2213 ⊓ mem 2210 2213)))) ⊓
      mem 2205 th) ⟹ pairIn l 2205 2206)))

/-- Fixed-point surjection equation connecting `(k, ℓ)` and `F₀` (bound vars `2216..2221`). -/
def isFixPtEqF (k l v1 th F0 : ℕ) : SFormula :=
  all 2216 ((mem 2216 th ⊓ pairIn l 2216 2216) ⟹
    all 2217 (mem 2217 th ⟹
      (ex 2218 (mem 2218 2216 ⊓ pairIn l 2218 2217) ⇔
       ex 2219 (ex 2220 (ex 2221 (mem 2219 v1 ⊓ pairIn k 2219 2220 ⊓ pairIn F0 2216 2221 ⊓ pairIn 2221 2220 2217))))))

/-- Good pair `(k, ℓ)` for `(w, v, v₁, θ, F₀)`. -/
def isGoodPairF (k l w v v1 th F0 : ℕ) : SFormula :=
  isCanonExtFunF k v v1 ⊓ isFunF l th th ⊓ isStrictIncF l th ⊓ isOmegaContF l w th ⊓ isFixPtEqF k l v1 th F0

/-- `z` lies in the range of `ℓ` for some good pair `(k, ℓ)` with flat restriction `i` on `v` (bound vars `2222..2224`). -/
def inRanIF (i z w v v1 th F0 : ℕ) : SFormula :=
  ex 2222 (ex 2223 (isGoodPairF 2222 2223 w v v1 th F0 ⊓ isFlatRestrF i 2222 v ⊓
    ex 2224 (mem 2224 th ⊓ pairIn 2223 2224 z)))

/-- `m ∈ θ` is the least element of `A_i` strictly above `γ` (bound var `2225`). -/
def nextOfF (gam i m w v v1 th F0 : ℕ) : SFormula :=
  mem m th ⊓ mem gam m ⊓ inRanIF i m w v v1 th F0 ⊓
  all 2225 ((mem 2225 th ⊓ mem gam 2225 ⊓ inRanIF i 2225 w v v1 th F0) ⟹ (mem m 2225 ⊔ eq m 2225))

/-- `β ∈ θ` strictly bounds `γ` and all `nextOf(γ, i)` for `i ∈ E₁` (bound vars `2226..2227`). -/
def isNextBdF (gam beta E1 w v v1 th F0 : ℕ) : SFormula :=
  mem beta th ⊓ mem gam beta ⊓
  all 2226 (all 2227 ((mem 2226 E1 ⊓ nextOfF gam 2226 2227 w v v1 th F0) ⟹ mem 2227 beta))

/-- `β ∈ θ` is the least such bound (bound var `2228`). -/
def isLeastNextBdF (gam beta E1 w v v1 th F0 : ℕ) : SFormula :=
  isNextBdF gam beta E1 w v v1 th F0 ⊓
  all 2228 (isNextBdF gam 2228 E1 w v v1 th F0 ⟹ (mem beta 2228 ⊔ eq beta 2228))

private lemma band_isFlatRestrF {B i k v : ℕ}
    (hi : BandVar B i) (hk : BandVar B k) (hv : BandVar B v) : Band B (isFlatRestrF i k v) :=
  band_all (band_iff (band_mem (Or.inr (by omega)) hi)
    (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hv)
      (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega))))
      (band_isFlatPairF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isCanonExtFunF {B k v v1 : ℕ}
    (hk : BandVar B k) (hv : BandVar B v) (hv1 : BandVar B v1) : Band B (isCanonExtFunF k v v1) :=
  band_inf (band_inf (band_isFunF hk hv1 hv1)
    (band_all (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) hv)
      (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega))))
      (band_mem (Or.inr (by omega)) hv)))))
    (band_all (band_all (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) hv1)
      (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega))))
      (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
        (band_ex (band_ex (band_ex (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf
          (band_mem (Or.inr (by omega)) hv)
          (band_mem (Or.inr (by omega)) hv))
          (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega))))
          (band_all (band_imp (band_inFlatFamF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))
            (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))
          (band_inFlatFamF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))))

private lemma band_isStrictIncF {B f A : ℕ} (hf : BandVar B f) (hA : BandVar B A) :
    Band B (isStrictIncF f A) :=
  band_all (band_all (band_all (band_all (band_imp (band_inf (band_inf (band_inf (band_inf
    (band_mem (Or.inr (by omega)) hA) (band_mem (Or.inr (by omega)) hA))
    (band_mem (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
    (band_pairIn hf (Or.inr (by omega)) (Or.inr (by omega))))
    (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))

private lemma band_isOmegaContF {B l w th : ℕ}
    (hl : BandVar B l) (hw : BandVar B w) (hth : BandVar B th) : Band B (isOmegaContF l w th) :=
  band_all (band_all (band_all (band_imp (band_inf (band_inf (band_inf (band_inf
    (band_isFunF (Or.inr (by omega)) hw hth)
    (band_isStrictIncF (Or.inr (by omega)) hw))
    (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
      (band_ex (band_ex (band_inf (band_inf (band_mem (Or.inr (by omega)) hw)
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_mem (Or.inr (by omega)) (Or.inr (by omega)))))))))
    (band_all (band_iff (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
      (band_ex (band_ex (band_ex (band_inf (band_inf (band_inf (band_mem (Or.inr (by omega)) hw)
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))))
        (band_pairIn hl (Or.inr (by omega)) (Or.inr (by omega))))
        (band_mem (Or.inr (by omega)) (Or.inr (by omega))))))))))
    (band_mem (Or.inr (by omega)) hth))
    (band_pairIn hl (Or.inr (by omega)) (Or.inr (by omega))))))

private lemma band_isFixPtEqF {B k l v1 th F0 : ℕ}
    (hk : BandVar B k) (hl : BandVar B l) (hv1 : BandVar B v1) (hth : BandVar B th) (hF0 : BandVar B F0) :
    Band B (isFixPtEqF k l v1 th F0) :=
  band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) hth)
    (band_pairIn hl (Or.inr (by omega)) (Or.inr (by omega))))
    (band_all (band_imp (band_mem (Or.inr (by omega)) hth)
      (band_iff
        (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inr (by omega)))
          (band_pairIn hl (Or.inr (by omega)) (Or.inr (by omega)))))
        (band_ex (band_ex (band_ex (band_inf (band_inf (band_inf
          (band_mem (Or.inr (by omega)) hv1)
          (band_pairIn hk (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn hF0 (Or.inr (by omega)) (Or.inr (by omega))))
          (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)))))))))))

private lemma band_isGoodPairF {B k l w v v1 th F0 : ℕ}
    (hk : BandVar B k) (hl : BandVar B l) (hw : BandVar B w) (hv : BandVar B v)
    (hv1 : BandVar B v1) (hth : BandVar B th) (hF0 : BandVar B F0) :
    Band B (isGoodPairF k l w v v1 th F0) :=
  band_inf (band_inf (band_inf (band_inf
    (band_isCanonExtFunF hk hv hv1) (band_isFunF hl hth hth))
    (band_isStrictIncF hl hth)) (band_isOmegaContF hl hw hth))
    (band_isFixPtEqF hk hl hv1 hth hF0)

private lemma band_inRanIF {B i z w v v1 th F0 : ℕ}
    (hi : BandVar B i) (hz : BandVar B z) (hw : BandVar B w) (hv : BandVar B v)
    (hv1 : BandVar B v1) (hth : BandVar B th) (hF0 : BandVar B F0) :
    Band B (inRanIF i z w v v1 th F0) :=
  band_ex (band_ex (band_inf (band_inf
    (band_isGoodPairF (Or.inr (by omega)) (Or.inr (by omega)) hw hv hv1 hth hF0)
    (band_isFlatRestrF hi (Or.inr (by omega)) hv))
    (band_ex (band_inf (band_mem (Or.inr (by omega)) hth)
      (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) hz)))))

private lemma band_nextOfF {B gam i m w v v1 th F0 : ℕ}
    (hgam : BandVar B gam) (hi : BandVar B i) (hm : BandVar B m) (hw : BandVar B w)
    (hv : BandVar B v) (hv1 : BandVar B v1) (hth : BandVar B th) (hF0 : BandVar B F0) :
    Band B (nextOfF gam i m w v v1 th F0) :=
  band_inf (band_inf (band_inf (band_mem hm hth) (band_mem hgam hm))
    (band_inRanIF hi hm hw hv hv1 hth hF0))
    (band_all (band_imp (band_inf (band_inf (band_mem (Or.inr (by omega)) hth)
      (band_mem hgam (Or.inr (by omega)))) (band_inRanIF hi (Or.inr (by omega)) hw hv hv1 hth hF0))
      (band_sup (band_mem hm (Or.inr (by omega))) (band_eq hm (Or.inr (by omega))))))

private lemma band_isNextBdF {B gam beta E1 w v v1 th F0 : ℕ}
    (hgam : BandVar B gam) (hbeta : BandVar B beta) (hE1 : BandVar B E1) (hw : BandVar B w)
    (hv : BandVar B v) (hv1 : BandVar B v1) (hth : BandVar B th) (hF0 : BandVar B F0) :
    Band B (isNextBdF gam beta E1 w v v1 th F0) :=
  band_inf (band_inf (band_mem hbeta hth) (band_mem hgam hbeta))
    (band_all (band_all (band_imp (band_inf (band_mem (Or.inr (by omega)) hE1)
      (band_nextOfF hgam (Or.inr (by omega)) (Or.inr (by omega)) hw hv hv1 hth hF0))
      (band_mem (Or.inr (by omega)) hbeta))))

private lemma band_isLeastNextBdF {B gam beta E1 w v v1 th F0 : ℕ}
    (hgam : BandVar B gam) (hbeta : BandVar B beta) (hE1 : BandVar B E1) (hw : BandVar B w)
    (hv : BandVar B v) (hv1 : BandVar B v1) (hth : BandVar B th) (hF0 : BandVar B F0) :
    Band B (isLeastNextBdF gam beta E1 w v v1 th F0) :=
  band_inf (band_isNextBdF hgam hbeta hE1 hw hv hv1 hth hF0)
    (band_all (band_imp (band_isNextBdF hgam (Or.inr (by omega)) hE1 hw hv hv1 hth hF0)
      (band_sup (band_mem hbeta (Or.inr (by omega))) (band_eq hbeta (Or.inr (by omega))))))

end BarrierFormulas

section BarrierSemantics

variable {M : Type u} [setLangJ.Structure M]

local instance setLangReductBarrier : setLang.Structure M := incl.reduct M

private def IsFlatRestrZ (i k v : M) : Prop :=
  ∀ p : M, MemZ p i ↔ ∃ a b : M, MemZ a v ∧ PairInZ k a b ∧ IsFlatPairZ p a b

private def IsCanonExtFunZ (k v v₁ : M) : Prop :=
  IsFunZ k v₁ v₁ ∧
  (∀ a b : M, MemZ a v → PairInZ k a b → MemZ b v) ∧
  (∀ X Y c : M, MemZ X v₁ → PairInZ k X Y →
    (MemZ c Y ↔
      ∃ a b a' b' : M, MemZ a v ∧ MemZ b v ∧ PairInZ k a a' ∧ PairInZ k b b' ∧
        (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧ InFlatFamZ a' b' c))

private def IsStrictIncZ (f A : M) : Prop :=
  ∀ α β α' β' : M, MemZ α A → MemZ β A → MemZ α β → PairInZ f α α' → PairInZ f β β' → MemZ α' β'

private def IsOmegaContZ (l w θ : M) : Prop :=
  ∀ s μ ν : M,
    IsFunZ s w θ → IsStrictIncZ s w →
    (∀ z : M, MemZ z μ ↔ ∃ n y : M, MemZ n w ∧ PairInZ s n y ∧ MemZ z y) →
    (∀ z : M, MemZ z ν ↔ ∃ n y y' : M, MemZ n w ∧ PairInZ s n y ∧ PairInZ l y y' ∧ MemZ z y') →
    MemZ μ θ → PairInZ l μ ν

private def IsFixPtEqZ (k l v₁ θ F₀ : M) : Prop :=
  ∀ α : M, MemZ α θ → PairInZ l α α → ∀ ζ : M, MemZ ζ θ →
    ((∃ ξ : M, MemZ ξ α ∧ PairInZ l ξ ζ) ↔
     (∃ x y g : M, MemZ x v₁ ∧ PairInZ k x y ∧ PairInZ F₀ α g ∧ PairInZ g y ζ))

private def IsGoodPairZ (k l w v v₁ θ F₀ : M) : Prop :=
  IsCanonExtFunZ k v v₁ ∧ IsFunZ l θ θ ∧ IsStrictIncZ l θ ∧ IsOmegaContZ l w θ ∧ IsFixPtEqZ k l v₁ θ F₀

private def InRanIZ (i z w v v₁ θ F₀ : M) : Prop :=
  ∃ k l : M, IsGoodPairZ k l w v v₁ θ F₀ ∧ IsFlatRestrZ i k v ∧ ∃ ξ : M, MemZ ξ θ ∧ PairInZ l ξ z

private def NextOfZ (γ i m w v v₁ θ F₀ : M) : Prop :=
  MemZ m θ ∧ MemZ γ m ∧ InRanIZ i m w v v₁ θ F₀ ∧
  ∀ z : M, MemZ z θ → MemZ γ z → InRanIZ i z w v v₁ θ F₀ → (MemZ m z ∨ m = z)

private def IsNextBdZ (γ β E₁ w v v₁ θ F₀ : M) : Prop :=
  MemZ β θ ∧ MemZ γ β ∧ ∀ i m : M, MemZ i E₁ → NextOfZ γ i m w v v₁ θ F₀ → MemZ m β

private def IsLeastNextBdZ (γ β E₁ w v v₁ θ F₀ : M) : Prop :=
  IsNextBdZ γ β E₁ w v v₁ θ F₀ ∧ ∀ β' : M, IsNextBdZ γ β' E₁ w v v₁ θ F₀ → (MemZ β β' ∨ β = β')

private lemma r_isFlatRestrF (env : ℕ → M) {i k v : ℕ}
    (hi : i < 1000 ∨ 2185 ≤ i) (hk : k < 1000 ∨ 2185 ≤ k) (hv : v < 1000 ∨ 2185 ≤ v) :
    Formula.Realize (isFlatRestrF i k v) env ↔ IsFlatRestrZ (env i) (env k) (env v) := by
  simp only [isFlatRestrF, IsFlatRestrZ, realize_all, Formula.realize_iff, realize_ex,
    Formula.realize_inf, realize_mem,
    r_pairIn (f := k) (a := 2183) (b := 2184) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_isFlatPairF (p := 2182) (x := 2183) (y := 2184) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    Function.update_self,
    Function.update_of_ne (by omega : i ≠ 2182),
    Function.update_of_ne (by omega : k ≠ 2182), Function.update_of_ne (by omega : k ≠ 2183),
    Function.update_of_ne (by omega : k ≠ 2184),
    Function.update_of_ne (by omega : v ≠ 2182), Function.update_of_ne (by omega : v ≠ 2183),
    Function.update_of_ne (by omega : v ≠ 2184),
    Function.update_of_ne (by omega : (2182 : ℕ) ≠ 2183), Function.update_of_ne (by omega : (2182 : ℕ) ≠ 2184),
    Function.update_of_ne (by omega : (2183 : ℕ) ≠ 2184), and_assoc]

private lemma r_isCanonExtFunF (env : ℕ → M) {k v v1 : ℕ}
    (hk : k < 1000 ∨ 2200 ≤ k) (hv : v < 1000 ∨ 2200 ≤ v) (hv1 : v1 < 1000 ∨ 2200 ≤ v1) :
    Formula.Realize (isCanonExtFunF k v v1) env ↔ IsCanonExtFunZ (env k) (env v) (env v1) := by
  simp only [isCanonExtFunF, IsCanonExtFunZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_iff, realize_ex, realize_mem,
    r_isFunF (f := k) (A := v1) (B := v1) _ (by omega) (by omega) (by omega),
    r_pairIn (f := k) (a := 2190) (b := 2191) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := k) (a := 2192) (b := 2193) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := k) (a := 2195) (b := 2197) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := k) (a := 2196) (b := 2198) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_inFlatFamF (a := 2195) (b := 2196) (c := 2199) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    r_inFlatFamF (a := 2197) (b := 2198) (c := 2194) _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
    Function.update_self,
    Function.update_of_ne (by omega : k ≠ 2190), Function.update_of_ne (by omega : k ≠ 2191),
    Function.update_of_ne (by omega : k ≠ 2192), Function.update_of_ne (by omega : k ≠ 2193),
    Function.update_of_ne (by omega : k ≠ 2194), Function.update_of_ne (by omega : k ≠ 2195),
    Function.update_of_ne (by omega : k ≠ 2196), Function.update_of_ne (by omega : k ≠ 2197),
    Function.update_of_ne (by omega : k ≠ 2198),
    Function.update_of_ne (by omega : v ≠ 2190), Function.update_of_ne (by omega : v ≠ 2191),
    Function.update_of_ne (by omega : v ≠ 2192), Function.update_of_ne (by omega : v ≠ 2193),
    Function.update_of_ne (by omega : v ≠ 2194), Function.update_of_ne (by omega : v ≠ 2195),
    Function.update_of_ne (by omega : v ≠ 2196), Function.update_of_ne (by omega : v ≠ 2197),
    Function.update_of_ne (by omega : v ≠ 2198),
    Function.update_of_ne (by omega : v1 ≠ 2192), Function.update_of_ne (by omega : v1 ≠ 2193),
    Function.update_of_ne (by omega : v1 ≠ 2194),
    Function.update_of_ne (by omega : (2190 : ℕ) ≠ 2191),
    Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2193), Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2194),
    Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2195), Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2196),
    Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2197), Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2198),
    Function.update_of_ne (by omega : (2192 : ℕ) ≠ 2199),
    Function.update_of_ne (by omega : (2193 : ℕ) ≠ 2194),
    Function.update_of_ne (by omega : (2194 : ℕ) ≠ 2195), Function.update_of_ne (by omega : (2194 : ℕ) ≠ 2196),
    Function.update_of_ne (by omega : (2194 : ℕ) ≠ 2197), Function.update_of_ne (by omega : (2194 : ℕ) ≠ 2198),
    Function.update_of_ne (by omega : (2195 : ℕ) ≠ 2196), Function.update_of_ne (by omega : (2195 : ℕ) ≠ 2197),
    Function.update_of_ne (by omega : (2195 : ℕ) ≠ 2198), Function.update_of_ne (by omega : (2195 : ℕ) ≠ 2199),
    Function.update_of_ne (by omega : (2196 : ℕ) ≠ 2197), Function.update_of_ne (by omega : (2196 : ℕ) ≠ 2198),
    Function.update_of_ne (by omega : (2196 : ℕ) ≠ 2199),
    Function.update_of_ne (by omega : (2197 : ℕ) ≠ 2198),
    and_imp, and_assoc]

private lemma r_isStrictIncF (env : ℕ → M) {f A : ℕ}
    (hf : f < 1000 ∨ 2204 ≤ f) (hA : A < 1000 ∨ 2204 ≤ A) :
    Formula.Realize (isStrictIncF f A) env ↔ IsStrictIncZ (env f) (env A) := by
  simp only [isStrictIncF, IsStrictIncZ, realize_all, Formula.realize_imp, Formula.realize_inf, realize_mem,
    r_pairIn (f := f) (a := 2200) (b := 2202) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := f) (a := 2201) (b := 2203) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    Function.update_self,
    Function.update_of_ne (by omega : f ≠ 2200), Function.update_of_ne (by omega : f ≠ 2201),
    Function.update_of_ne (by omega : f ≠ 2202), Function.update_of_ne (by omega : f ≠ 2203),
    Function.update_of_ne (by omega : A ≠ 2200), Function.update_of_ne (by omega : A ≠ 2201),
    Function.update_of_ne (by omega : A ≠ 2202), Function.update_of_ne (by omega : A ≠ 2203),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2201), Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2200 : ℕ) ≠ 2203), Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2202),
    Function.update_of_ne (by omega : (2201 : ℕ) ≠ 2203), Function.update_of_ne (by omega : (2202 : ℕ) ≠ 2203),
    and_imp]

private lemma r_isOmegaContF (env : ℕ → M) {l w th : ℕ}
    (hl : l < 1000 ∨ 2216 ≤ l) (hw : w < 1000 ∨ 2216 ≤ w) (hth : th < 1000 ∨ 2216 ≤ th) :
    Formula.Realize (isOmegaContF l w th) env ↔ IsOmegaContZ (env l) (env w) (env th) := by
  simp only [isOmegaContF, IsOmegaContZ, realize_all, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iff, realize_ex, realize_mem,
    r_isFunF (f := 2204) (A := w) (B := th) _ (Or.inr (by omega)) (by omega) (by omega),
    r_isStrictIncF (f := 2204) (A := w) _ (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2204) (a := 2208) (b := 2209) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2204) (a := 2211) (b := 2212) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := l) (a := 2212) (b := 2213) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := l) (a := 2205) (b := 2206) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    Function.update_self,
    Function.update_of_ne (by omega : l ≠ 2204), Function.update_of_ne (by omega : l ≠ 2205),
    Function.update_of_ne (by omega : l ≠ 2206), Function.update_of_ne (by omega : l ≠ 2210),
    Function.update_of_ne (by omega : l ≠ 2211), Function.update_of_ne (by omega : l ≠ 2212),
    Function.update_of_ne (by omega : l ≠ 2213),
    Function.update_of_ne (by omega : w ≠ 2204), Function.update_of_ne (by omega : w ≠ 2205),
    Function.update_of_ne (by omega : w ≠ 2206), Function.update_of_ne (by omega : w ≠ 2207),
    Function.update_of_ne (by omega : w ≠ 2208), Function.update_of_ne (by omega : w ≠ 2209),
    Function.update_of_ne (by omega : w ≠ 2210), Function.update_of_ne (by omega : w ≠ 2211),
    Function.update_of_ne (by omega : w ≠ 2212), Function.update_of_ne (by omega : w ≠ 2213),
    Function.update_of_ne (by omega : th ≠ 2204), Function.update_of_ne (by omega : th ≠ 2205),
    Function.update_of_ne (by omega : th ≠ 2206),
    Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2205), Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2206),
    Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2207), Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2208),
    Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2209), Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2210),
    Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2211), Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2212),
    Function.update_of_ne (by omega : (2204 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2205 : ℕ) ≠ 2206), Function.update_of_ne (by omega : (2205 : ℕ) ≠ 2207),
    Function.update_of_ne (by omega : (2206 : ℕ) ≠ 2210),
    Function.update_of_ne (by omega : (2207 : ℕ) ≠ 2208), Function.update_of_ne (by omega : (2207 : ℕ) ≠ 2209),
    Function.update_of_ne (by omega : (2208 : ℕ) ≠ 2209),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2211), Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2212),
    Function.update_of_ne (by omega : (2210 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2212), Function.update_of_ne (by omega : (2211 : ℕ) ≠ 2213),
    Function.update_of_ne (by omega : (2212 : ℕ) ≠ 2213),
    and_imp, and_assoc]

private lemma r_isFixPtEqF (env : ℕ → M) {k l v1 th F0 : ℕ}
    (hk : k < 1000 ∨ 2222 ≤ k) (hl : l < 1000 ∨ 2222 ≤ l)
    (hv1 : v1 < 1000 ∨ 2222 ≤ v1) (hth : th < 1000 ∨ 2222 ≤ th) (hF0 : F0 < 1000 ∨ 2222 ≤ F0) :
    Formula.Realize (isFixPtEqF k l v1 th F0) env ↔ IsFixPtEqZ (env k) (env l) (env v1) (env th) (env F0) := by
  simp only [isFixPtEqF, IsFixPtEqZ, realize_all, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iff, realize_ex, realize_mem,
    r_pairIn (f := l) (a := 2216) (b := 2216) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := l) (a := 2218) (b := 2217) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := k) (a := 2219) (b := 2220) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := F0) (a := 2216) (b := 2221) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    r_pairIn (f := 2221) (a := 2220) (b := 2217) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    Function.update_self,
    Function.update_of_ne (by omega : k ≠ 2216), Function.update_of_ne (by omega : k ≠ 2217),
    Function.update_of_ne (by omega : k ≠ 2219), Function.update_of_ne (by omega : k ≠ 2220),
    Function.update_of_ne (by omega : k ≠ 2221),
    Function.update_of_ne (by omega : l ≠ 2216), Function.update_of_ne (by omega : l ≠ 2217),
    Function.update_of_ne (by omega : l ≠ 2218),
    Function.update_of_ne (by omega : v1 ≠ 2216), Function.update_of_ne (by omega : v1 ≠ 2217),
    Function.update_of_ne (by omega : v1 ≠ 2219), Function.update_of_ne (by omega : v1 ≠ 2220),
    Function.update_of_ne (by omega : v1 ≠ 2221),
    Function.update_of_ne (by omega : th ≠ 2216), Function.update_of_ne (by omega : th ≠ 2217),
    Function.update_of_ne (by omega : F0 ≠ 2216), Function.update_of_ne (by omega : F0 ≠ 2217),
    Function.update_of_ne (by omega : F0 ≠ 2219), Function.update_of_ne (by omega : F0 ≠ 2220),
    Function.update_of_ne (by omega : F0 ≠ 2221),
    Function.update_of_ne (by omega : (2216 : ℕ) ≠ 2217), Function.update_of_ne (by omega : (2216 : ℕ) ≠ 2218),
    Function.update_of_ne (by omega : (2216 : ℕ) ≠ 2219), Function.update_of_ne (by omega : (2216 : ℕ) ≠ 2220),
    Function.update_of_ne (by omega : (2216 : ℕ) ≠ 2221),
    Function.update_of_ne (by omega : (2217 : ℕ) ≠ 2218), Function.update_of_ne (by omega : (2217 : ℕ) ≠ 2219),
    Function.update_of_ne (by omega : (2217 : ℕ) ≠ 2220), Function.update_of_ne (by omega : (2217 : ℕ) ≠ 2221),
    Function.update_of_ne (by omega : (2219 : ℕ) ≠ 2220), Function.update_of_ne (by omega : (2219 : ℕ) ≠ 2221),
    Function.update_of_ne (by omega : (2220 : ℕ) ≠ 2221),
    and_imp, and_assoc]

private lemma r_isGoodPairF (env : ℕ → M) {k l w v v1 th F0 : ℕ}
    (hk : k < 1000 ∨ 2222 ≤ k) (hl : l < 1000 ∨ 2222 ≤ l) (hw : w < 1000 ∨ 2222 ≤ w)
    (hv : v < 1000 ∨ 2222 ≤ v) (hv1 : v1 < 1000 ∨ 2222 ≤ v1) (hth : th < 1000 ∨ 2222 ≤ th)
    (hF0 : F0 < 1000 ∨ 2222 ≤ F0) :
    Formula.Realize (isGoodPairF k l w v v1 th F0) env ↔
      IsGoodPairZ (env k) (env l) (env w) (env v) (env v1) (env th) (env F0) := by
  simp only [isGoodPairF, IsGoodPairZ, Formula.realize_inf,
    r_isCanonExtFunF (k := k) (v := v) (v1 := v1) _ (by omega) (by omega) (by omega),
    r_isFunF (f := l) (A := th) (B := th) _ (by omega) (by omega) (by omega),
    r_isStrictIncF (f := l) (A := th) _ (by omega) (by omega),
    r_isOmegaContF (l := l) (w := w) (th := th) _ (by omega) (by omega) (by omega),
    r_isFixPtEqF (k := k) (l := l) (v1 := v1) (th := th) (F0 := F0) _ (by omega) (by omega) (by omega) (by omega) (by omega),
    and_assoc]

private lemma r_inRanIF (env : ℕ → M) {i z w v v1 th F0 : ℕ}
    (hi : i < 1000 ∨ 2225 ≤ i) (hz : z < 1000 ∨ 2225 ≤ z) (hw : w < 1000 ∨ 2225 ≤ w)
    (hv : v < 1000 ∨ 2225 ≤ v) (hv1 : v1 < 1000 ∨ 2225 ≤ v1) (hth : th < 1000 ∨ 2225 ≤ th)
    (hF0 : F0 < 1000 ∨ 2225 ≤ F0) :
    Formula.Realize (inRanIF i z w v v1 th F0) env ↔
      InRanIZ (env i) (env z) (env w) (env v) (env v1) (env th) (env F0) := by
  simp only [inRanIF, InRanIZ, realize_ex, Formula.realize_inf, realize_mem,
    r_isGoodPairF (k := 2222) (l := 2223) (w := w) (v := v) (v1 := v1) (th := th) (F0 := F0) _
      (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega),
    r_isFlatRestrF (i := i) (k := 2222) (v := v) _ (by omega) (Or.inr (by omega)) (by omega),
    r_pairIn (f := 2223) (a := 2224) (b := z) _ (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
    Function.update_self,
    Function.update_of_ne (by omega : i ≠ 2222), Function.update_of_ne (by omega : i ≠ 2223),
    Function.update_of_ne (by omega : z ≠ 2222), Function.update_of_ne (by omega : z ≠ 2223),
    Function.update_of_ne (by omega : z ≠ 2224),
    Function.update_of_ne (by omega : w ≠ 2222), Function.update_of_ne (by omega : w ≠ 2223),
    Function.update_of_ne (by omega : v ≠ 2222), Function.update_of_ne (by omega : v ≠ 2223),
    Function.update_of_ne (by omega : v1 ≠ 2222), Function.update_of_ne (by omega : v1 ≠ 2223),
    Function.update_of_ne (by omega : th ≠ 2222), Function.update_of_ne (by omega : th ≠ 2223),
    Function.update_of_ne (by omega : th ≠ 2224),
    Function.update_of_ne (by omega : F0 ≠ 2222), Function.update_of_ne (by omega : F0 ≠ 2223),
    Function.update_of_ne (by omega : (2222 : ℕ) ≠ 2223), Function.update_of_ne (by omega : (2223 : ℕ) ≠ 2224),
    and_assoc]

private lemma r_nextOfF (env : ℕ → M) {gam i m w v v1 th F0 : ℕ}
    (hgam : gam < 1000 ∨ 2226 ≤ gam) (hi : i < 1000 ∨ 2226 ≤ i) (hm : m < 1000 ∨ 2226 ≤ m)
    (hw : w < 1000 ∨ 2226 ≤ w) (hv : v < 1000 ∨ 2226 ≤ v) (hv1 : v1 < 1000 ∨ 2226 ≤ v1)
    (hth : th < 1000 ∨ 2226 ≤ th) (hF0 : F0 < 1000 ∨ 2226 ≤ F0) :
    Formula.Realize (nextOfF gam i m w v v1 th F0) env ↔
      NextOfZ (env gam) (env i) (env m) (env w) (env v) (env v1) (env th) (env F0) := by
  simp only [nextOfF, NextOfZ, Formula.realize_inf, realize_all, Formula.realize_imp, Formula.realize_sup,
    realize_mem, realize_eq,
    r_inRanIF (i := i) (z := m) (w := w) (v := v) (v1 := v1) (th := th) (F0 := F0) _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    r_inRanIF (i := i) (z := 2225) (w := w) (v := v) (v1 := v1) (th := th) (F0 := F0) _
      (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega),
    Function.update_self,
    Function.update_of_ne (by omega : gam ≠ 2225), Function.update_of_ne (by omega : i ≠ 2225),
    Function.update_of_ne (by omega : m ≠ 2225), Function.update_of_ne (by omega : w ≠ 2225),
    Function.update_of_ne (by omega : v ≠ 2225), Function.update_of_ne (by omega : v1 ≠ 2225),
    Function.update_of_ne (by omega : th ≠ 2225), Function.update_of_ne (by omega : F0 ≠ 2225),
    and_imp, and_assoc]

private lemma r_isNextBdF (env : ℕ → M) {gam beta E1 w v v1 th F0 : ℕ}
    (hgam : gam < 1000 ∨ 2228 ≤ gam) (hbeta : beta < 1000 ∨ 2228 ≤ beta)
    (hE1 : E1 < 1000 ∨ 2228 ≤ E1) (hw : w < 1000 ∨ 2228 ≤ w) (hv : v < 1000 ∨ 2228 ≤ v)
    (hv1 : v1 < 1000 ∨ 2228 ≤ v1) (hth : th < 1000 ∨ 2228 ≤ th) (hF0 : F0 < 1000 ∨ 2228 ≤ F0) :
    Formula.Realize (isNextBdF gam beta E1 w v v1 th F0) env ↔
      IsNextBdZ (env gam) (env beta) (env E1) (env w) (env v) (env v1) (env th) (env F0) := by
  simp only [isNextBdF, IsNextBdZ, Formula.realize_inf, realize_all, Formula.realize_imp, realize_mem,
    r_nextOfF (gam := gam) (i := 2226) (m := 2227) (w := w) (v := v) (v1 := v1) (th := th) (F0 := F0) _
      (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega),
    Function.update_self,
    Function.update_of_ne (by omega : gam ≠ 2226), Function.update_of_ne (by omega : gam ≠ 2227),
    Function.update_of_ne (by omega : beta ≠ 2226), Function.update_of_ne (by omega : beta ≠ 2227),
    Function.update_of_ne (by omega : E1 ≠ 2226), Function.update_of_ne (by omega : E1 ≠ 2227),
    Function.update_of_ne (by omega : w ≠ 2226), Function.update_of_ne (by omega : w ≠ 2227),
    Function.update_of_ne (by omega : v ≠ 2226), Function.update_of_ne (by omega : v ≠ 2227),
    Function.update_of_ne (by omega : v1 ≠ 2226), Function.update_of_ne (by omega : v1 ≠ 2227),
    Function.update_of_ne (by omega : th ≠ 2226), Function.update_of_ne (by omega : th ≠ 2227),
    Function.update_of_ne (by omega : F0 ≠ 2226), Function.update_of_ne (by omega : F0 ≠ 2227),
    Function.update_of_ne (by omega : (2226 : ℕ) ≠ 2227),
    and_imp, and_assoc]

private lemma r_isLeastNextBdF (env : ℕ → M) {gam beta E1 w v v1 th F0 : ℕ}
    (hgam : gam < 1000 ∨ 2229 ≤ gam) (hbeta : beta < 1000 ∨ 2229 ≤ beta)
    (hE1 : E1 < 1000 ∨ 2229 ≤ E1) (hw : w < 1000 ∨ 2229 ≤ w) (hv : v < 1000 ∨ 2229 ≤ v)
    (hv1 : v1 < 1000 ∨ 2229 ≤ v1) (hth : th < 1000 ∨ 2229 ≤ th) (hF0 : F0 < 1000 ∨ 2229 ≤ F0) :
    Formula.Realize (isLeastNextBdF gam beta E1 w v v1 th F0) env ↔
      IsLeastNextBdZ (env gam) (env beta) (env E1) (env w) (env v) (env v1) (env th) (env F0) := by
  simp only [isLeastNextBdF, IsLeastNextBdZ, Formula.realize_inf, realize_all, Formula.realize_imp,
    Formula.realize_sup, realize_mem, realize_eq,
    r_isNextBdF (gam := gam) (beta := beta) (E1 := E1) (w := w) (v := v) (v1 := v1) (th := th) (F0 := F0) _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    r_isNextBdF (gam := gam) (beta := 2228) (E1 := E1) (w := w) (v := v) (v1 := v1) (th := th) (F0 := F0) _
      (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    Function.update_self,
    Function.update_of_ne (by omega : gam ≠ 2228), Function.update_of_ne (by omega : beta ≠ 2228),
    Function.update_of_ne (by omega : E1 ≠ 2228), Function.update_of_ne (by omega : w ≠ 2228),
    Function.update_of_ne (by omega : v ≠ 2228), Function.update_of_ne (by omega : v1 ≠ 2228),
    Function.update_of_ne (by omega : th ≠ 2228), Function.update_of_ne (by omega : F0 ≠ 2228)]


/-! ### Part 6: Modular proof of Goldberg Theorem 3.32 (Camp 3e-2) -/

variable (hM : M ⊨ reinhardtTheory)
include hM

/-- Step 0: Clean a `θ`-indexed sequence `F` of partial surjections `v₁ ⇀ α` into a clean sequence `F₀`
whose graphs `g_α` contain only pairs `(x, ξ) ∈ v₁ × α`. -/
private lemma clean_surj_seq {v₁ θ F : M}
    (hF_ex : ∀ α : M, MemZ α θ → ∃ f : M, PairInZ F α f ∧ IsPartSurjZ f v₁ α)
    (hF_uniq : ∀ α f₁ f₂ : M, MemZ α θ → PairInZ F α f₁ → PairInZ F α f₂ → f₁ = f₂) :
    ∃ F₀ : M,
      (∀ α : M, MemZ α θ → ∃ g : M, PairInZ F₀ α g ∧ IsPartSurjZ g v₁ α ∧
        ∀ x ξ : M, PairInZ g x ξ → MemZ x v₁ ∧ MemZ ξ α) ∧
      (∀ α g₁ g₂ : M, PairInZ F₀ α g₁ → PairInZ F₀ α g₂ → g₁ = g₂) ∧
      (∀ α g : M, PairInZ F₀ α g → MemZ α θ) := by
  let cleanStepF : SFormulaJ :=
    exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓
      allJ 21 (memJ 21 1 ⇔ (memJ 21 20 ⊓
        exJ 22 (exJ 23 (incl.onBoundedFormula (isPair 21 22 23) ⊓ memJ 22 3 ⊓ memJ 23 0)))))
  have hStepClean : StepSafeJ cleanStepF :=
    bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_allJ (bandJ_iff (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
            (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))))))
  let envC : ℕ → M := Function.update (Function.update (fun _ => v₁) 2 F) 3 v₁
  have hclean_r : ∀ α g : M,
      Formula.Realize cleanStepF (Function.update (Function.update envC 0 α) 1 g) ↔
        ∃ f : M, PairInZ F α f ∧
          ∀ p : M, MemZ p g ↔ MemZ p f ∧ ∃ x ξ : M, IsPairZ p x ξ ∧ MemZ x v₁ ∧ MemZ ξ α := by
    intro α g
    simp only [cleanStepF, envC, realize_exJ, realize_allJ, Formula.realize_inf, Formula.realize_iff,
      realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_isPair (z := 21) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp [Function.update, and_assoc]
  have hclean_ex : ∀ α : M, MemZ α θ → ∃! g : M,
      Formula.Realize cleanStepF (Function.update (Function.update envC 0 α) 1 g) := by
    intro α hαθ
    obtain ⟨f, hFf, _⟩ := hF_ex α hαθ
    let sepF : SFormulaJ := exJ 22 (exJ 23 (incl.onBoundedFormula (isPair 0 22 23) ⊓ memJ 22 1 ⊓ memJ 23 2))
    have hSafeS : SafeJ sepF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))))
    let envS : ℕ → M := Function.update (Function.update (fun _ => α) 1 v₁) 2 α
    obtain ⟨g, hg⟩ := ax_sepJ hM sepF 0 (by omega) hSafeS f envS
    have hg_m : ∀ p : M, MemZ p g ↔ MemZ p f ∧ ∃ x ξ : M, IsPairZ p x ξ ∧ MemZ x v₁ ∧ MemZ ξ α := fun p => by
      rw [hg p]; refine and_congr_right fun _ => ?_
      simp only [sepF, envS, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 22) (b := 23) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
      simp [Function.update, and_assoc]
    refine ⟨g, (hclean_r α g).mpr ⟨f, hFf, hg_m⟩, fun g' hg' => ?_⟩
    obtain ⟨f', hFf', hg'_m⟩ := (hclean_r α g').mp hg'
    have hfeq : f' = f := hF_uniq α f' f hαθ hFf' hFf
    subst hfeq
    exact ax_ext hM g' g fun p => (hg'_m p).trans (hg_m p).symm
  obtain ⟨F₀, _, hF₀p⟩ := ax_graphJ hM cleanStepF hStepClean θ envC hclean_ex
  have hF₀_iff : ∀ α g : M, PairInZ F₀ α g ↔
      MemZ α θ ∧ ∃ f : M, PairInZ F α f ∧
        ∀ p : M, MemZ p g ↔ MemZ p f ∧ ∃ x ξ : M, IsPairZ p x ξ ∧ MemZ x v₁ ∧ MemZ ξ α := fun α g => by
    rw [hF₀p α g, hclean_r α g]
  refine ⟨F₀, ?_, ?_, fun α g h => ((hF₀_iff α g).mp h).1⟩
  · intro α hαθ
    obtain ⟨g, hg, _⟩ := hclean_ex α hαθ
    obtain ⟨f, hFf, hg_m⟩ := (hclean_r α g).mp hg
    obtain ⟨f₀, hFf₀, hps⟩ := hF_ex α hαθ
    have hfeq : f = f₀ := hF_uniq α f f₀ hαθ hFf hFf₀
    subst hfeq
    have hg_pair : ∀ x ξ : M, PairInZ g x ξ ↔ PairInZ f x ξ ∧ MemZ x v₁ ∧ MemZ ξ α := fun x ξ => by
      constructor
      · rintro ⟨p, hp, hpg⟩
        obtain ⟨hpf, x', ξ', hp', hx', hξ'⟩ := (hg_m p).mp hpg
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp'
        exact ⟨⟨p, hp, hpf⟩, hx', hξ'⟩
      · rintro ⟨⟨p, hp, hpf⟩, hx, hξ⟩
        exact ⟨p, hp, (hg_m p).mpr ⟨hpf, x, ξ, hp, hx, hξ⟩⟩
    refine ⟨g, (hF₀_iff α g).mpr ⟨hαθ, f, hFf, hg_m⟩,
      ⟨fun x ξ₁ ξ₂ hxv h1 h2 => hps.1 x ξ₁ ξ₂ hxv ((hg_pair x ξ₁).mp h1).1 ((hg_pair x ξ₂).mp h2).1,
       fun ξ hξα => let ⟨x, hxv, hfx⟩ := hps.2 ξ hξα; ⟨x, hxv, (hg_pair x ξ).mpr ⟨hfx, hxv, hξα⟩⟩⟩,
      fun x ξ h => ((hg_pair x ξ).mp h).2⟩
  · intro α g₁ g₂ h1 h2
    obtain ⟨hαθ, f₁, hFf₁, hg₁⟩ := (hF₀_iff α g₁).mp h1
    obtain ⟨_, f₂, hFf₂, hg₂⟩ := (hF₀_iff α g₂).mp h2
    have hfeq : f₁ = f₂ := hF_uniq α f₁ f₂ hαθ hFf₁ hFf₂
    subst hfeq
    exact ax_ext hM g₁ g₂ fun p => (hg₁ p).trans (hg₂ p).symm

/-- Step 1: Under a `θ`-indexed sequence `F₀` of partial surjections `v₁ ⇀ α` (where `v₁ = V_{s₁}` with `w < s₁`),
`θ` is closed under successor and satisfies `HasCfGtZ θ γ` for every `γ ∈ θ`. -/
private lemma theta_lim_and_regular {w s₁ v₁ θ F₀ : M}
    (hw : IsOmegaZ w) (hs₁O : IsOrdZ s₁) (hw_lt_s₁ : MemZ w s₁) (hv₁ : IsVAtZ v₁ s₁)
    (hθ : IsThetaZ θ v₁)
    (hF0_ex : ∀ α : M, MemZ α θ → ∃ g : M, PairInZ F₀ α g ∧ IsPartSurjZ g v₁ α ∧
      ∀ x ξ : M, PairInZ g x ξ → MemZ x v₁ ∧ MemZ ξ α)
    (hF0_uniq : ∀ α g₁ g₂ : M, PairInZ F₀ α g₁ → PairInZ F₀ α g₂ → g₁ = g₂) :
    (∀ μ s : M, MemZ μ θ → IsSuccZ s μ → MemZ s θ) ∧
    (∀ γ : M, MemZ γ θ → HasCfGtZ θ γ) := by
  have hθ_succ : ∀ μ s : M, MemZ μ θ → IsSuccZ s μ → MemZ s θ := by
    intro μ s hμθ hs
    obtain ⟨q, hq⟩ := hθ.2.2 μ hμθ
    obtain ⟨e, he, hew⟩ := hw.1.1
    obtain ⟨se, hse, hsew⟩ := hw.1.2 e hew
    have hev₁ : MemZ e v₁ := ord_sub_vat hM hv₁ e (hs₁O.1 w hw_lt_s₁ e hew)
    have hsev₁ : MemZ se v₁ := ord_sub_vat hM hv₁ se (hs₁O.1 w hw_lt_s₁ se hsew)
    have hne : e ≠ se := fun hEq => he e (hEq ▸ ((hse e).mpr (Or.inr rfl)))
    obtain ⟨v₁s, hv₁s⟩ := exists_cart hM v₁ s
    let q'F : SFormulaJ :=
      exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓
        (exJ 22 (memJ 22 1 ⊓ incl.onBoundedFormula (isFlatPairF 20 2 22) ⊓
          incl.onBoundedFormula (pairIn 4 22 21)) ⊔
         (incl.onBoundedFormula (isFlatPairF 20 3 2) ⊓ eqJ 21 5))))
    have hSafeQ' : SafeJ q'F :=
      bandJ_exJ (bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_sup
          (bandJ_exJ (bandJ_inf (bandJ_inf
            (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
            (bandJ_of_band (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
            (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
          (bandJ_inf
            (bandJ_of_band (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
            (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega)))))))
    let envQ' : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (fun _ => μ) 1 v₁) 2 e) 3 se) 4 q) 5 μ
    obtain ⟨q', hq'⟩ := ax_sepJ hM q'F 0 (by omega) hSafeQ' v₁s envQ'
    have hq'_r : ∀ p : M, Formula.Realize q'F (Function.update envQ' 0 p) ↔
        ∃ z η : M, IsPairZ p z η ∧
          ((∃ x : M, MemZ x v₁ ∧ IsFlatPairZ z e x ∧ PairInZ q x η) ∨
           (IsFlatPairZ z se e ∧ η = μ)) := fun p => by
      simp only [q'F, envQ', realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ,
        realize_eqJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_isFlatPairF (p := 20) (x := 2) (y := 22) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_isFlatPairF (p := 20) (x := 3) (y := 2) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 4) (a := 22) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update, and_assoc]
    have hq'_p : ∀ z η : M, PairInZ q' z η ↔
        MemZ z v₁ ∧ MemZ η s ∧
          ((∃ x : M, MemZ x v₁ ∧ IsFlatPairZ z e x ∧ PairInZ q x η) ∨
           (IsFlatPairZ z se e ∧ η = μ)) := fun z η => by
      constructor
      · rintro ⟨p, hp, hpq⟩
        obtain ⟨hpC, hpF⟩ := (hq' p).mp hpq
        obtain ⟨z₁, η₁, hz₁, hη₁, hp₁⟩ := (hv₁s p).mp hpC
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp₁
        obtain ⟨z₂, η₂, hp₂, hdisj⟩ := (hq'_r p).mp hpF
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hp₂
        exact ⟨hz₁, hη₁, hdisj⟩
      · rintro ⟨hz, hη, hdisj⟩
        obtain ⟨p, hp⟩ := exists_kpair hM z η
        exact ⟨p, hp, (hq' p).mpr ⟨(hv₁s p).mpr ⟨z, η, hz, hη, hp⟩, (hq'_r p).mpr ⟨z, η, hp, hdisj⟩⟩⟩
    have hps' : IsPartSurjZ q' v₁ s := by
      refine ⟨fun z η₁ η₂ _ h1 h2 => ?_, fun η hηs => ?_⟩
      · obtain ⟨_, _, h1'⟩ := (hq'_p z η₁).mp h1
        obtain ⟨_, _, h2'⟩ := (hq'_p z η₂).mp h2
        rcases h1' with ⟨x₁, hx₁, hp1, hq1⟩ | ⟨hp1, rfl⟩
        · rcases h2' with ⟨x₂, _, hp2, hq2⟩ | ⟨hp2, _⟩
          · obtain ⟨_, rfl⟩ := flatPair_inj hM hw hp1 hp2
            exact hq.1 x₁ η₁ η₂ hx₁ hq1 hq2
          · exact absurd (flatPair_inj hM hw hp1 hp2).1 hne
        · rcases h2' with ⟨x₂, _, hp2, _⟩ | ⟨_, rfl⟩
          · exact absurd (flatPair_inj hM hw hp2 hp1).1 hne
          · rfl
      · rcases (hs η).mp hηs with hημ | rfl
        · obtain ⟨x, hxv₁, hqx⟩ := hq.2 η hημ
          obtain ⟨z, hz⟩ := flatPair_ex hM e x
          have hzv₁ : MemZ z v₁ := (flatPair_mem_vat hM hw hs₁O (Or.inl hw_lt_s₁) hv₁ hz).mpr ⟨hev₁, hxv₁⟩
          exact ⟨z, hzv₁, (hq'_p z η).mpr ⟨hzv₁, hηs, Or.inl ⟨x, hxv₁, hz, hqx⟩⟩⟩
        · obtain ⟨z, hz⟩ := flatPair_ex hM se e
          have hzv₁ : MemZ z v₁ := (flatPair_mem_vat hM hw hs₁O (Or.inl hw_lt_s₁) hv₁ hz).mpr ⟨hsev₁, hev₁⟩
          exact ⟨z, hzv₁, (hq'_p z η).mpr ⟨hzv₁, hηs, Or.inr ⟨hz, rfl⟩⟩⟩
    exact ord_partSurj_lt_theta hM (ord_succ (ord_mem hθ.1 hμθ) hs) hθ ⟨q', hps'⟩
  refine ⟨hθ_succ, fun γ hγθ h hh => ?_⟩
  obtain ⟨p, hp⟩ := hθ.2.2 γ hγθ
  -- Build `U = {y | ∃ ξ ∈ γ, PairInZ h ξ y}`, `μ = ⋃ U`, `β = succ μ`.
  let hStepF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
  have hStepH : StepSafeJ hStepF := bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
  obtain ⟨U, hU⟩ := ax_repl_exactJ hM hStepF hStepH γ (Function.update (fun _ => h) 2 h) (fun ξ hξγ => by
    obtain ⟨y, _, hhy⟩ := hh.1 ξ hξγ
    refine ⟨y, ?_, fun y' hy' => hh.2 ξ y' y hξγ ?_ hhy⟩
    · simp only [hStepF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simpa [Function.update] using hhy
    · simp only [hStepF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hy'
      simpa [Function.update] using hy')
  have hU_m : ∀ y : M, MemZ y U ↔ ∃ ξ : M, MemZ ξ γ ∧ PairInZ h ξ y := fun y => by
    rw [hU y]; refine exists_congr fun ξ => and_congr_right fun _ => ?_
    simp only [hStepF, realize_onBoundedFormula_formula,
      r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update]
  obtain ⟨μ, hμ⟩ := ax_union hM U
  have hμO : IsOrdZ μ := ord_union (fun y hyU => by
    obtain ⟨ξ, hξγ, hhy⟩ := (hU_m y).mp hyU
    obtain ⟨y', hy'θ, hhy'⟩ := hh.1 ξ hξγ
    exact ord_mem hθ.1 (hh.2 ξ y y' hξγ hhy hhy' ▸ hy'θ)) hμ
  -- Build partial surjection `q : v₁ ⇀ μ` sending `⌈x, u⌉ ↦ F₀(h(p(x)))(u)`!
  obtain ⟨v₁μ, hv₁μ⟩ := exists_cart hM v₁ μ
  let qF : SFormulaJ :=
    exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓
      exJ 22 (exJ 23 (memJ 22 1 ⊓ memJ 23 1 ⊓ incl.onBoundedFormula (isFlatPairF 20 22 23) ⊓
        exJ 24 (exJ 25 (exJ 26 (memJ 24 2 ⊓ incl.onBoundedFormula (pairIn 3 22 24) ⊓
          incl.onBoundedFormula (pairIn 4 24 25) ⊓ incl.onBoundedFormula (pairIn 5 25 26) ⊓
          incl.onBoundedFormula (pairIn 26 23 21))))))))
  have hSafeQ : SafeJ qF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_exJ (bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf (bandJ_inf (bandJ_inf
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))))))))))
  let envQ : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => F₀) 1 v₁) 2 γ) 3 p) 4 h) 5 F₀
  obtain ⟨q, hq⟩ := ax_sepJ hM qF 0 (by omega) hSafeQ v₁μ envQ
  have hq_r : ∀ pr : M, Formula.Realize qF (Function.update envQ 0 pr) ↔
      ∃ z η : M, IsPairZ pr z η ∧
        ∃ x u : M, MemZ x v₁ ∧ MemZ u v₁ ∧ IsFlatPairZ z x u ∧
          ∃ ξ y g : M, MemZ ξ γ ∧ PairInZ p x ξ ∧ PairInZ h ξ y ∧ PairInZ F₀ y g ∧ PairInZ g u η := fun pr => by
    simp only [qF, envQ, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      r_isFlatPairF (p := 20) (x := 22) (y := 23) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 3) (a := 22) (b := 24) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 4) (a := 24) (b := 25) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 5) (a := 25) (b := 26) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 26) (a := 23) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update, and_assoc]
  have hq_p : ∀ z η : M, PairInZ q z η ↔
      MemZ z v₁ ∧ MemZ η μ ∧
        ∃ x u : M, MemZ x v₁ ∧ MemZ u v₁ ∧ IsFlatPairZ z x u ∧
          ∃ ξ y g : M, MemZ ξ γ ∧ PairInZ p x ξ ∧ PairInZ h ξ y ∧ PairInZ F₀ y g ∧ PairInZ g u η := fun z η => by
    constructor
    · rintro ⟨pr, hpr, hprq⟩
      obtain ⟨hprC, hprF⟩ := (hq pr).mp hprq
      obtain ⟨z₁, η₁, hz₁, hη₁, hpr₁⟩ := (hv₁μ pr).mp hprC
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr₁
      obtain ⟨z₂, η₂, hpr₂, rest⟩ := (hq_r pr).mp hprF
      obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr₂
      exact ⟨hz₁, hη₁, rest⟩
    · rintro ⟨hz, hη, rest⟩
      obtain ⟨pr, hpr⟩ := exists_kpair hM z η
      exact ⟨pr, hpr, (hq pr).mpr ⟨(hv₁μ pr).mpr ⟨z, η, hz, hη, hpr⟩, (hq_r pr).mpr ⟨z, η, hpr, rest⟩⟩⟩
  have hq_ps : IsPartSurjZ q v₁ μ := by
    refine ⟨fun z η₁ η₂ _ h1 h2 => ?_, fun η hημ => ?_⟩
    · obtain ⟨_, _, x₁, u₁, hx₁, hu₁, hz1, ξ₁, y₁, g₁, hξ₁, hp1, hh1, hF1, hg1⟩ := (hq_p z η₁).mp h1
      obtain ⟨_, _, x₂, u₂, _, _, hz2, ξ₂, y₂, g₂, _, hp2, hh2, hF2, hg2⟩ := (hq_p z η₂).mp h2
      obtain ⟨rfl, rfl⟩ := flatPair_inj hM hw hz1 hz2
      have hξeq : ξ₁ = ξ₂ := hp.1 x₁ ξ₁ ξ₂ hx₁ hp1 hp2
      subst hξeq
      have hyeq : y₁ = y₂ := hh.2 ξ₁ y₁ y₂ hξ₁ hh1 hh2
      subst hyeq
      have hgeq : g₁ = g₂ := hF0_uniq y₁ g₁ g₂ hF1 hF2
      subst hgeq
      obtain ⟨y', hy'θ, hhy'⟩ := hh.1 ξ₁ hξ₁
      have hy₁θ : MemZ y₁ θ := hh.2 ξ₁ y₁ y' hξ₁ hh1 hhy' ▸ hy'θ
      obtain ⟨g', hFg', hps_g, _⟩ := hF0_ex y₁ hy₁θ
      have hg'eq : g₁ = g' := hF0_uniq y₁ g₁ g' hF1 hFg'
      subst hg'eq
      exact hps_g.1 u₁ η₁ η₂ hu₁ hg1 hg2
    · obtain ⟨y, hyU, hηy⟩ := (hμ η).mp hημ
      obtain ⟨ξ, hξγ, hhy⟩ := (hU_m y).mp hyU
      obtain ⟨y', hy'θ, hhy'⟩ := hh.1 ξ hξγ
      have hyθ : MemZ y θ := hh.2 ξ y y' hξγ hhy hhy' ▸ hy'θ
      obtain ⟨x, hxv₁, hpx⟩ := hp.2 ξ hξγ
      obtain ⟨g, hFg, hps_g, _⟩ := hF0_ex y hyθ
      obtain ⟨u, huv₁, hgu⟩ := hps_g.2 η hηy
      obtain ⟨z, hz⟩ := flatPair_ex hM x u
      have hzv₁ : MemZ z v₁ := (flatPair_mem_vat hM hw hs₁O (Or.inl hw_lt_s₁) hv₁ hz).mpr ⟨hxv₁, huv₁⟩
      exact ⟨z, hzv₁, (hq_p z η).mpr ⟨hzv₁, hημ, x, u, hxv₁, huv₁, hz, ξ, y, g, hξγ, hpx, hhy, hFg, hgu⟩⟩
  have hμθ : MemZ μ θ := ord_partSurj_lt_theta hM hμO hθ ⟨q, hq_ps⟩
  obtain ⟨β, hβ⟩ := exists_succ hM μ
  refine ⟨β, hθ_succ μ β hμθ hβ, fun ξ y hξγ hhy => ?_⟩
  have hyU : MemZ y U := (hU_m y).mpr ⟨ξ, hξγ, hhy⟩
  have hy_sub_μ : SubZ y μ := fun t hty => (hμ t).mpr ⟨y, hyU, hty⟩
  obtain ⟨y', hy'θ, hhy'⟩ := hh.1 ξ hξγ
  have hyO : IsOrdZ y := ord_mem hθ.1 (hh.2 ξ y y' hξγ hhy hhy' ▸ hy'θ)
  exact (hβ y).mpr (ord_le_of_sub hM hyO hμO hy_sub_μ)

/-- Step 2: `(j ↾ v₁, j ↾ θ)` is a good pair for `(w, v, v₁, θ, j(F₀))`. -/
private lemma goodPair_j {w ε s₁ v v₁ θ F₀ : M}
    (hw : IsOmegaZ w) (hεO : IsOrdZ ε) (hs₁ : IsSuccZ s₁ ε) (hv : IsVAtZ v ε) (hv₁ : IsVAtZ v₁ s₁)
    (hθO : IsOrdZ θ) (hjv : jApp v = v) (hjv₁ : jApp v₁ = v₁) (hjθ : jApp θ = θ)
    (hcan : ∀ X c : M, MemZ X v₁ →
      (MemZ c (jApp X) ↔
        ∃ a b : M, MemZ a v ∧ MemZ b v ∧
          (∀ d : M, InFlatFamZ a b d → MemZ d X) ∧ InFlatFamZ (jApp a) (jApp b) c))
    (hF0_ex : ∀ α : M, MemZ α θ → ∃ g : M, PairInZ F₀ α g ∧ IsPartSurjZ g v₁ α ∧
      ∀ x ξ : M, PairInZ g x ξ → MemZ x v₁ ∧ MemZ ξ α)
    (hF0_uniq : ∀ α g₁ g₂ : M, PairInZ F₀ α g₁ → PairInZ F₀ α g₂ → g₁ = g₂) :
    ∃ kj lj : M,
      (∀ X Y : M, PairInZ kj X Y ↔ MemZ X v₁ ∧ Y = jApp X) ∧
      (∀ α β : M, PairInZ lj α β ↔ MemZ α θ ∧ β = jApp α) ∧
      IsGoodPairZ kj lj w v v₁ θ (jApp F₀) := by
  let jValF : SFormulaJ := Term.equal (jTerm 0) (Term.var 1)
  have hStepJV : StepSafeJ jValF := bandJ_jEq (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨kj, _, hkj⟩ := ax_graphJ hM jValF hStepJV v₁ (fun _ => v₁) (fun X _ =>
    ⟨jApp X, by simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)],
     fun Y hY => by
       simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
         Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hY
       exact hY.symm⟩)
  have hkj_p : ∀ X Y : M, PairInZ kj X Y ↔ MemZ X v₁ ∧ Y = jApp X := fun X Y => by
    rw [hkj X Y]; refine and_congr_right fun _ => ?_
    simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), eq_comm]
  obtain ⟨lj, _, hlj⟩ := ax_graphJ hM jValF hStepJV θ (fun _ => θ) (fun α _ =>
    ⟨jApp α, by simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)],
     fun β hβ => by
       simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
         Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] at hβ
       exact hβ.symm⟩)
  have hlj_p : ∀ α β : M, PairInZ lj α β ↔ MemZ α θ ∧ β = jApp α := fun α β => by
    rw [hlj α β]; refine and_congr_right fun _ => ?_
    simp only [jValF, Formula.realize_equal, realize_jTerm, Term.realize,
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), eq_comm]
  have hv_sub_v₁ : SubZ v v₁ :=
    vat_mono hM hεO (ord_succ hεO hs₁) (Or.inl ((hs₁ ε).mpr (Or.inr rfl))) hv hv₁
  refine ⟨kj, lj, hkj_p, hlj_p, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `IsCanonExtFunZ kj v v₁`
    refine ⟨⟨fun X hX => ⟨jApp X, hjv₁ ▸ (j_mem hM X v₁).mp hX, (hkj_p X (jApp X)).mpr ⟨hX, rfl⟩⟩,
             fun X Y₁ Y₂ _ h1 h2 => ((hkj_p X Y₁).mp h1).2.trans ((hkj_p X Y₂).mp h2).2.symm⟩,
            fun a b hav hab => ((hkj_p a b).mp hab).2.symm ▸ (hjv ▸ (j_mem hM a v).mp hav),
            fun X Y c hXv hXY => ?_⟩
    have hYeq : Y = jApp X := ((hkj_p X Y).mp hXY).2
    subst hYeq
    rw [hcan X c hXv]
    constructor
    · rintro ⟨a, b, hav, hbv, hsub, hfam⟩
      exact ⟨a, b, jApp a, jApp b, hav, hbv,
        (hkj_p a (jApp a)).mpr ⟨hv_sub_v₁ a hav, rfl⟩,
        (hkj_p b (jApp b)).mpr ⟨hv_sub_v₁ b hbv, rfl⟩, hsub, hfam⟩
    · rintro ⟨a, b, a', b', hav, hbv, ha', hb', hsub, hfam⟩
      have ha'eq : a' = jApp a := ((hkj_p a a').mp ha').2
      have hb'eq : b' = jApp b := ((hkj_p b b').mp hb').2
      exact ⟨a, b, hav, hbv, hsub, ha'eq ▸ hb'eq ▸ hfam⟩
  · -- Clause 2a: `IsFunZ lj θ θ`
    exact ⟨fun α hα => ⟨jApp α, hjθ ▸ (j_mem hM α θ).mp hα, (hlj_p α (jApp α)).mpr ⟨hα, rfl⟩⟩,
           fun α β₁ β₂ _ h1 h2 => ((hlj_p α β₁).mp h1).2.trans ((hlj_p α β₂).mp h2).2.symm⟩
  · -- Clause 2b: `IsStrictIncZ lj θ`
    intro α β α' β' _ _ hαβ h1 h2
    rw [((hlj_p α α').mp h1).2, ((hlj_p β β').mp h2).2]
    exact (j_mem hM α β).mp hαβ
  · -- Clause 2c: `IsOmegaContZ lj w θ`
    intro s μ ν hsFun _ hμ hν hμθ
    refine (hlj_p μ ν).mpr ⟨hμθ, ?_⟩
    -- Push `hμ` across `j` to see `jApp μ = ν`!
    let unF : SFormula := all 10 (mem 10 0 ⇔ ex 11 (ex 12 (mem 11 1 ⊓ pairIn 2 11 12 ⊓ mem 10 12)))
    have hun_r : ∀ env' : ℕ → M, Formula.Realize unF env' ↔
        ∀ z : M, MemZ z (env' 0) ↔ ∃ n y : M, MemZ n (env' 1) ∧ PairInZ (env' 2) n y ∧ MemZ z y := fun env' => by
      simp only [unF, realize_all, Formula.realize_iff, realize_ex, Formula.realize_inf, realize_mem,
        r_pairIn (f := 2) (a := 11) (b := 12) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), Function.update_of_ne (by omega : (1 : ℕ) ≠ 11),
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 12),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 10), Function.update_of_ne (by omega : (2 : ℕ) ≠ 11),
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 12),
        Function.update_of_ne (by omega : (10 : ℕ) ≠ 11), Function.update_of_ne (by omega : (10 : ℕ) ≠ 12),
        Function.update_of_ne (by omega : (11 : ℕ) ≠ 12), and_assoc]
    let vU : ℕ → M := Function.update (Function.update (fun _ => s) 0 μ) 1 w
    have hjμ := (hun_r (jApp ∘ vU)).mp ((ax_elem hM unF vU).mp ((hun_r vU).mpr (by simpa [vU] using hμ)))
    simp only [vU, Function.comp, Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), j_omega hM hw] at hjμ
    have hjsFun : IsFunZ (jApp s) w θ := by
      have h := (j_fun hM s w θ).mp hsFun
      rwa [j_omega hM hw, hjθ] at h
    refine ax_ext hM ν (jApp μ) fun z => ?_
    rw [hν z, hjμ z]
    constructor
    · rintro ⟨n, y, y', hnw, hsny, hly, hzy'⟩
      have hy'eq : y' = jApp y := ((hlj_p y y').mp hly).2
      subst hy'eq
      have hjn : jApp n = n := j_fixes_omega hM hw n hnw
      exact ⟨n, jApp y, hnw, hjn ▸ (j_pairIn hM s n y).mp hsny, hzy'⟩
    · rintro ⟨n, y', hnw, hjsny', hzy'⟩
      obtain ⟨y, hyθ, hsny⟩ := hsFun.1 n hnw
      have hjn : jApp n = n := j_fixes_omega hM hw n hnw
      have hjs_jy : PairInZ (jApp s) n (jApp y) := hjn ▸ (j_pairIn hM s n y).mp hsny
      have hy'eq : y' = jApp y := hjsFun.2 n y' (jApp y) hnw hjsny' hjs_jy
      subst hy'eq
      exact ⟨n, y, jApp y, hnw, hsny, (hlj_p y (jApp y)).mpr ⟨hyθ, rfl⟩, hzy'⟩
  · -- Clause 3: `IsFixPtEqZ kj lj v₁ θ (jApp F₀)`
    -- First push uniqueness of `F₀` across `j`!
    have hjF0_uniq : ∀ α g₁ g₂ : M, PairInZ (jApp F₀) α g₁ → PairInZ (jApp F₀) α g₂ → g₁ = g₂ := by
      let uniqF : SFormula := all 10 (all 11 (all 12
        ((pairIn 0 10 11 ⊓ pairIn 0 10 12) ⟹ eq 11 12)))
      have hu_r : ∀ env' : ℕ → M, Formula.Realize uniqF env' ↔
          ∀ α g₁ g₂ : M, PairInZ (env' 0) α g₁ → PairInZ (env' 0) α g₂ → g₁ = g₂ := fun env' => by
        simp only [uniqF, realize_all, Formula.realize_imp, Formula.realize_inf, realize_eq,
          r_pairIn (f := 0) (a := 10) (b := 11) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 0) (a := 10) (b := 12) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 11), Function.update_of_ne (by omega : (0 : ℕ) ≠ 12),
          Function.update_of_ne (by omega : (10 : ℕ) ≠ 11), Function.update_of_ne (by omega : (10 : ℕ) ≠ 12),
          Function.update_of_ne (by omega : (11 : ℕ) ≠ 12), and_imp]
      have h := (hu_r (jApp ∘ fun _ => F₀)).mp ((ax_elem hM uniqF (fun _ => F₀)).mp ((hu_r (fun _ => F₀)).mpr hF0_uniq))
      simpa [Function.comp] using h
    intro α hαθ hlαα ζ hζθ
    have hjα : jApp α = α := ((hlj_p α α).mp hlαα).2.symm
    obtain ⟨g₀, hF₀g₀, hps_g₀, hclean_g₀⟩ := hF0_ex α hαθ
    have hjFg₀ : PairInZ (jApp F₀) α (jApp g₀) := hjα ▸ (j_pairIn hM F₀ α g₀).mp hF₀g₀
    have hjps_g₀ : IsPartSurjZ (jApp g₀) v₁ α := by
      let vq : ℕ → M := Function.update (Function.update (fun _ => α) 0 g₀) 1 v₁
      have h1 := (ax_elem hM (isPartSurjF 0 1 2) vq).mp
        ((r_isPartSurjF (M := M) vq (q := 0) (X := 1) (β := 2)
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).mpr (by simpa [vq] using hps_g₀))
      have h2 := (r_isPartSurjF (M := M) (jApp ∘ vq) (q := 0) (X := 1) (β := 2)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).mp h1
      simpa [vq, Function.comp, hjv₁, hjα] using h2
    constructor
    · rintro ⟨ξ, hξα, hlξζ⟩
      have hζeq : ζ = jApp ξ := ((hlj_p ξ ζ).mp hlξζ).2
      obtain ⟨x, hxv₁, hg₀xξ⟩ := hps_g₀.2 ξ hξα
      exact ⟨x, jApp x, jApp g₀, hxv₁, (hkj_p x (jApp x)).mpr ⟨hxv₁, rfl⟩, hjFg₀,
        hζeq.symm ▸ (j_pairIn hM g₀ x ξ).mp hg₀xξ⟩
    · rintro ⟨x, y, g, hxv₁, hkxy, hjFg, hgyζ⟩
      have hyeq : y = jApp x := ((hkj_p x y).mp hkxy).2
      subst hyeq
      have hgeq : g = jApp g₀ := hjF0_uniq α g (jApp g₀) hjFg hjFg₀
      subst hgeq
      -- Use elementarity on `∃ ξ', PairInZ g₀ x ξ'`!
      let exValF : SFormula := ex 10 (pairIn 0 1 10)
      have hex_r : ∀ env' : ℕ → M, Formula.Realize exValF env' ↔ ∃ ξ' : M, PairInZ (env' 0) (env' 1) ξ' := fun env' => by
        simp only [exValF, realize_ex,
          r_pairIn (f := 0) (a := 1) (b := 10) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 10),
          Function.update_of_ne (by omega : (1 : ℕ) ≠ 10)]
      let vE : ℕ → M := Function.update (fun _ => x) 0 g₀
      have hex_j : Formula.Realize exValF (jApp ∘ vE) := (hex_r (jApp ∘ vE)).mpr ⟨ζ, by simpa [vE, Function.comp] using hgyζ⟩
      obtain ⟨ξ', hg₀xξ'⟩ := (hex_r vE).mp ((ax_elem hM exValF vE).mpr hex_j)
      simp only [vE, Function.update_self, Function.update_of_ne (by omega : (1 : ℕ) ≠ 0)] at hg₀xξ'
      have hξ'α : MemZ ξ' α := (hclean_g₀ x ξ' hg₀xξ').2
      have hjx_v₁ : MemZ (jApp x) v₁ := hjv₁ ▸ (j_mem hM x v₁).mp hxv₁
      have hjξ'_eq : jApp ξ' = ζ := hjps_g₀.1 (jApp x) (jApp ξ') ζ hjx_v₁ ((j_pairIn hM g₀ x ξ').mp hg₀xξ') hgyζ
      exact ⟨ξ', hξ'α, (hlj_p ξ' ζ).mpr ⟨hθO.1 α hαθ ξ' hξ'α, hjξ'_eq.symm⟩⟩

/-- Every strictly `∈`-increasing function `l : θ → θ` on an ordinal satisfies `x ≤ l(x)`. -/
private lemma strictInc_ge_self {θ l : M} (hθO : IsOrdZ θ) (hlFun : IsFunZ l θ θ)
    (hlInc : IsStrictIncZ l θ) :
    ∀ x y : M, MemZ x θ → PairInZ l x y → (MemZ x y ∨ x = y) := by
  let badF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 20 0)
  have hSafeB : SafeJ badF :=
    bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
  obtain ⟨X, hX⟩ := ax_sepJ hM badF 0 (by omega) hSafeB θ (Function.update (fun _ => l) 1 l)
  have hX_m : ∀ x : M, MemZ x X ↔ MemZ x θ ∧ ∃ y : M, PairInZ l x y ∧ MemZ y x := fun x => by
    rw [hX x]; refine and_congr_right fun _ => ?_
    simp only [badF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update]
  intro x y hxθ hlxy
  obtain ⟨y', hy'θ, hlxy'⟩ := hlFun.1 x hxθ
  have hyθ : MemZ y θ := hlFun.2 x y y' hxθ hlxy hlxy' ▸ hy'θ
  rcases ord_trichotomy hM (ord_mem hθO hxθ) (ord_mem hθO hyθ) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    obtain ⟨m, hmX, hmin⟩ := ax_found hM X ⟨x, (hX_m x).mpr ⟨hxθ, y, hlxy, hgt⟩⟩
    obtain ⟨hmθ, y₁, hlm, hy₁m⟩ := (hX_m m).mp hmX
    have hy₁θ : MemZ y₁ θ := hθO.1 m hmθ y₁ hy₁m
    obtain ⟨z, _, hly₁⟩ := hlFun.1 y₁ hy₁θ
    have hzy₁ : MemZ z y₁ := hlInc y₁ m z y₁ hy₁θ hmθ hy₁m hly₁ hlm
    exact hmin y₁ ⟨hy₁m, (hX_m y₁).mpr ⟨hy₁θ, z, hly₁, hzy₁⟩⟩

/-- If `s : w → θ` satisfies `s(n) < s(n + 1)` for every `n ∈ w`, then `s` is strictly increasing on `w`. -/
private lemma omega_seq_strictInc {w θ s : M} (hw : IsOmegaZ w) (hθO : IsOrdZ θ)
    (hsFun : IsFunZ s w θ)
    (hstep : ∀ n sn y y' : M, MemZ n w → IsSuccZ sn n → PairInZ s n y → PairInZ s sn y' → MemZ y y') :
    IsStrictIncZ s w := by
  let incF : SFormulaJ :=
    allJ 20 (allJ 21 (allJ 22 ((memJ 20 0 ⊓ incl.onBoundedFormula (pairIn 1 20 21) ⊓
      incl.onBoundedFormula (pairIn 1 0 22)) ⟹ memJ 21 22)))
  have hSafeInc : SafeJ incF :=
    bandJ_allJ (bandJ_allJ (bandJ_allJ (bandJ_imp (bandJ_inf (bandJ_inf
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
      (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))))
  let envI : ℕ → M := Function.update (fun _ => s) 1 s
  have hinc_r : ∀ m : M, Formula.Realize incF (Function.update envI 0 m) ↔
      ∀ n yn ym : M, MemZ n m → PairInZ s n yn → PairInZ s m ym → MemZ yn ym := fun m => by
    simp only [incF, envI, realize_allJ, Formula.realize_imp, Formula.realize_inf, realize_memJ,
      realize_onBoundedFormula_formula,
      r_pairIn (f := 1) (a := 20) (b := 21) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 1) (a := 0) (b := 22) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update, and_imp]
  have hall := omega_indJ hM hw incF 0 (by omega) hSafeInc envI
    (fun e he => (hinc_r e).mpr fun n _ _ hne _ _ => absurd hne (he n))
    (fun m sm hmw hsm ih => (hinc_r sm).mpr fun n yn ysm hnsm hsn hssm => by
      obtain ⟨ym, _, hsm_val⟩ := hsFun.1 m hmw
      have hym_lt : MemZ ym ysm := hstep m sm ym ysm hmw hsm hsm_val hssm
      rcases (hsm n).mp hnsm with hnm | rfl
      · have hyn_lt : MemZ yn ym := (hinc_r m).mp ih n yn ym hnm hsn hsm_val
        obtain ⟨_, hsmw⟩ := hw.1.2 m hmw
        obtain ⟨ysm', hysm'θ, hssm'⟩ := hsFun.1 sm (succ_uniq hM hsm (Classical.choose_spec (hw.1.2 m hmw)).1 ▸ (Classical.choose_spec (hw.1.2 m hmw)).2)
        have hysmO : IsOrdZ ysm := ord_mem hθO (hsFun.2 sm ysm ysm' (succ_uniq hM hsm (Classical.choose_spec (hw.1.2 m hmw)).1 ▸ (Classical.choose_spec (hw.1.2 m hmw)).2) hssm hssm' ▸ hysm'θ)
        exact hysmO.1 ym hym_lt yn hyn_lt
      · exact (hsFun.2 n yn ym hmw hsn hsm_val).symm ▸ hym_lt)
  intro n m yn ym _ hmw hnm hsn hsm
  exact (hinc_r m).mp (hall m hmw) n yn ym hnm hsn hsm

/-- Step 3a-3c: Any two good pairs `(k₀, l₀)` and `(k₁, l₁)` for the same `F₀` that agree on `v`
have the exact same range `ran(l₀) = ran(l₁)` below `θ`. -/
private lemma goodPair_ran_uniq {w v v₁ θ F₀ k₀ l₀ k₁ l₁ : M}
    (hw : IsOmegaZ w) (hθO : IsOrdZ θ) (hwθ : MemZ w θ)
    (hθ_succ : ∀ μ s : M, MemZ μ θ → IsSuccZ s μ → MemZ s θ)
    (hθ_reg : ∀ γ : M, MemZ γ θ → HasCfGtZ θ γ)
    (hg0 : IsGoodPairZ k₀ l₀ w v v₁ θ F₀) (hg1 : IsGoodPairZ k₁ l₁ w v v₁ θ F₀)
    (hagree : ∀ a b : M, MemZ a v → (PairInZ k₀ a b ↔ PairInZ k₁ a b)) :
    ∀ ζ : M, MemZ ζ θ →
      ((∃ ξ : M, MemZ ξ θ ∧ PairInZ l₀ ξ ζ) ↔ (∃ ξ : M, MemZ ξ θ ∧ PairInZ l₁ ξ ζ)) := by
  -- 3a: `k₀` and `k₁` agree on all of `v₁` via canonical extension!
  have hk_eq : ∀ X Y : M, MemZ X v₁ → (PairInZ k₀ X Y ↔ PairInZ k₁ X Y) := by
    have hval_eq : ∀ X Y₀ Y₁ : M, MemZ X v₁ → PairInZ k₀ X Y₀ → PairInZ k₁ X Y₁ → Y₀ = Y₁ := by
      intro X Y₀ Y₁ hXv₁ h0 h1
      refine ax_ext hM Y₀ Y₁ fun c => ?_
      rw [hg0.1.2.2 X Y₀ c hXv₁ h0, hg1.1.2.2 X Y₁ c hXv₁ h1]
      refine exists_congr fun a => exists_congr fun b => exists_congr fun a' => exists_congr fun b' => ?_
      exact and_congr_right fun hav => and_congr_right fun hbv =>
        and_congr (hagree a a' hav) (and_congr (hagree b b' hbv) Iff.rfl)
    intro X Y hXv₁
    constructor
    · intro h0
      obtain ⟨Y₁, _, h1⟩ := hg1.1.1.1 X hXv₁
      exact (hval_eq X Y Y₁ hXv₁ h0 h1).symm ▸ h1
    · intro h1
      obtain ⟨Y₀, _, h0⟩ := hg0.1.1.1 X hXv₁
      exact (hval_eq X Y₀ Y hXv₁ h0 h1) ▸ h0
  -- 3b: Common fixed points of `l₀` and `l₁` are unbounded in `θ`!
  have hfix : ∀ γ : M, MemZ γ θ → ∃ α : M, MemZ α θ ∧ MemZ γ α ∧ PairInZ l₀ α α ∧ PairInZ l₁ α α := by
    intro γ hγθ
    let StepCond (x y : M) : Prop :=
      ∃ a b m : M, PairInZ l₀ x a ∧ PairInZ l₁ x b ∧
        (m = x ∨ m = a ∨ m = b) ∧ (MemZ x m ∨ x = m) ∧ (MemZ a m ∨ a = m) ∧ (MemZ b m ∨ b = m) ∧
        IsSuccZ y m
    have hstep_ex : ∀ x : M, MemZ x θ → ∃ y : M, MemZ y θ ∧ StepCond x y := by
      intro x hxθ
      obtain ⟨a, haθ, h0⟩ := hg0.2.1.1 x hxθ
      obtain ⟨b, hbθ, h1⟩ := hg1.2.1.1 x hxθ
      obtain ⟨m₁, hm₁O, hm₁eq, hxm₁, ham₁⟩ := ord_max hM (ord_mem hθO hxθ) (ord_mem hθO haθ)
      obtain ⟨m, hmO, hmeq, hm₁m, hbm⟩ := ord_max hM hm₁O (ord_mem hθO hbθ)
      have hmθ : MemZ m θ := by
        rcases hmeq with rfl | rfl
        · rcases hm₁eq with rfl | rfl; exact hxθ; exact haθ
        · exact hbθ
      have hmeq3 : m = x ∨ m = a ∨ m = b := by
        rcases hmeq with rfl | rfl
        · rcases hm₁eq with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hxm : MemZ x m ∨ x = m := by
        rcases hxm₁ with h1' | rfl
        · rcases hm₁m with h2' | rfl; exact Or.inl (hmO.1 m₁ h2' x h1'); exact Or.inl h1'
        · exact hm₁m
      have ham : MemZ a m ∨ a = m := by
        rcases ham₁ with h1' | rfl
        · rcases hm₁m with h2' | rfl; exact Or.inl (hmO.1 m₁ h2' a h1'); exact Or.inl h1'
        · exact hm₁m
      obtain ⟨y, hy⟩ := exists_succ hM m
      exact ⟨y, hθ_succ m y hmθ hy, a, b, m, h0, h1, hmeq3, hxm, ham, hbm, hy⟩
    have hstep_uniq : ∀ x y₁ y₂ : M, MemZ x θ → StepCond x y₁ → StepCond x y₂ → y₁ = y₂ := by
      rintro x y₁ y₂ hxθ ⟨a₁, b₁, m₁, h01, h11, hme1, hx1, ha1, hb1, hy1⟩
        ⟨a₂, b₂, m₂, h02, h12, hme2, hx2, ha2, hb2, hy2⟩
      have haeq : a₁ = a₂ := hg0.2.1.2 x a₁ a₂ hxθ h01 h02
      have hbeq : b₁ = b₂ := hg1.2.1.2 x b₁ b₂ hxθ h11 h12
      subst haeq; subst hbeq
      have h12' : MemZ m₁ m₂ ∨ m₁ = m₂ := by
        rcases hme1 with rfl | rfl | rfl; exact hx2; exact ha2; exact hb2
      have h21' : MemZ m₂ m₁ ∨ m₂ = m₁ := by
        rcases hme2 with rfl | rfl | rfl; exact hx1; exact ha1; exact hb1
      have hmeq : m₁ = m₂ := by
        rcases h12' with hlt | heq
        · rcases h21' with hgt | heq2; exact absurd hgt (fun h => mem_asymm hM hlt h); exact heq2.symm
        · exact heq
      subst hmeq
      exact succ_uniq hM hy1 hy2
    classical
    let stepFn : M → M := fun x => if hx : MemZ x θ then Classical.choose (hstep_ex x hx) else x
    have hstep_spec : ∀ x : M, MemZ x θ → MemZ (stepFn x) θ ∧ StepCond x (stepFn x) := fun x hx => by
      simp only [stepFn, dif_pos hx]; exact Classical.choose_spec (hstep_ex x hx)
    -- Pure `{∈}` step formula for `omega_recJ` (`23` = input, `24` = output, `30` = `θ`, `31` = `l₀`, `32` = `l₁`)!
    let stepCondF : SFormula :=
      ex 2230 (ex 2231 (ex 2232
        (pairIn 31 23 2230 ⊓ pairIn 32 23 2231 ⊓
         (eq 2232 23 ⊔ eq 2232 2230 ⊔ eq 2232 2231) ⊓
         (mem 23 2232 ⊔ eq 23 2232) ⊓ (mem 2230 2232 ⊔ eq 2230 2232) ⊓ (mem 2231 2232 ⊔ eq 2231 2232) ⊓
         isSucc 24 2232)))
    let stepF : SFormulaJ :=
      incl.onBoundedFormula ((mem 23 30 ⊓ stepCondF) ⊔ (∼(mem 23 30) ⊓ eq 24 23))
    have hStepSafe : StepSafeJ stepF :=
      bandJ_of_band (band_sup
        (band_inf (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (band_ex (band_ex (band_ex (band_inf (band_inf (band_inf (band_inf (band_inf (band_inf
            (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)))
            (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega))))
            (band_sup (band_sup (band_eq (Or.inr (by omega)) (Or.inl (by omega)))
              (band_eq (Or.inr (by omega)) (Or.inr (by omega))))
              (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))
            (band_sup (band_mem (Or.inl (by omega)) (Or.inr (by omega))) (band_eq (Or.inl (by omega)) (Or.inr (by omega)))))
            (band_sup (band_mem (Or.inr (by omega)) (Or.inr (by omega))) (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))
            (band_sup (band_mem (Or.inr (by omega)) (Or.inr (by omega))) (band_eq (Or.inr (by omega)) (Or.inr (by omega)))))
            (band_isSucc (Or.inl (by omega)) (Or.inr (by omega))))))))
        (band_inf (band_not (band_mem (Or.inl (by omega)) (Or.inl (by omega))))
          (band_eq (Or.inl (by omega)) (Or.inl (by omega)))))
    let envRec : ℕ → M := Function.update (Function.update (Function.update (fun _ => l₁) 30 θ) 31 l₀) 32 l₁
    have hstep_r : ∀ (env' : ℕ → M) (y₁ y₂ : M),
        (∀ k : ℕ, 30 ≤ k → k < 100 → env' k = envRec k) →
        (Formula.Realize stepF (Function.update (Function.update env' 23 y₁) 24 y₂) ↔ y₂ = stepFn y₁) := by
      intro env' y₁ y₂ hagree'
      have h30 : env' 30 = θ := by rw [hagree' 30 (by omega) (by omega)]; simp [envRec]
      have h31 : env' 31 = l₀ := by rw [hagree' 31 (by omega) (by omega)]; simp [envRec]
      have h32 : env' 32 = l₁ := by rw [hagree' 32 (by omega) (by omega)]; simp [envRec]
      have hsc_r : Formula.Realize stepCondF (Function.update (Function.update env' 23 y₁) 24 y₂) ↔ StepCond y₁ y₂ := by
        simp only [stepCondF, StepCond, realize_ex, Formula.realize_inf, Formula.realize_sup,
          realize_mem, realize_eq,
          r_pairIn (f := 31) (a := 23) (b := 2230) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_pairIn (f := 32) (a := 23) (b := 2231) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
          r_isSucc (s := 24) (z := 2232) _ (by omega) (by omega),
          Function.update_self,
          Function.update_of_ne (by omega : (23 : ℕ) ≠ 24), Function.update_of_ne (by omega : (23 : ℕ) ≠ 2230),
          Function.update_of_ne (by omega : (23 : ℕ) ≠ 2231), Function.update_of_ne (by omega : (23 : ℕ) ≠ 2232),
          Function.update_of_ne (by omega : (24 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (24 : ℕ) ≠ 2231),
          Function.update_of_ne (by omega : (24 : ℕ) ≠ 2232),
          Function.update_of_ne (by omega : (31 : ℕ) ≠ 23), Function.update_of_ne (by omega : (31 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (31 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (31 : ℕ) ≠ 2231),
          Function.update_of_ne (by omega : (31 : ℕ) ≠ 2232),
          Function.update_of_ne (by omega : (32 : ℕ) ≠ 23), Function.update_of_ne (by omega : (32 : ℕ) ≠ 24),
          Function.update_of_ne (by omega : (32 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (32 : ℕ) ≠ 2231),
          Function.update_of_ne (by omega : (32 : ℕ) ≠ 2232),
          Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2231), Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2232),
          Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2232),
          h31, h32, or_assoc, and_assoc]
      simp only [stepF, realize_onBoundedFormula_formula, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, realize_mem, realize_eq, hsc_r,
        Function.update_self, Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (30 : ℕ) ≠ 23), Function.update_of_ne (by omega : (30 : ℕ) ≠ 24), h30]
      by_cases hx : MemZ y₁ θ
      · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => hstep_uniq y₁ y₂ (stepFn y₁) hx h (hstep_spec y₁ hx).2,
               fun h => h ▸ (hstep_spec y₁ hx).2⟩
      · simp only [hx, false_and, not_false_eq_true, true_and, false_or, stepFn, dif_neg hx]
    obtain ⟨s, hs_ex, hs_uniq, hs_0, hs_step⟩ := omega_recJ hM hw stepF hStepSafe envRec stepFn hstep_r γ
    -- Show `∀ n ∈ w, ∀ y, PairInZ s n y → MemZ y θ` by `omega_indJ`!
    have hs_in_θ : ∀ n : M, MemZ n w → ∀ y : M, PairInZ s n y → MemZ y θ := by
      let inTF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ memJ 20 2)
      have hSafeIT : SafeJ inTF :=
        bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      let envIT : ℕ → M := Function.update (Function.update (fun _ => θ) 1 s) 2 θ
      have hit_r : ∀ n : M, Formula.Realize inTF (Function.update envIT 0 n) ↔
          ∀ y : M, PairInZ s n y → MemZ y θ := fun n => by
        simp only [inTF, envIT, realize_allJ, Formula.realize_imp, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update]
      intro n hnw
      exact (hit_r n).mp (omega_indJ hM hw inTF 0 (by omega) hSafeIT envIT
        (fun e he => (hit_r e).mpr fun y hsy =>
          (hs_uniq e y γ (by obtain ⟨e', he', he'w⟩ := hw.1.1; exact emp_uniq hM he he' ▸ he'w) hsy (hs_0 e he)).symm ▸ hγθ)
        (fun m sm hmw hsm ih => (hit_r sm).mpr fun y hsmy => by
          obtain ⟨ym, hsm_val⟩ := hs_ex m hmw
          have hymθ : MemZ ym θ := (hit_r m).mp ih ym hsm_val
          have hyeq : y = stepFn ym := hs_step m sm ym y hmw hsm hsm_val hsmy
          exact hyeq.symm ▸ (hstep_spec ym hymθ).1)
        n hnw)
    have hsFun : IsFunZ s w θ :=
      ⟨fun n hnw => let ⟨y, hsy⟩ := hs_ex n hnw; ⟨y, hs_in_θ n hnw y hsy, hsy⟩, hs_uniq⟩
    have hs_step_lt : ∀ n sn y y' : M, MemZ n w → IsSuccZ sn n → PairInZ s n y → PairInZ s sn y' → MemZ y y' := by
      intro n sn y y' hnw hsn hsy hsy'
      have hyθ : MemZ y θ := hs_in_θ n hnw y hsy
      have hy'eq : y' = stepFn y := hs_step n sn y y' hnw hsn hsy hsy'
      obtain ⟨_, _, m, _, _, _, hxm, _, _, hsucc⟩ := hy'eq ▸ (hstep_spec y hyθ).2
      exact (hsucc y).mpr hxm
    have hsInc : IsStrictIncZ s w := omega_seq_strictInc hM hw hθO hsFun hs_step_lt
    -- Take `α = ⋃ {y | ∃ n ∈ w, PairInZ s n y}`!
    let sImgF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepSI : StepSafeJ sImgF := bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨U, hU⟩ := ax_repl_exactJ hM sImgF hStepSI w (Function.update (fun _ => s) 2 s) (fun n hnw => by
      obtain ⟨y, _, hsy⟩ := hsFun.1 n hnw
      refine ⟨y, ?_, fun y' hy' => hsFun.2 n y' y hnw ?_ hsy⟩
      · simp only [sImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simpa [Function.update] using hsy
      · simp only [sImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hy'
        simpa [Function.update] using hy')
    have hU_m : ∀ y : M, MemZ y U ↔ ∃ n : M, MemZ n w ∧ PairInZ s n y := fun y => by
      rw [hU y]; refine exists_congr fun n => and_congr_right fun _ => ?_
      simp only [sImgF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    obtain ⟨α, hα⟩ := ax_union hM U
    have hα_m : ∀ z : M, MemZ z α ↔ ∃ n y : M, MemZ n w ∧ PairInZ s n y ∧ MemZ z y := fun z => by
      rw [hα z]
      constructor
      · rintro ⟨y, hyU, hzy⟩; obtain ⟨n, hnw, hsn⟩ := (hU_m y).mp hyU; exact ⟨n, y, hnw, hsn, hzy⟩
      · rintro ⟨n, y, hnw, hsn, hzy⟩; exact ⟨y, (hU_m y).mpr ⟨n, hnw, hsn⟩, hzy⟩
    have hαO : IsOrdZ α := ord_union (fun y hyU => by
      obtain ⟨n, hnw, hsn⟩ := (hU_m y).mp hyU; exact ord_mem hθO (hs_in_θ n hnw y hsn)) hα
    obtain ⟨bd, hbdθ, hbd⟩ := hθ_reg w hwθ s hsFun
    have hα_sub_bd : SubZ α bd := by
      intro z hzα
      obtain ⟨n, y, hnw, hsn, hzy⟩ := (hα_m z).mp hzα
      exact (ord_mem hθO hbdθ).1 y (hbd n y hnw hsn) z hzy
    have hαθ : MemZ α θ := by
      rcases ord_le_of_sub hM hαO (ord_mem hθO hbdθ) hα_sub_bd with hlt | rfl
      · exact hθO.1 bd hbdθ α hlt
      · exact hbdθ
    have hγα : MemZ γ α := by
      obtain ⟨e, he, hew⟩ := hw.1.1
      obtain ⟨se, hse, hsew⟩ := hw.1.2 e hew
      obtain ⟨y1, _, hsy1⟩ := hsFun.1 se hsew
      exact (hα_m γ).mpr ⟨se, y1, hsew, hsy1, hs_step_lt e se γ y1 hew hse (hs_0 e he) hsy1⟩
    -- Prove `PairInZ l₀ α α` and `PairInZ l₁ α α` by `IsOmegaContZ`!
    have hl0α : PairInZ l₀ α α := by
      refine hg0.2.2.2.1 s α α hsFun hsInc hα_m (fun z => ?_) hαθ
      rw [hα_m z]
      constructor
      · rintro ⟨n, y, hnw, hsn, hzy⟩
        have hyθ : MemZ y θ := hs_in_θ n hnw y hsn
        obtain ⟨y', hy'θ, hly⟩ := hg0.2.1.1 y hyθ
        have hle : MemZ y y' ∨ y = y' := strictInc_ge_self hM hθO hg0.2.1 hg0.2.2.1 y y' hyθ hly
        refine ⟨n, y, y', hnw, hsn, hly, ?_⟩
        rcases hle with hlt | rfl
        · exact (ord_mem hθO hy'θ).1 y hlt z hzy
        · exact hzy
      · rintro ⟨n, y, y', hnw, hsn, hly, hzy'⟩
        have hyθ : MemZ y θ := hs_in_θ n hnw y hsn
        obtain ⟨sn, hsn_s, hsnw⟩ := hw.1.2 n hnw
        obtain ⟨ysn, hysnθ, hssny⟩ := hsFun.1 sn hsnw
        have hysneq : ysn = stepFn y := hs_step n sn y ysn hnw hsn_s hsn hssny
        obtain ⟨a, _, m, h0a, _, _, _, ham, _, hsucc⟩ := hysneq ▸ (hstep_spec y hyθ).2
        have hy'eq : y' = a := hg0.2.1.2 y y' a hyθ hly h0a
        subst hy'eq
        have hy'_lt_ysn : MemZ y' ysn := (hsucc y').mpr ham
        exact ⟨sn, ysn, hsnw, hssny, (ord_mem hθO hysnθ).1 y' hy'_lt_ysn z hzy'⟩
    have hl1α : PairInZ l₁ α α := by
      refine hg1.2.2.2.1 s α α hsFun hsInc hα_m (fun z => ?_) hαθ
      rw [hα_m z]
      constructor
      · rintro ⟨n, y, hnw, hsn, hzy⟩
        have hyθ : MemZ y θ := hs_in_θ n hnw y hsn
        obtain ⟨y', hy'θ, hly⟩ := hg1.2.1.1 y hyθ
        have hle : MemZ y y' ∨ y = y' := strictInc_ge_self hM hθO hg1.2.1 hg1.2.2.1 y y' hyθ hly
        refine ⟨n, y, y', hnw, hsn, hly, ?_⟩
        rcases hle with hlt | rfl
        · exact (ord_mem hθO hy'θ).1 y hlt z hzy
        · exact hzy
      · rintro ⟨n, y, y', hnw, hsn, hly, hzy'⟩
        have hyθ : MemZ y θ := hs_in_θ n hnw y hsn
        obtain ⟨sn, hsn_s, hsnw⟩ := hw.1.2 n hnw
        obtain ⟨ysn, hysnθ, hssny⟩ := hsFun.1 sn hsnw
        have hysneq : ysn = stepFn y := hs_step n sn y ysn hnw hsn_s hsn hssny
        obtain ⟨_, b, m, _, h1b, _, _, _, hbm, hsucc⟩ := hysneq ▸ (hstep_spec y hyθ).2
        have hy'eq : y' = b := hg1.2.1.2 y y' b hyθ hly h1b
        subst hy'eq
        have hy'_lt_ysn : MemZ y' ysn := (hsucc y').mpr hbm
        exact ⟨sn, ysn, hsnw, hssny, (ord_mem hθO hysnθ).1 y' hy'_lt_ysn z hzy'⟩
    exact ⟨α, hαθ, hγα, hl0α, hl1α⟩
  -- 3c: Compare `ran(l₀)` and `ran(l₁)` at `ζ ∈ θ` via a common fixed point `α > ζ`!
  intro ζ hζθ
  obtain ⟨α, hαθ, hζα, hl0α, hl1α⟩ := hfix ζ hζθ
  have hbelow : ∀ {l : M}, IsFunZ l θ θ → IsStrictIncZ l θ → PairInZ l α α →
      ((∃ ξ : M, MemZ ξ θ ∧ PairInZ l ξ ζ) ↔ (∃ ξ : M, MemZ ξ α ∧ PairInZ l ξ ζ)) := by
    intro l hlFun hlInc hlα
    constructor
    · rintro ⟨ξ, hξθ, hlξζ⟩
      rcases ord_trichotomy hM (ord_mem hθO hξθ) (ord_mem hθO hαθ) with hlt | rfl | hgt
      · exact ⟨ξ, hlt, hlξζ⟩
      · exact absurd (hlFun.2 ξ ζ ξ hξθ hlξζ hlα ▸ hζα) (mem_irrefl hM ξ)
      · exact absurd (hlInc α ξ α ζ hαθ hξθ hgt hlα hlξζ) (fun h => mem_asymm hM hζα h)
    · rintro ⟨ξ, hξα, hlξζ⟩; exact ⟨ξ, hθO.1 α hαθ ξ hξα, hlξζ⟩
  rw [hbelow hg0.2.1 hg0.2.2.1 hl0α, hbelow hg1.2.1 hg1.2.2.1 hl1α,
      hg0.2.2.2.2 α hαθ hl0α ζ hζθ, hg1.2.2.2.2 α hαθ hl1α ζ hζθ]
  refine exists_congr fun x => exists_congr fun y => exists_congr fun g => ?_
  exact and_congr_right fun hxv₁ => and_congr (hk_eq x y hxv₁) Iff.rfl

/-- Step 3d: For any good pair `(k, l)`, `ran(l)` is unbounded in `θ` and `ω`-closed! -/
private lemma goodPair_omega_closed {w v v₁ θ F₀ k l : M}
    (_hw : IsOmegaZ w) (hθO : IsOrdZ θ) (hwθ : MemZ w θ)
    (hθ_succ : ∀ μ s : M, MemZ μ θ → IsSuccZ s μ → MemZ s θ)
    (hθ_reg : ∀ γ : M, MemZ γ θ → HasCfGtZ θ γ)
    (hg : IsGoodPairZ k l w v v₁ θ F₀) :
    (∀ γ : M, MemZ γ θ → ∃ m : M, MemZ m θ ∧ MemZ γ m ∧ ∃ ξ : M, MemZ ξ θ ∧ PairInZ l ξ m) ∧
    (∀ t β : M, IsFunZ t w θ → IsStrictIncZ t w →
      (∀ n y : M, MemZ n w → PairInZ t n y → ∃ ξ : M, MemZ ξ θ ∧ PairInZ l ξ y) →
      (∀ z : M, MemZ z β ↔ ∃ n y : M, MemZ n w ∧ PairInZ t n y ∧ MemZ z y) →
      MemZ β θ → ∃ α : M, MemZ α θ ∧ PairInZ l α β) := by
  constructor
  · intro γ hγθ
    obtain ⟨s, hs⟩ := exists_succ hM γ
    have hsθ : MemZ s θ := hθ_succ γ s hγθ hs
    obtain ⟨m, hmθ, hlsm⟩ := hg.2.1.1 s hsθ
    have hγs : MemZ γ s := (hs γ).mpr (Or.inr rfl)
    have hγm : MemZ γ m := by
      rcases strictInc_ge_self hM hθO hg.2.1 hg.2.2.1 s m hsθ hlsm with hlt | rfl
      · exact (ord_mem hθO hmθ).1 s hlt γ hγs
      · exact hγs
    exact ⟨m, hmθ, hγm, s, hsθ, hlsm⟩
  · intro t β htFun htInc htRan hβ_m hβθ
    have hl_inj : ∀ ξ₁ ξ₂ y : M, MemZ ξ₁ θ → MemZ ξ₂ θ → PairInZ l ξ₁ y → PairInZ l ξ₂ y → ξ₁ = ξ₂ := by
      intro ξ₁ ξ₂ y h1 h2 hl1 hl2
      rcases ord_trichotomy hM (ord_mem hθO h1) (ord_mem hθO h2) with hlt | heq | hgt
      · exact absurd (hg.2.2.1 ξ₁ ξ₂ y y h1 h2 hlt hl1 hl2) (mem_irrefl hM y)
      · exact heq
      · exact absurd (hg.2.2.1 ξ₂ ξ₁ y y h2 h1 hgt hl2 hl1) (mem_irrefl hM y)
    -- Build `u : w → θ` with `l(u(n)) = t(n)`!
    let invTF : SFormulaJ := memJ 1 2 ⊓ exJ 20 (incl.onBoundedFormula (pairIn 3 0 20) ⊓ incl.onBoundedFormula (pairIn 4 1 20))
    have hStepIT : StepSafeJ invTF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_exJ (bandJ_inf
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let envIT : ℕ → M := Function.update (Function.update (Function.update (fun _ => l) 2 θ) 3 t) 4 l
    have hinv_r : ∀ n ξ : M, Formula.Realize invTF (Function.update (Function.update envIT 0 n) 1 ξ) ↔
        MemZ ξ θ ∧ ∃ y : M, PairInZ t n y ∧ PairInZ l ξ y := fun n ξ => by
      simp only [invTF, envIT, Formula.realize_inf, realize_memJ, realize_exJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_pairIn (f := 4) (a := 1) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    obtain ⟨u, _, hup⟩ := ax_graphJ hM invTF hStepIT w envIT (fun n hnw => by
      obtain ⟨y, _, htny⟩ := htFun.1 n hnw
      obtain ⟨ξ, hξθ, hlξy⟩ := htRan n y hnw htny
      refine ⟨ξ, (hinv_r n ξ).mpr ⟨hξθ, y, htny, hlξy⟩, fun ξ' hξ' => ?_⟩
      obtain ⟨hξ'θ, y', htny', hlξ'y'⟩ := (hinv_r n ξ').mp hξ'
      have hyeq : y' = y := htFun.2 n y' y hnw htny' htny
      subst hyeq
      exact hl_inj ξ' ξ y' hξ'θ hξθ hlξ'y' hlξy)
    have hu_p : ∀ n ξ : M, PairInZ u n ξ ↔ MemZ n w ∧ MemZ ξ θ ∧ ∃ y : M, PairInZ t n y ∧ PairInZ l ξ y := fun n ξ => by
      rw [hup n ξ, hinv_r n ξ]
    have huFun : IsFunZ u w θ :=
      ⟨fun n hnw => by
        obtain ⟨y, _, htny⟩ := htFun.1 n hnw
        obtain ⟨ξ, hξθ, hlξy⟩ := htRan n y hnw htny
        exact ⟨ξ, hξθ, (hu_p n ξ).mpr ⟨hnw, hξθ, y, htny, hlξy⟩⟩,
       fun n ξ₁ ξ₂ _ h1 h2 => by
         obtain ⟨hnw, hξ1θ, y₁, ht1, hl1⟩ := (hu_p n ξ₁).mp h1
         obtain ⟨_, hξ2θ, y₂, ht2, hl2⟩ := (hu_p n ξ₂).mp h2
         have hyeq : y₁ = y₂ := htFun.2 n y₁ y₂ hnw ht1 ht2
         subst hyeq
         exact hl_inj ξ₁ ξ₂ y₁ hξ1θ hξ2θ hl1 hl2⟩
    have huInc : IsStrictIncZ u w := by
      intro n m ξn ξm hnw hmw hnm hun hum
      obtain ⟨_, hξnθ, yn, htn, hln⟩ := (hu_p n ξn).mp hun
      obtain ⟨_, hξmθ, ym, htm, hlm⟩ := (hu_p m ξm).mp hum
      have hlt_y : MemZ yn ym := htInc n m yn ym hnw hmw hnm htn htm
      rcases ord_trichotomy hM (ord_mem hθO hξnθ) (ord_mem hθO hξmθ) with hlt | rfl | hgt
      · exact hlt
      · exact absurd (hg.2.1.2 ξn yn ym hξnθ hln hlm ▸ hlt_y) (mem_irrefl hM ym)
      · exact absurd (hg.2.2.1 ξm ξn ym yn hξmθ hξnθ hgt hlm hln) (fun h => mem_asymm hM hlt_y h)
    -- Form `α = ⋃ {ξ | ∃ n ∈ w, PairInZ u n ξ}` and show `MemZ α θ`!
    let uImgF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepUI : StepSafeJ uImgF := bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨U, hU⟩ := ax_repl_exactJ hM uImgF hStepUI w (Function.update (fun _ => u) 2 u) (fun n hnw => by
      obtain ⟨ξ, _, hun⟩ := huFun.1 n hnw
      refine ⟨ξ, ?_, fun ξ' hξ' => huFun.2 n ξ' ξ hnw ?_ hun⟩
      · simp only [uImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simpa [Function.update] using hun
      · simp only [uImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hξ'
        simpa [Function.update] using hξ')
    have hU_m : ∀ ξ : M, MemZ ξ U ↔ ∃ n : M, MemZ n w ∧ PairInZ u n ξ := fun ξ => by
      rw [hU ξ]; refine exists_congr fun n => and_congr_right fun _ => ?_
      simp only [uImgF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    obtain ⟨α, hα⟩ := ax_union hM U
    have hα_m : ∀ z : M, MemZ z α ↔ ∃ n ξ : M, MemZ n w ∧ PairInZ u n ξ ∧ MemZ z ξ := fun z => by
      rw [hα z]
      constructor
      · rintro ⟨ξ, hξU, hzξ⟩; obtain ⟨n, hnw, hun⟩ := (hU_m ξ).mp hξU; exact ⟨n, ξ, hnw, hun, hzξ⟩
      · rintro ⟨n, ξ, hnw, hun, hzξ⟩; exact ⟨ξ, (hU_m ξ).mpr ⟨n, hnw, hun⟩, hzξ⟩
    have hαO : IsOrdZ α := ord_union (fun ξ hξU => by
      obtain ⟨n, hnw, hun⟩ := (hU_m ξ).mp hξU; exact ord_mem hθO ((hu_p n ξ).mp hun).2.1) hα
    obtain ⟨bd, hbdθ, hbd⟩ := hθ_reg w hwθ u huFun
    have hαθ : MemZ α θ := by
      have hsub : SubZ α bd := fun z hzα => by
        obtain ⟨n, ξ, hnw, hun, hzξ⟩ := (hα_m z).mp hzα
        exact (ord_mem hθO hbdθ).1 ξ (hbd n ξ hnw hun) z hzξ
      rcases ord_le_of_sub hM hαO (ord_mem hθO hbdθ) hsub with hlt | rfl
      · exact hθO.1 bd hbdθ α hlt
      · exact hbdθ
    refine ⟨α, hαθ, hg.2.2.2.1 u α β huFun huInc hα_m (fun z => ?_) hαθ⟩
    rw [hβ_m z]
    constructor
    · rintro ⟨n, y, hnw, htn, hzy⟩
      obtain ⟨ξ, hξθ, hln⟩ := htRan n y hnw htn
      exact ⟨n, ξ, y, hnw, (hu_p n ξ).mpr ⟨hnw, hξθ, y, htn, hln⟩, hln, hzy⟩
    · rintro ⟨n, ξ, y, hnw, hun, hlξy, hzy⟩
      obtain ⟨_, hξθ, y', htn, hlξy'⟩ := (hu_p n ξ).mp hun
      have hyeq : y = y' := hg.2.1.2 ξ y y' hξθ hlξy hlξy'
      exact ⟨n, y', hnw, htn, hyeq ▸ hzy⟩

/-- Main proof of Camp 3e-2: Goldberg Theorem 3.32 in pure `ZF(j)` crossing the `Σ₁-V_{λ+3}` barrier! -/
private lemma reinhardt_no_surjection_seq_even_proof [Nonempty M] :
    ∀ ε v₁ θ : M,
      IsEvenOrdZ ε →
      (∃ κ₀ : M, IsCritPointJ κ₀ ∧ MemZ κ₀ ε) →
      jApp ε = ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      IsThetaZ θ v₁ →
      ¬ ∃ F : M,
        (∀ α : M, MemZ α θ → ∃ f : M, PairInZ F α f ∧ IsPartSurjZ f v₁ α) ∧
        (∀ α f₁ f₂ : M, MemZ α θ → PairInZ F α f₁ → PairInZ F α f₂ → f₁ = f₂) := by
  rintro ε v₁ θ hEven ⟨κ₀, hcrit, hκ₀ε⟩ hjε ⟨s₁, hs₁, hv₁⟩ hθ ⟨F, hF_ex, hF_uniq⟩
  obtain ⟨w, _, _, _, hcritSeq, _⟩ := KunenZF.reinhardt_critical_seq_measurable hM
  have hw : IsOmegaZ w := hcritSeq.1
  have hwO : IsOrdZ w := omega_ord hM hw
  have hεO : IsOrdZ ε := hEven.1
  have hs₁O : IsOrdZ s₁ := ord_succ hεO hs₁
  have hθO : IsOrdZ θ := hθ.1
  -- `w < κ₀ < ε < s₁`, and `κ₀ < θ`!
  have hw_lt_κ₀ : MemZ w κ₀ := by
    rcases ord_trichotomy hM hwO hcrit.1 with hlt | heq | hgt
    · exact hlt
    · exact absurd (heq ▸ j_omega hM hw) hcrit.2.1
    · exact absurd (j_fixes_omega hM hw κ₀ hgt) hcrit.2.1
  have hw_lt_ε : MemZ w ε := hεO.1 κ₀ hκ₀ε w hw_lt_κ₀
  have hw_lt_s₁ : MemZ w s₁ := (hs₁ w).mpr (Or.inl hw_lt_ε)
  obtain ⟨v, hv⟩ := vat_ex hM hεO
  have hjv : jApp v = v := vat_uniq hM (hjε ▸ (j_vat hM v ε).mp hv) hv
  have hjs₁ : jApp s₁ = s₁ := succ_uniq hM (hjε ▸ j_succ hM hs₁) hs₁
  have hjv₁ : jApp v₁ = v₁ := vat_uniq hM (hjs₁ ▸ (j_vat hM v₁ s₁).mp hv₁) hv₁
  have hjθ : jApp θ = θ := theta_uniq hM (hjv₁ ▸ j_theta hM hθ) hθ
  have hκ₀_lt_θ : MemZ κ₀ θ := by
    have hκ₀_sub_v₁ : SubZ κ₀ v₁ := fun x hx =>
      ord_sub_vat hM hv₁ x ((hs₁ x).mpr (Or.inl (hεO.1 κ₀ hκ₀ε x hx)))
    let idF : SFormulaJ := eqJ 1 0
    have hStepId : StepSafeJ idF := bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨qid, _, hqp⟩ := ax_graphJ hM idF hStepId κ₀ (fun _ => κ₀) (fun ξ _ =>
      ⟨ξ, by simp [idF, realize_eqJ], fun y hy => by simpa [idF, realize_eqJ] using hy⟩)
    have hq_iff : ∀ a b : M, PairInZ qid a b ↔ MemZ a κ₀ ∧ b = a := fun a b => by
      rw [hqp a b]; simp [idF, realize_eqJ]
    exact ord_partSurj_lt_theta hM hcrit.1 hθ ⟨qid,
      fun x y₁ y₂ _ h1 h2 => ((hq_iff x y₁).mp h1).2.trans ((hq_iff x y₂).mp h2).2.symm,
      fun ξ hξκ₀ => ⟨ξ, hκ₀_sub_v₁ ξ hξκ₀, (hq_iff ξ ξ).mpr ⟨hξκ₀, rfl⟩⟩⟩
  have hwθ : MemZ w θ := hθO.1 κ₀ hκ₀_lt_θ w hw_lt_κ₀
  -- Invoke Camp 3e-1 (`KunenZF.reinhardt_even_odd_periodicity`) for canonical extension at `v₁`!
  have hcan := (KunenZF.reinhardt_even_odd_periodicity hM ε v v₁ hEven ⟨w, hw, Or.inl hw_lt_ε⟩ hjε hv ⟨s₁, hs₁, hv₁⟩).2.1
  -- Step 0 & Step 1 & Step 2!
  obtain ⟨F₀, hF0_ex, hF0_uniq, _⟩ := clean_surj_seq hM hF_ex hF_uniq
  obtain ⟨hθ_succ, hθ_reg⟩ := theta_lim_and_regular hM hw hs₁O hw_lt_s₁ hv₁ hθ hF0_ex hF0_uniq
  obtain ⟨kj, lj, _, hlj_p, hgood_j⟩ := goodPair_j hM hw hεO hs₁ hv hv₁ hθO hjv hjv₁ hjθ hcan hF0_ex hF0_uniq
  -- Step 4a: Separate `C = {ζ ∈ θ | ∀ k l, IsGoodPairZ k l w v v₁ θ F₀ → ∃ ξ ∈ θ, PairInZ l ξ ζ}`!
  let cElemF (zVar wVar vVar v1Var thVar F0Var : ℕ) : SFormula :=
    all 2230 (all 2231 (isGoodPairF 2230 2231 wVar vVar v1Var thVar F0Var ⟹
      ex 2232 (mem 2232 thVar ⊓ pairIn 2231 2232 zVar)))
  have hBandCE : Band 500 (cElemF 0 1 2 3 4 5) :=
    band_all (band_all (band_imp
      (band_isGoodPairF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (band_ex (band_inf (band_mem (Or.inr (by omega)) (Or.inl (by omega)))
        (band_pairIn (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)))))))
  have hr_CE : ∀ env' : ℕ → M, Formula.Realize (cElemF 0 1 2 3 4 5) env' ↔
      ∀ k l : M, IsGoodPairZ k l (env' 1) (env' 2) (env' 3) (env' 4) (env' 5) →
        ∃ ξ : M, MemZ ξ (env' 4) ∧ PairInZ l ξ (env' 0) := fun env' => by
    simp only [cElemF, realize_all, Formula.realize_imp, realize_ex, Formula.realize_inf, realize_mem,
      r_isGoodPairF (k := 2230) (l := 2231) (w := 1) (v := 2) (v1 := 3) (th := 4) (F0 := 5) _
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 2231) (a := 2232) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 2232),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (2 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (3 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (4 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 2232),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (5 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2231), Function.update_of_ne (by omega : (2231 : ℕ) ≠ 2232)]
  let envC : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => F₀) 1 w) 2 v) 3 v₁) 4 θ) 5 F₀
  obtain ⟨C, hC⟩ := ax_sepJ hM (incl.onBoundedFormula (cElemF 0 1 2 3 4 5)) 0 (by omega)
    (bandJ_of_band hBandCE) θ envC
  have hC_m : ∀ ζ : M, MemZ ζ C ↔ MemZ ζ θ ∧
      ∀ k l : M, IsGoodPairZ k l w v v₁ θ F₀ → ∃ ξ : M, MemZ ξ θ ∧ PairInZ l ξ ζ := fun ζ => by
    rw [hC ζ]; refine and_congr_right fun _ => ?_; rw [realize_onBoundedFormula_formula, hr_CE]; simp [envC, Function.update]
  -- Push `C`'s definition across `j` to see `jApp C ⊆ j[θ]`!
  have hjC_sub : ∀ ζ : M, MemZ ζ (jApp C) → ∃ ξ : M, MemZ ξ θ ∧ jApp ξ = ζ := by
    let cDefF : SFormula := all 0 (mem 0 6 ⇔ (mem 0 4 ⊓ cElemF 0 1 2 3 4 5))
    let v0 : ℕ → M := Function.update envC 6 C
    have h1 : Formula.Realize cDefF v0 := by
      simp only [cDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_CE]
      intro ζ
      simpa [v0, envC, Function.update] using hC_m ζ
    have h2 := (ax_elem hM cDefF v0).mp h1
    simp only [cDefF, realize_all, Formula.realize_iff, Formula.realize_inf, realize_mem, hr_CE] at h2
    intro ζ hζjC
    have hζ := h2 ζ
    simp only [v0, envC, Function.comp, Function.update_self,
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (1 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 5), Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 3), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 5), Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (3 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 5), Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 0), Function.update_of_ne (by omega : (5 : ℕ) ≠ 6),
      Function.update_of_ne (by omega : (6 : ℕ) ≠ 0),
      j_omega hM hw, hjv, hjv₁, hjθ] at hζ
    obtain ⟨ξ, hξθ, hljξζ⟩ := (hζ.mp hζjC).2 kj lj hgood_j
    exact ⟨ξ, hξθ, ((hlj_p ξ ζ).mp hljξζ).2.symm⟩
  -- Step 4b: Separate `E₁ = {i ∈ v₁ | ∃ k l, IsGoodPairZ k l w v v₁ θ F₀ ∧ IsFlatRestrZ i k v}`!
  let e1F : SFormula := ex 2230 (ex 2231 (isGoodPairF 2230 2231 1 2 3 4 5 ⊓ isFlatRestrF 0 2230 2))
  have hBandE1 : Band 500 e1F :=
    band_ex (band_ex (band_inf
      (band_isGoodPairF (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
      (band_isFlatRestrF (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)))))
  obtain ⟨E₁, hE₁⟩ := ax_sepJ hM (incl.onBoundedFormula e1F) 0 (by omega) (bandJ_of_band hBandE1) v₁ envC
  have hE₁_m : ∀ i : M, MemZ i E₁ ↔ MemZ i v₁ ∧
      ∃ k l : M, IsGoodPairZ k l w v v₁ θ F₀ ∧ IsFlatRestrZ i k v := fun i => by
    rw [hE₁ i]; refine and_congr_right fun _ => ?_
    simp only [e1F, envC, realize_onBoundedFormula_formula, realize_ex, Formula.realize_inf,
      r_isGoodPairF (k := 2230) (l := 2231) (w := 1) (v := 2) (v1 := 3) (th := 4) (F0 := 5) _
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_isFlatRestrF (i := 0) (k := 2230) (v := 2) _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)),
      Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (0 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (1 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (2 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (3 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (3 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (4 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (4 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (5 : ℕ) ≠ 2230), Function.update_of_ne (by omega : (5 : ℕ) ≠ 2231),
      Function.update_of_ne (by omega : (2230 : ℕ) ≠ 2231)]
    simp [Function.update]
  -- Every good pair `(k, l)` has its flat restriction `i ∈ E₁`!
  have hflatRestr_in_E1 : ∀ k l : M, IsGoodPairZ k l w v v₁ θ F₀ →
      ∃ i : M, MemZ i E₁ ∧ IsFlatRestrZ i k v := by
    intro k l hgood
    let frF : SFormulaJ := exJ 20 (exJ 21 (memJ 20 1 ⊓ incl.onBoundedFormula (pairIn 2 20 21) ⊓
      incl.onBoundedFormula (isFlatPairF 0 20 21)))
    have hSafeFR : SafeJ frF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
        (bandJ_of_band (band_isFlatPairF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))
    let envFR : ℕ → M := Function.update (Function.update (fun _ => k) 1 v) 2 k
    obtain ⟨i, hi⟩ := ax_sepJ hM frF 0 (by omega) hSafeFR v envFR
    have hi_iff : ∀ p : M, MemZ p i ↔ MemZ p v ∧ ∃ a b : M, MemZ a v ∧ PairInZ k a b ∧ IsFlatPairZ p a b := fun p => by
      rw [hi p]; refine and_congr_right fun _ => ?_
      simp only [frF, envFR, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 20) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_isFlatPairF (p := 0) (x := 20) (y := 21) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp [Function.update, and_assoc]
    have hi_restr : IsFlatRestrZ i k v := fun p => by
      rw [hi_iff p]
      refine ⟨And.right, fun ⟨a, b, hav, hkab, hp⟩ => ⟨?_, a, b, hav, hkab, hp⟩⟩
      exact (flatPair_mem_vat hM hw hεO (Or.inl hw_lt_ε) hv hp).mpr ⟨hav, hgood.1.2.1 a b hav hkab⟩
    have hi_v₁ : MemZ i v₁ := (vat_step hM hεO hs₁ hv hv₁ i).mpr fun p hp => ((hi_iff p).mp hp).1
    exact ⟨i, (hE₁_m i).mpr ⟨hi_v₁, k, l, hgood, hi_restr⟩, hi_restr⟩
  -- Agreement lemma: if `IsFlatRestrZ i k₀ v` and `IsFlatRestrZ i k₁ v` (for good pairs), then `k₀` and `k₁` agree on `v`!
  have hrestr_agree : ∀ i k₀ l₀ k₁ l₁ : M,
      IsGoodPairZ k₀ l₀ w v v₁ θ F₀ → IsGoodPairZ k₁ l₁ w v v₁ θ F₀ →
      IsFlatRestrZ i k₀ v → IsFlatRestrZ i k₁ v →
      ∀ a b : M, MemZ a v → (PairInZ k₀ a b ↔ PairInZ k₁ a b) := by
    intro i k₀ l₀ k₁ l₁ _ _ hr0 hr1 a b hav
    constructor
    · intro h0
      obtain ⟨p, hp⟩ := flatPair_ex hM a b
      obtain ⟨a', b', _, h1, hp'⟩ := (hr1 p).mp ((hr0 p).mpr ⟨a, b, hav, h0, hp⟩)
      obtain ⟨rfl, rfl⟩ := flatPair_inj hM hw hp hp'
      exact h1
    · intro h1
      obtain ⟨p, hp⟩ := flatPair_ex hM a b
      obtain ⟨a', b', _, h0, hp'⟩ := (hr0 p).mp ((hr1 p).mpr ⟨a, b, hav, h1, hp⟩)
      obtain ⟨rfl, rfl⟩ := flatPair_inj hM hw hp hp'
      exact h0
  -- Step 4c: For every `γ ∈ θ` and `i ∈ E₁`, there is a unique `m` with `NextOfZ γ i m`!
  have hnextOf_ex_uniq : ∀ γ i : M, MemZ γ θ → MemZ i E₁ →
      ∃! m : M, NextOfZ γ i m w v v₁ θ F₀ := by
    intro γ i hγθ hiE1
    obtain ⟨_, k, l, hgood, hrestr⟩ := (hE₁_m i).mp hiE1
    obtain ⟨m₀, hm₀θ, hγm₀, ξ₀, hξ₀θ, hlξ₀⟩ := (goodPair_omega_closed hM hw hθO hwθ hθ_succ hθ_reg hgood).1 γ hγθ
    let sF : SFormula := mem 1 0 ⊓ inRanIF 2 0 3 4 5 6 7
    have hBandS : Band 500 sF :=
      band_inf (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
        (band_inRanIF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let envS : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => F₀) 1 γ) 2 i) 3 w) 4 v) 5 v₁) 6 θ) 7 F₀
    obtain ⟨S, hS⟩ := ax_sepJ hM (incl.onBoundedFormula sF) 0 (by omega) (bandJ_of_band hBandS) θ envS
    have hS_m : ∀ z : M, MemZ z S ↔ MemZ z θ ∧ MemZ γ z ∧ InRanIZ i z w v v₁ θ F₀ := fun z => by
      rw [hS z]; refine and_congr_right fun _ => ?_
      simp only [sF, envS, realize_onBoundedFormula_formula, Formula.realize_inf, realize_mem,
        r_inRanIF (i := 2) (z := 0) (w := 3) (v := 4) (v1 := 5) (th := 6) (F0 := 7) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp [Function.update]
    have hm₀S : MemZ m₀ S := (hS_m m₀).mpr ⟨hm₀θ, hγm₀, k, l, hgood, hrestr, ξ₀, hξ₀θ, hlξ₀⟩
    obtain ⟨m, hmS, hmin⟩ := ax_found hM S ⟨m₀, hm₀S⟩
    obtain ⟨hmθ, hγm, hinm⟩ := (hS_m m).mp hmS
    have hm_next : NextOfZ γ i m w v v₁ θ F₀ := by
      refine ⟨hmθ, hγm, hinm, fun z hzθ hγz hinz => ?_⟩
      rcases ord_trichotomy hM (ord_mem hθO hmθ) (ord_mem hθO hzθ) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exact absurd ⟨hgt, (hS_m z).mpr ⟨hzθ, hγz, hinz⟩⟩ (hmin z)
    refine ⟨m, hm_next, fun m' hm' => ?_⟩
    rcases hm_next.2.2.2 m' hm'.1 hm'.2.1 hm'.2.2.1 with hlt | heq
    · rcases hm'.2.2.2 m hmθ hγm hinm with hgt | heq2
      · exact absurd hgt (fun h => mem_asymm hM hlt h)
      · exact heq2
    · exact heq.symm
  -- Step 4d: For every `γ ∈ θ`, there is a unique `β` with `IsLeastNextBdZ γ β E₁ w v v₁ θ F₀`!
  have hleastNext_ex_uniq : ∀ γ : M, MemZ γ θ →
      ∃! β : M, IsLeastNextBdZ γ β E₁ w v v₁ θ F₀ := by
    intro γ hγθ
    -- Build `Rγ = {m | ∃ i ∈ E₁, NextOfZ γ i m}` via `ax_repl_exactJ`!
    let rStepF : SFormulaJ := incl.onBoundedFormula (nextOfF 2 0 1 3 4 5 6 7)
    have hStepR : StepSafeJ rStepF :=
      bandJ_of_band (band_nextOfF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    let envR : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ => F₀) 2 γ) 3 w) 4 v) 5 v₁) 6 θ) 7 F₀
    have hr_step_r : ∀ i m : M, Formula.Realize rStepF (Function.update (Function.update envR 0 i) 1 m) ↔
        NextOfZ γ i m w v v₁ θ F₀ := fun i m => by
      simp only [rStepF, envR, realize_onBoundedFormula_formula,
        r_nextOfF (gam := 2) (i := 0) (m := 1) (w := 3) (v := 4) (v1 := 5) (th := 6) (F0 := 7) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp [Function.update]
    obtain ⟨Rγ, hRγ⟩ := ax_repl_exactJ hM rStepF hStepR E₁ envR (fun i hiE1 => by
      obtain ⟨m, hm, hm_u⟩ := hnextOf_ex_uniq γ i hγθ hiE1
      exact ⟨m, (hr_step_r i m).mpr hm, fun m' hm' => hm_u m' ((hr_step_r i m').mp hm')⟩)
    have hRγ_m : ∀ m : M, MemZ m Rγ ↔ ∃ i : M, MemZ i E₁ ∧ NextOfZ γ i m w v v₁ θ F₀ := fun m => by
      rw [hRγ m]; exact exists_congr fun i => and_congr_right fun _ => hr_step_r i m
    have hRγ_sub_θ : SubZ Rγ θ := fun m hm => let ⟨_, _, hnx⟩ := (hRγ_m m).mp hm; hnx.1
    -- Collapse `(Rγ, ≤)` via `pwo_rank_collapse` to `(ρ, r)`!
    obtain ⟨RR, hRR⟩ := exists_cart hM Rγ Rγ
    let leF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓ (memJ 20 21 ⊔ eqJ 20 21)))
    have hSafeLe : SafeJ leF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
    obtain ⟨Ele, hEle⟩ := ax_sepJ hM leF 0 (by omega) hSafeLe RR (fun _ => Rγ)
    have hEle_p : ∀ u₁ u₂ : M, MemZ u₁ Rγ → MemZ u₂ Rγ → (PairInZ Ele u₁ u₂ ↔ MemZ u₁ u₂ ∨ u₁ = u₂) :=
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
          obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa'; exact hab'
        · intro huv
          obtain ⟨p, hp⟩ := exists_kpair hM u₁ u₂
          refine ⟨p, hp, (hEle p).mpr ⟨(hRR p).mpr ⟨u₁, u₂, h1, h2, hp⟩, ?_⟩⟩
          simp only [leF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
            realize_onBoundedFormula_formula,
            r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
          exact ⟨u₁, u₂, by simpa using hp, by simpa using huv⟩
    have hpwo : IsPWO Rγ Ele := by
      refine ⟨fun u₁ u₂ h1 h2 => ?_, fun u₁ u₂ u₃ h1 h2 h3 h12 h23 => ?_, fun X hXR hXne => ?_⟩
      · rcases ord_trichotomy hM (ord_mem hθO (hRγ_sub_θ u₁ h1)) (ord_mem hθO (hRγ_sub_θ u₂ h2)) with hlt | heq | hgt
        · exact Or.inl ((hEle_p u₁ u₂ h1 h2).mpr (Or.inl hlt))
        · exact Or.inl ((hEle_p u₁ u₂ h1 h2).mpr (Or.inr heq))
        · exact Or.inr ((hEle_p u₂ u₁ h2 h1).mpr (Or.inl hgt))
      · refine (hEle_p u₁ u₃ h1 h3).mpr ?_
        rcases (hEle_p u₁ u₂ h1 h2).mp h12 with ha' | rfl
        · rcases (hEle_p u₂ u₃ h2 h3).mp h23 with hb' | rfl
          · exact Or.inl ((ord_mem hθO (hRγ_sub_θ u₃ h3)).1 u₂ hb' u₁ ha')
          · exact Or.inl ha'
        · exact (hEle_p u₁ u₃ h1 h3).mp h23
      · obtain ⟨m, hmX, hmin⟩ := ax_found hM X hXne
        refine ⟨m, hmX, fun y hyX ⟨hym, hnmy⟩ => ?_⟩
        rcases (hEle_p y m (hXR y hyX) (hXR m hmX)).mp hym with hlt | rfl
        · exact hmin y ⟨hlt, hyX⟩
        · exact hnmy ((hEle_p y y (hXR y hyX) (hXR y hyX)).mpr (Or.inr rfl))
    obtain ⟨ρ, r, hρO, hr_fun, hr_surj, hr_le, _⟩ := pwo_rank_collapse hM hpwo
    have hr_inj : ∀ u₁ u₂ ξ : M, MemZ u₁ Rγ → MemZ u₂ Rγ → PairInZ r u₁ ξ → PairInZ r u₂ ξ → u₁ = u₂ := by
      intro u₁ u₂ ξ h1 h2 hr1 hr2
      have h12 := (hEle_p u₁ u₂ h1 h2).mp ((hr_le u₁ u₂ ξ ξ h1 h2 hr1 hr2).mpr (Or.inr rfl))
      have h21 := (hEle_p u₂ u₁ h2 h1).mp ((hr_le u₂ u₁ ξ ξ h2 h1 hr2 hr1).mpr (Or.inr rfl))
      rcases h12 with hlt | rfl
      · rcases h21 with hgt | hEq; exact absurd hgt (fun h => mem_asymm hM hlt h); exact hEq.symm
      · rfl
    -- Build partial surjection `qρ : v₁ ⇀ ρ` using `E₁ ⊆ v₁` to show `MemZ ρ θ`!
    obtain ⟨v₁ρ, hv₁ρ⟩ := exists_cart hM v₁ ρ
    let qρF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓
      memJ 20 1 ⊓ exJ 22 (incl.onBoundedFormula (nextOfF 2 20 22 3 4 5 6 7) ⊓
        incl.onBoundedFormula (pairIn 8 22 21))))
    have hSafeQρ : SafeJ qρF :=
      bandJ_exJ (bandJ_exJ (bandJ_inf (bandJ_inf
        (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_exJ (bandJ_inf
          (bandJ_of_band (band_nextOfF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))))))
    let envQρ : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (fun _ => r) 1 E₁) 2 γ) 3 w) 4 v) 5 v₁) 6 θ) 7 F₀) 8 r
    obtain ⟨qρ, hqρ⟩ := ax_sepJ hM qρF 0 (by omega) hSafeQρ v₁ρ envQρ
    have hqρ_r : ∀ pr : M, Formula.Realize qρF (Function.update envQρ 0 pr) ↔
        ∃ i ξ : M, IsPairZ pr i ξ ∧ MemZ i E₁ ∧ ∃ m : M, NextOfZ γ i m w v v₁ θ F₀ ∧ PairInZ r m ξ := fun pr => by
      simp only [qρF, envQρ, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
        r_nextOfF (gam := 2) (i := 20) (m := 22) (w := 3) (v := 4) (v1 := 5) (th := 6) (F0 := 7) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        r_pairIn (f := 8) (a := 22) (b := 21) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update, and_assoc]
    have hqρ_p : ∀ i ξ : M, PairInZ qρ i ξ ↔
        MemZ i v₁ ∧ MemZ ξ ρ ∧ MemZ i E₁ ∧ ∃ m : M, NextOfZ γ i m w v v₁ θ F₀ ∧ PairInZ r m ξ := fun i ξ => by
      constructor
      · rintro ⟨pr, hpr, hprq⟩
        obtain ⟨hprC, hprF⟩ := (hqρ pr).mp hprq
        obtain ⟨i₁, ξ₁, hi₁, hξ₁, hpr₁⟩ := (hv₁ρ pr).mp hprC
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr₁
        obtain ⟨i₂, ξ₂, hpr₂, rest⟩ := (hqρ_r pr).mp hprF
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hpr hpr₂
        exact ⟨hi₁, hξ₁, rest⟩
      · rintro ⟨hi, hξ, rest⟩
        obtain ⟨pr, hpr⟩ := exists_kpair hM i ξ
        exact ⟨pr, hpr, (hqρ pr).mpr ⟨(hv₁ρ pr).mpr ⟨i, ξ, hi, hξ, hpr⟩, (hqρ_r pr).mpr ⟨i, ξ, hpr, rest⟩⟩⟩
    have hqρ_ps : IsPartSurjZ qρ v₁ ρ := by
      refine ⟨fun i ξ₁ ξ₂ _ h1 h2 => ?_, fun ξ hξρ => ?_⟩
      · obtain ⟨_, _, hiE, m₁, hnx1, hr1⟩ := (hqρ_p i ξ₁).mp h1
        obtain ⟨_, _, _, m₂, hnx2, hr2⟩ := (hqρ_p i ξ₂).mp h2
        obtain ⟨m₀, _, hm₀u⟩ := hnextOf_ex_uniq γ i hγθ hiE
        have hmeq : m₁ = m₂ := (hm₀u m₁ hnx1).trans (hm₀u m₂ hnx2).symm
        subst hmeq
        exact hr_fun.2 m₁ ξ₁ ξ₂ ((hRγ_m m₁).mpr ⟨i, hiE, hnx1⟩) hr1 hr2
      · obtain ⟨m, hmR, hrmξ⟩ := hr_surj ξ hξρ
        obtain ⟨i, hiE, hnx⟩ := (hRγ_m m).mp hmR
        have hiv₁ : MemZ i v₁ := ((hE₁_m i).mp hiE).1
        exact ⟨i, hiv₁, (hqρ_p i ξ).mpr ⟨hiv₁, hξρ, hiE, m, hnx, hrmξ⟩⟩
    have hρθ : MemZ ρ θ := ord_partSurj_lt_theta hM hρO hθ ⟨qρ, hqρ_ps⟩
    -- Invert `r` to `g : ρ → θ` and apply `hθ_reg ρ hρθ g` to bound `Rγ` below `β₀ ∈ θ`!
    let invRF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
    have hStepIR : StepSafeJ invRF :=
      bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
    let envIR : ℕ → M := Function.update (Function.update (fun _ => r) 2 Rγ) 3 r
    obtain ⟨g, _, hgp⟩ := ax_graphJ hM invRF hStepIR ρ envIR (fun ξ hξρ => by
      obtain ⟨m, hmR, hrmξ⟩ := hr_surj ξ hξρ
      refine ⟨m, ?_, fun m' hm' => ?_⟩
      · simp only [invRF, envIR, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update]; exact ⟨hmR, hrmξ⟩
      · simp only [invRF, envIR, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hm'
        simp [Function.update] at hm'
        exact hr_inj m' m ξ hm'.1 hmR hm'.2 hrmξ)
    have hg_p : ∀ ξ m : M, PairInZ g ξ m ↔ MemZ ξ ρ ∧ MemZ m Rγ ∧ PairInZ r m ξ := fun ξ m => by
      rw [hgp ξ m]
      simp only [invRF, envIR, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    have hgFun : IsFunZ g ρ θ :=
      ⟨fun ξ hξρ => let ⟨m, hmR, hrmξ⟩ := hr_surj ξ hξρ; ⟨m, hRγ_sub_θ m hmR, (hg_p ξ m).mpr ⟨hξρ, hmR, hrmξ⟩⟩,
       fun ξ m₁ m₂ _ h1 h2 => hr_inj m₁ m₂ ξ ((hg_p ξ m₁).mp h1).2.1 ((hg_p ξ m₂).mp h2).2.1
         ((hg_p ξ m₁).mp h1).2.2 ((hg_p ξ m₂).mp h2).2.2⟩
    obtain ⟨β₀, hβ₀θ, hβ₀bd⟩ := hθ_reg ρ hρθ g hgFun
    obtain ⟨sγ, hsγ⟩ := exists_succ hM γ
    have hsγθ : MemZ sγ θ := hθ_succ γ sγ hγθ hsγ
    obtain ⟨β₁, hβ₁O, hβ₁eq, hsγβ₁, hβ₀β₁⟩ := ord_max hM (ord_mem hθO hsγθ) (ord_mem hθO hβ₀θ)
    have hβ₁θ : MemZ β₁ θ := by rcases hβ₁eq with rfl | rfl; exact hsγθ; exact hβ₀θ
    have hβ₁_bd : IsNextBdZ γ β₁ E₁ w v v₁ θ F₀ := by
      refine ⟨hβ₁θ, ?_, fun i m hiE hnx => ?_⟩
      · rcases hsγβ₁ with hlt | rfl
        · exact hβ₁O.1 sγ hlt γ ((hsγ γ).mpr (Or.inr rfl))
        · exact (hsγ γ).mpr (Or.inr rfl)
      · have hmR : MemZ m Rγ := (hRγ_m m).mpr ⟨i, hiE, hnx⟩
        obtain ⟨ξ, hξρ, hrmξ⟩ := hr_fun.1 m hmR
        have hmβ₀ : MemZ m β₀ := hβ₀bd ξ m hξρ ((hg_p ξ m).mpr ⟨hξρ, hmR, hrmξ⟩)
        rcases hβ₀β₁ with hlt | rfl
        · exact hβ₁O.1 β₀ hlt m hmβ₀
        · exact hmβ₀
    -- Take least `β ∈ θ` satisfying `IsNextBdZ γ β E₁ w v v₁ θ F₀` by `ax_found`!
    let bdSetF : SFormula := isNextBdF 1 0 2 3 4 5 6 7
    have hBandBS : Band 500 bdSetF :=
      band_isNextBdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    let envBS : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => F₀) 1 γ) 2 E₁) 3 w) 4 v) 5 v₁) 6 θ) 7 F₀
    obtain ⟨Bset, hBset⟩ := ax_sepJ hM (incl.onBoundedFormula bdSetF) 0 (by omega) (bandJ_of_band hBandBS) θ envBS
    have hBS_m : ∀ β : M, MemZ β Bset ↔ IsNextBdZ γ β E₁ w v v₁ θ F₀ := fun β => by
      rw [hBset β]
      simp only [bdSetF, envBS, realize_onBoundedFormula_formula,
        r_isNextBdF (gam := 1) (beta := 0) (E1 := 2) (w := 3) (v := 4) (v1 := 5) (th := 6) (F0 := 7) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp only [Function.update_self,
        Function.update_of_ne (by omega : (1 : ℕ) ≠ 0), Function.update_of_ne (by omega : (2 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (3 : ℕ) ≠ 0), Function.update_of_ne (by omega : (4 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (5 : ℕ) ≠ 0), Function.update_of_ne (by omega : (6 : ℕ) ≠ 0),
        Function.update_of_ne (by omega : (7 : ℕ) ≠ 0)]
      simp only [Function.update]
      exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
    obtain ⟨β, hβB, hmin⟩ := ax_found hM Bset ⟨β₁, (hBS_m β₁).mpr hβ₁_bd⟩
    have hβ_bd : IsNextBdZ γ β E₁ w v v₁ θ F₀ := (hBS_m β).mp hβB
    have hβ_least : IsLeastNextBdZ γ β E₁ w v v₁ θ F₀ := by
      refine ⟨hβ_bd, fun β' hβ' => ?_⟩
      rcases ord_trichotomy hM (ord_mem hθO hβ_bd.1) (ord_mem hθO hβ'.1) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exact absurd ⟨hgt, (hBS_m β').mpr hβ'⟩ (hmin β')
    refine ⟨β, hβ_least, fun β' hβ' => ?_⟩
    rcases hβ_least.2 β' hβ'.1 with hlt | heq
    · rcases hβ'.2 β hβ_bd with hgt | heq2
      · exact absurd hgt (fun h => mem_asymm hM hlt h)
      · exact heq2
    · exact heq.symm
  -- Step 4e: Prove `C` is unbounded in `θ` by iterating `leastNext` over `ω` via `omega_recJ`!
  have hC_unb : ∀ γ : M, MemZ γ θ → ∃ β : M, MemZ β C ∧ MemZ γ β := by
    intro γ hγθ
    classical
    let nextFn : M → M := fun x => if hx : MemZ x θ then Classical.choose (hleastNext_ex_uniq x hx) else x
    have hnext_spec : ∀ x : M, MemZ x θ → IsLeastNextBdZ x (nextFn x) E₁ w v v₁ θ F₀ := fun x hx => by
      simp only [nextFn, dif_pos hx]; exact (Classical.choose_spec (hleastNext_ex_uniq x hx)).1
    have hnext_uniq : ∀ x y : M, MemZ x θ → IsLeastNextBdZ x y E₁ w v v₁ θ F₀ → y = nextFn x := fun x y hx hy => by
      simp only [nextFn, dif_pos hx]; exact (Classical.choose_spec (hleastNext_ex_uniq x hx)).2 y hy
    let stepNextF : SFormulaJ :=
      incl.onBoundedFormula ((mem 23 33 ⊓ isLeastNextBdF 23 24 35 30 31 32 33 34) ⊔ (∼(mem 23 33) ⊓ eq 24 23))
    have hStepNext : StepSafeJ stepNextF :=
      bandJ_of_band (band_sup
        (band_inf (band_mem (Or.inl (by omega)) (Or.inl (by omega)))
          (band_isLeastNextBdF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (band_inf (band_not (band_mem (Or.inl (by omega)) (Or.inl (by omega))))
          (band_eq (Or.inl (by omega)) (Or.inl (by omega)))))
    let envN : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ => E₁) 30 w) 31 v) 32 v₁) 33 θ) 34 F₀) 35 E₁
    have hnext_r : ∀ (env' : ℕ → M) (y₁ y₂ : M),
        (∀ k : ℕ, 30 ≤ k → k < 100 → env' k = envN k) →
        (Formula.Realize stepNextF (Function.update (Function.update env' 23 y₁) 24 y₂) ↔ y₂ = nextFn y₁) := by
      intro env' y₁ y₂ hagr
      have h30 : env' 30 = w := by rw [hagr 30 (by omega) (by omega)]; simp [envN]
      have h31 : env' 31 = v := by rw [hagr 31 (by omega) (by omega)]; simp [envN]
      have h32 : env' 32 = v₁ := by rw [hagr 32 (by omega) (by omega)]; simp [envN]
      have h33 : env' 33 = θ := by rw [hagr 33 (by omega) (by omega)]; simp [envN]
      have h34 : env' 34 = F₀ := by rw [hagr 34 (by omega) (by omega)]; simp [envN]
      have h35 : env' 35 = E₁ := by rw [hagr 35 (by omega) (by omega)]; simp [envN]
      simp only [stepNextF, realize_onBoundedFormula_formula, Formula.realize_sup, Formula.realize_inf,
        Formula.realize_not, realize_mem, realize_eq,
        r_isLeastNextBdF (gam := 23) (beta := 24) (E1 := 35) (w := 30) (v := 31) (v1 := 32) (th := 33) (F0 := 34) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
        Function.update_self, Function.update_of_ne (by omega : (23 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (30 : ℕ) ≠ 23), Function.update_of_ne (by omega : (30 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (31 : ℕ) ≠ 23), Function.update_of_ne (by omega : (31 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (32 : ℕ) ≠ 23), Function.update_of_ne (by omega : (32 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (33 : ℕ) ≠ 23), Function.update_of_ne (by omega : (33 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (34 : ℕ) ≠ 23), Function.update_of_ne (by omega : (34 : ℕ) ≠ 24),
        Function.update_of_ne (by omega : (35 : ℕ) ≠ 23), Function.update_of_ne (by omega : (35 : ℕ) ≠ 24),
        h30, h31, h32, h33, h34, h35]
      by_cases hx : MemZ y₁ θ
      · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => hnext_uniq y₁ y₂ hx h, fun h => h ▸ hnext_spec y₁ hx⟩
      · simp only [hx, false_and, not_false_eq_true, true_and, false_or, nextFn, dif_neg hx]
    obtain ⟨s, hs_ex, hs_uniq, hs_0, hs_step⟩ := omega_recJ hM hw stepNextF hStepNext envN nextFn hnext_r γ
    have hs_in_θ : ∀ n : M, MemZ n w → ∀ y : M, PairInZ s n y → MemZ y θ := by
      let inTF : SFormulaJ := allJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⟹ memJ 20 2)
      have hSafeIT : SafeJ inTF :=
        bandJ_allJ (bandJ_imp (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      let envIT : ℕ → M := Function.update (Function.update (fun _ => θ) 1 s) 2 θ
      have hit_r : ∀ n : M, Formula.Realize inTF (Function.update envIT 0 n) ↔
          ∀ y : M, PairInZ s n y → MemZ y θ := fun n => by
        simp only [inTF, envIT, realize_allJ, Formula.realize_imp, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update]
      intro n hnw
      exact (hit_r n).mp (omega_indJ hM hw inTF 0 (by omega) hSafeIT envIT
        (fun e he => (hit_r e).mpr fun y hsy =>
          (hs_uniq e y γ (by obtain ⟨e', he', he'w⟩ := hw.1.1; exact emp_uniq hM he he' ▸ he'w) hsy (hs_0 e he)).symm ▸ hγθ)
        (fun m sm hmw hsm ih => (hit_r sm).mpr fun y hsmy => by
          obtain ⟨ym, hsm_val⟩ := hs_ex m hmw
          have hymθ : MemZ ym θ := (hit_r m).mp ih ym hsm_val
          exact (hs_step m sm ym y hmw hsm hsm_val hsmy).symm ▸ (hnext_spec ym hymθ).1.1)
        n hnw)
    have hsFun : IsFunZ s w θ :=
      ⟨fun n hnw => let ⟨y, hsy⟩ := hs_ex n hnw; ⟨y, hs_in_θ n hnw y hsy, hsy⟩, hs_uniq⟩
    have hs_step_lt : ∀ n sn y y' : M, MemZ n w → IsSuccZ sn n → PairInZ s n y → PairInZ s sn y' → MemZ y y' := by
      intro n sn y y' hnw hsn hsy hsy'
      exact (hs_step n sn y y' hnw hsn hsy hsy').symm ▸ (hnext_spec y (hs_in_θ n hnw y hsy)).1.2.1
    -- Take `β = ⋃ {y | ∃ n ∈ w, PairInZ s n y}`!
    let sImgF : SFormulaJ := incl.onBoundedFormula (pairIn 2 0 1)
    have hStepSI : StepSafeJ sImgF := bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    obtain ⟨Us, hUs⟩ := ax_repl_exactJ hM sImgF hStepSI w (Function.update (fun _ => s) 2 s) (fun n hnw => by
      obtain ⟨y, _, hsy⟩ := hsFun.1 n hnw
      refine ⟨y, ?_, fun y' hy' => hsFun.2 n y' y hnw ?_ hsy⟩
      · simp only [sImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simpa [Function.update] using hsy
      · simp only [sImgF, realize_onBoundedFormula_formula,
          r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hy'
        simpa [Function.update] using hy')
    have hUs_m : ∀ y : M, MemZ y Us ↔ ∃ n : M, MemZ n w ∧ PairInZ s n y := fun y => by
      rw [hUs y]; refine exists_congr fun n => and_congr_right fun _ => ?_
      simp only [sImgF, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 1) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]
    obtain ⟨β, hβ⟩ := ax_union hM Us
    have hβ_m : ∀ z : M, MemZ z β ↔ ∃ n y : M, MemZ n w ∧ PairInZ s n y ∧ MemZ z y := fun z => by
      rw [hβ z]
      constructor
      · rintro ⟨y, hyU, hzy⟩; obtain ⟨n, hnw, hsn⟩ := (hUs_m y).mp hyU; exact ⟨n, y, hnw, hsn, hzy⟩
      · rintro ⟨n, y, hnw, hsn, hzy⟩; exact ⟨y, (hUs_m y).mpr ⟨n, hnw, hsn⟩, hzy⟩
    have hβO : IsOrdZ β := ord_union (fun y hyU => by
      obtain ⟨n, hnw, hsn⟩ := (hUs_m y).mp hyU; exact ord_mem hθO (hs_in_θ n hnw y hsn)) hβ
    obtain ⟨bd, hbdθ, hbd⟩ := hθ_reg w hwθ s hsFun
    have hβθ : MemZ β θ := by
      have hsub : SubZ β bd := fun z hzβ => by
        obtain ⟨n, y, hnw, hsn, hzy⟩ := (hβ_m z).mp hzβ
        exact (ord_mem hθO hbdθ).1 y (hbd n y hnw hsn) z hzy
      rcases ord_le_of_sub hM hβO (ord_mem hθO hbdθ) hsub with hlt | rfl
      · exact hθO.1 bd hbdθ β hlt
      · exact hbdθ
    have hγβ : MemZ γ β := by
      obtain ⟨e, he, hew⟩ := hw.1.1
      obtain ⟨se, hse, hsew⟩ := hw.1.2 e hew
      obtain ⟨y1, _, hsy1⟩ := hsFun.1 se hsew
      exact (hβ_m γ).mpr ⟨se, y1, hsew, hsy1, hs_step_lt e se γ y1 hew hse (hs_0 e he) hsy1⟩
    refine ⟨β, (hC_m β).mpr ⟨hβθ, fun k l hgood => ?_⟩, hγβ⟩
    -- Show `β ∈ ran(l)` via `t(n) = nextOf(s(n), i_k)` and `goodPair_omega_closed`!
    obtain ⟨i, hiE1, hirestr⟩ := hflatRestr_in_E1 k l hgood
    let tStepF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 2 0 20) ⊓
      incl.onBoundedFormula (nextOfF 20 3 1 4 5 6 7 8))
    have hStepT : StepSafeJ tStepF :=
      bandJ_exJ (bandJ_inf
        (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
        (bandJ_of_band (band_nextOfF (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))))
    let envT : ℕ → M := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => F₀) 2 s) 3 i) 4 w) 5 v) 6 v₁) 7 θ) 8 F₀
    have ht_step_r : ∀ n m : M, Formula.Realize tStepF (Function.update (Function.update envT 0 n) 1 m) ↔
        ∃ y : M, PairInZ s n y ∧ NextOfZ y i m w v v₁ θ F₀ := fun n m => by
      simp only [tStepF, envT, realize_exJ, Formula.realize_inf, realize_onBoundedFormula_formula,
        r_pairIn (f := 2) (a := 0) (b := 20) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
        r_nextOfF (gam := 20) (i := 3) (m := 1) (w := 4) (v := 5) (v1 := 6) (th := 7) (F0 := 8) _
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simp [Function.update]
    obtain ⟨t, _, htp⟩ := ax_graphJ hM tStepF hStepT w envT (fun n hnw => by
      obtain ⟨y, hyθ, hsy⟩ := hsFun.1 n hnw
      obtain ⟨m, hm, hmu⟩ := hnextOf_ex_uniq y i hyθ hiE1
      refine ⟨m, (ht_step_r n m).mpr ⟨y, hsy, hm⟩, fun m' hm' => ?_⟩
      obtain ⟨y', hsy', hm'⟩ := (ht_step_r n m').mp hm'
      have hyeq : y' = y := hsFun.2 n y' y hnw hsy' hsy
      subst hyeq
      exact hmu m' hm')
    have ht_p : ∀ n m : M, PairInZ t n m ↔ MemZ n w ∧ ∃ y : M, PairInZ s n y ∧ NextOfZ y i m w v v₁ θ F₀ := fun n m => by
      rw [htp n m, ht_step_r n m]
    have htFun : IsFunZ t w θ :=
      ⟨fun n hnw => by
        obtain ⟨y, hyθ, hsy⟩ := hsFun.1 n hnw
        obtain ⟨m, hm, _⟩ := hnextOf_ex_uniq y i hyθ hiE1
        exact ⟨m, hm.1, (ht_p n m).mpr ⟨hnw, y, hsy, hm⟩⟩,
       fun n m₁ m₂ _ h1 h2 => by
         obtain ⟨hnw, y₁, hs1, hnx1⟩ := (ht_p n m₁).mp h1
         obtain ⟨_, y₂, hs2, hnx2⟩ := (ht_p n m₂).mp h2
         have hyeq : y₁ = y₂ := hsFun.2 n y₁ y₂ hnw hs1 hs2
         subst hyeq
         obtain ⟨m₀, _, hmu⟩ := hnextOf_ex_uniq y₁ i (hs_in_θ n hnw y₁ hs1) hiE1
         exact (hmu m₁ hnx1).trans (hmu m₂ hnx2).symm⟩
    have htInc : IsStrictIncZ t w := by
      refine omega_seq_strictInc hM hw hθO htFun fun n sn m m' hnw hsn htm htm' => ?_
      obtain ⟨_, y, hsy, hnx⟩ := (ht_p n m).mp htm
      obtain ⟨_, y', hsy', hnx'⟩ := (ht_p sn m').mp htm'
      have hm_lt_y' : MemZ m y' :=
        (hs_step n sn y y' hnw hsn hsy hsy').symm ▸ (hnext_spec y (hs_in_θ n hnw y hsy)).1.2.2 i m hiE1 hnx
      exact (ord_mem hθO hnx'.1).1 y' hnx'.2.1 m hm_lt_y'
    have htRan : ∀ n m : M, MemZ n w → PairInZ t n m → ∃ ξ : M, MemZ ξ θ ∧ PairInZ l ξ m := by
      intro n m _ htm
      obtain ⟨_, _, _, hnx⟩ := (ht_p n m).mp htm
      obtain ⟨k', l', hgood', hrestr', ξ', hξ'θ, hl'ξ'⟩ := hnx.2.2.1
      exact (goodPair_ran_uniq hM hw hθO hwθ hθ_succ hθ_reg hgood' hgood
        (hrestr_agree i k' l' k l hgood' hgood hrestr' hirestr) m hnx.1).mp ⟨ξ', hξ'θ, hl'ξ'⟩
    have hβ_t : ∀ z : M, MemZ z β ↔ ∃ n m : M, MemZ n w ∧ PairInZ t n m ∧ MemZ z m := fun z => by
      rw [hβ_m z]
      constructor
      · rintro ⟨n, y, hnw, hsy, hzy⟩
        obtain ⟨m, hmθ, htm⟩ := htFun.1 n hnw
        obtain ⟨_, y', hsy', hnx⟩ := (ht_p n m).mp htm
        have hyeq : y' = y := hsFun.2 n y' y hnw hsy' hsy
        exact ⟨n, m, hnw, htm, (ord_mem hθO hmθ).1 y (hyeq ▸ hnx.2.1) z hzy⟩
      · rintro ⟨n, m, hnw, htm, hzm⟩
        obtain ⟨_, y, hsy, hnx⟩ := (ht_p n m).mp htm
        obtain ⟨sn, hsn, hsnw⟩ := hw.1.2 n hnw
        obtain ⟨y', hy'θ, hsy'⟩ := hsFun.1 sn hsnw
        have hm_lt_y' : MemZ m y' :=
          (hs_step n sn y y' hnw hsn hsy hsy').symm ▸ (hnext_spec y (hs_in_θ n hnw y hsy)).1.2.2 i m hiE1 hnx
        exact ⟨sn, y', hsnw, hsy', (ord_mem hθO hy'θ).1 m hm_lt_y' z hzm⟩
    exact (goodPair_omega_closed hM hw hθO hwθ hθ_succ hθ_reg hgood).2 t β htFun htInc htRan hβ_t hβθ
  -- Step 5: Collapse `(C, ≤)` to `e : θ ≃ C`, push across `j`, and contradict `IsCritPointJ κ₀`!
  have hC_sub_θ : SubZ C θ := fun ζ hζ => ((hC_m ζ).mp hζ).1
  obtain ⟨CC, hCC⟩ := exists_cart hM C C
  let leCF : SFormulaJ := exJ 20 (exJ 21 (incl.onBoundedFormula (isPair 0 20 21) ⊓ (memJ 20 21 ⊔ eqJ 20 21)))
  have hSafeLeC : SafeJ leCF :=
    bandJ_exJ (bandJ_exJ (bandJ_inf
      (bandJ_of_band (band_isPair (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
      (bandJ_sup (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))) (bandJ_eqJ (Or.inl (by omega)) (Or.inl (by omega))))))
  obtain ⟨EC, hEC⟩ := ax_sepJ hM leCF 0 (by omega) hSafeLeC CC (fun _ => C)
  have hEC_p : ∀ u₁ u₂ : M, MemZ u₁ C → MemZ u₂ C → (PairInZ EC u₁ u₂ ↔ MemZ u₁ u₂ ∨ u₁ = u₂) :=
    fun u₁ u₂ h1 h2 => by
      constructor
      · rintro ⟨p, hp, hpE⟩
        have hp' := ((hEC p).mp hpE).2
        simp only [leCF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩] at hp'
        obtain ⟨a', b', hpa', hab'⟩ := hp'
        simp only [Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 20),
          Function.update_of_ne (by omega : (0 : ℕ) ≠ 21), Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)] at hpa' hab'
        obtain ⟨rfl, rfl⟩ := kpair_inj hM hp hpa'; exact hab'
      · intro huv
        obtain ⟨p, hp⟩ := exists_kpair hM u₁ u₂
        refine ⟨p, hp, (hEC p).mpr ⟨(hCC p).mpr ⟨u₁, u₂, h1, h2, hp⟩, ?_⟩⟩
        simp only [leCF, realize_exJ, Formula.realize_inf, Formula.realize_sup, realize_memJ, realize_eqJ,
          realize_onBoundedFormula_formula,
          r_isPair (z := 0) (a := 20) (b := 21) _ (by omega) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩]
        exact ⟨u₁, u₂, by simpa using hp, by simpa using huv⟩
  have hpwoC : IsPWO C EC := by
    refine ⟨fun u₁ u₂ h1 h2 => ?_, fun u₁ u₂ u₃ h1 h2 h3 h12 h23 => ?_, fun X hXC hXne => ?_⟩
    · rcases ord_trichotomy hM (ord_mem hθO (hC_sub_θ u₁ h1)) (ord_mem hθO (hC_sub_θ u₂ h2)) with hlt | heq | hgt
      · exact Or.inl ((hEC_p u₁ u₂ h1 h2).mpr (Or.inl hlt))
      · exact Or.inl ((hEC_p u₁ u₂ h1 h2).mpr (Or.inr heq))
      · exact Or.inr ((hEC_p u₂ u₁ h2 h1).mpr (Or.inl hgt))
    · refine (hEC_p u₁ u₃ h1 h3).mpr ?_
      rcases (hEC_p u₁ u₂ h1 h2).mp h12 with ha' | rfl
      · rcases (hEC_p u₂ u₃ h2 h3).mp h23 with hb' | rfl
        · exact Or.inl ((ord_mem hθO (hC_sub_θ u₃ h3)).1 u₂ hb' u₁ ha')
        · exact Or.inl ha'
      · exact (hEC_p u₁ u₃ h1 h3).mp h23
    · obtain ⟨m, hmX, hmin⟩ := ax_found hM X hXne
      refine ⟨m, hmX, fun y hyX ⟨hym, hnmy⟩ => ?_⟩
      rcases (hEC_p y m (hXC y hyX) (hXC m hmX)).mp hym with hlt | rfl
      · exact hmin y ⟨hlt, hyX⟩
      · exact hnmy ((hEC_p y y (hXC y hyX) (hXC y hyX)).mpr (Or.inr rfl))
  obtain ⟨τ, rC, hτO, hrC_fun, hrC_surj, hrC_le, hrC_lt⟩ := pwo_rank_collapse hM hpwoC
  have hrC_inj : ∀ u₁ u₂ ξ : M, MemZ u₁ C → MemZ u₂ C → PairInZ rC u₁ ξ → PairInZ rC u₂ ξ → u₁ = u₂ := by
    intro u₁ u₂ ξ h1 h2 hr1 hr2
    have h12 := (hEC_p u₁ u₂ h1 h2).mp ((hrC_le u₁ u₂ ξ ξ h1 h2 hr1 hr2).mpr (Or.inr rfl))
    have h21 := (hEC_p u₂ u₁ h2 h1).mp ((hrC_le u₂ u₁ ξ ξ h2 h1 hr2 hr1).mpr (Or.inr rfl))
    rcases h12 with hlt | rfl
    · rcases h21 with hgt | hEq; exact absurd hgt (fun h => mem_asymm hM hlt h); exact hEq.symm
    · rfl
  -- Invert `rC` to `e : τ → θ` with range `C`!
  let invCF : SFormulaJ := memJ 1 2 ⊓ incl.onBoundedFormula (pairIn 3 1 0)
  have hStepIC : StepSafeJ invCF :=
    bandJ_inf (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega)))
      (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
  let envIC : ℕ → M := Function.update (Function.update (fun _ => rC) 2 C) 3 rC
  obtain ⟨e, _, hep⟩ := ax_graphJ hM invCF hStepIC τ envIC (fun ξ hξτ => by
    obtain ⟨c, hcC, hrcξ⟩ := hrC_surj ξ hξτ
    refine ⟨c, ?_, fun c' hc' => ?_⟩
    · simp only [invCF, envIC, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
      simp [Function.update]; exact ⟨hcC, hrcξ⟩
    · simp only [invCF, envIC, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
        r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
          ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩] at hc'
      simp [Function.update] at hc'
      exact hrC_inj c' c ξ hc'.1 hcC hc'.2 hrcξ)
  have he_p : ∀ ξ c : M, PairInZ e ξ c ↔ MemZ ξ τ ∧ MemZ c C ∧ PairInZ rC c ξ := fun ξ c => by
    rw [hep ξ c]
    simp only [invCF, envIC, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
      r_pairIn (f := 3) (a := 1) (b := 0) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
    simp [Function.update]
  have heFun_τ : IsFunZ e τ θ :=
    ⟨fun ξ hξτ => let ⟨c, hcC, hrcξ⟩ := hrC_surj ξ hξτ; ⟨c, hC_sub_θ c hcC, (he_p ξ c).mpr ⟨hξτ, hcC, hrcξ⟩⟩,
     fun ξ c₁ c₂ _ h1 h2 => hrC_inj c₁ c₂ ξ ((he_p ξ c₁).mp h1).2.1 ((he_p ξ c₂).mp h2).2.1
       ((he_p ξ c₁).mp h1).2.2 ((he_p ξ c₂).mp h2).2.2⟩
  -- Prove `τ = θ`!
  have hτ_eq_θ : τ = θ := by
    -- First show `∀ c ∈ C, ∀ ξ, PairInZ rC c ξ → ξ ≤ c` (by Foundation on `C`)!
    have hrC_le_self : ∀ c ξ : M, MemZ c C → PairInZ rC c ξ → (MemZ ξ c ∨ ξ = c) := by
      let gtF : SFormulaJ := exJ 20 (incl.onBoundedFormula (pairIn 1 0 20) ⊓ memJ 0 20)
      have hSafeG : SafeJ gtF :=
        bandJ_exJ (bandJ_inf (bandJ_of_band (band_pairIn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))))
          (bandJ_memJ (Or.inl (by omega)) (Or.inl (by omega))))
      obtain ⟨Bad, hBad⟩ := ax_sepJ hM gtF 0 (by omega) hSafeG C (Function.update (fun _ => rC) 1 rC)
      have hBad_m : ∀ c : M, MemZ c Bad ↔ MemZ c C ∧ ∃ ξ : M, PairInZ rC c ξ ∧ MemZ c ξ := fun c => by
        rw [hBad c]; refine and_congr_right fun _ => ?_
        simp only [gtF, realize_exJ, Formula.realize_inf, realize_memJ, realize_onBoundedFormula_formula,
          r_pairIn (f := 1) (a := 0) (b := 20) _ (by omega)
            ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩]
        simp [Function.update]
      intro c ξ hcC hrcξ
      obtain ⟨ξ', hξ'τ, hrcξ'⟩ := hrC_fun.1 c hcC
      have hξτ : MemZ ξ τ := hrC_fun.2 c ξ ξ' hcC hrcξ hrcξ' ▸ hξ'τ
      rcases ord_trichotomy hM (ord_mem hτO hξτ) (ord_mem hθO (hC_sub_θ c hcC)) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exfalso
        obtain ⟨m, hmB, hmin⟩ := ax_found hM Bad ⟨c, (hBad_m c).mpr ⟨hcC, ξ, hrcξ, hgt⟩⟩
        obtain ⟨hmC, ξm, hrmξm, hm_lt_ξm⟩ := (hBad_m m).mp hmB
        obtain ⟨ξm', hξm'τ, hrm'⟩ := hrC_fun.1 m hmC
        have hξmτ : MemZ ξm τ := hrC_fun.2 m ξm ξm' hmC hrmξm hrm' ▸ hξm'τ
        have hmτ : MemZ m τ := hτO.1 ξm hξmτ m hm_lt_ξm
        obtain ⟨c', hc'C, hrc'm⟩ := hrC_surj m hmτ
        obtain ⟨h1, h2⟩ := (hrC_lt c' m m ξm hc'C hmC hrc'm hrmξm).mpr hm_lt_ξm
        have hc'_lt_m : MemZ c' m := by
          rcases (hEC_p c' m hc'C hmC).mp h1 with hlt' | rfl
          · exact hlt'
          · exact absurd ((hEC_p c' c' hc'C hc'C).mpr (Or.inr rfl)) h2
        exact hmin c' ⟨hc'_lt_m, (hBad_m c').mpr ⟨hc'C, m, hrc'm, hc'_lt_m⟩⟩
    have hτ_sub_θ : SubZ τ θ := by
      intro ξ hξτ
      obtain ⟨c, hcC, hrcξ⟩ := hrC_surj ξ hξτ
      rcases hrC_le_self c ξ hcC hrcξ with hlt | rfl
      · exact hθO.1 c (hC_sub_θ c hcC) ξ hlt
      · exact hC_sub_θ ξ hcC
    rcases ord_le_of_sub hM hτO hθO hτ_sub_θ with hlt | heq
    · exfalso
      obtain ⟨γ, hγθ, hγbd⟩ := hθ_reg τ hlt e heFun_τ
      obtain ⟨β, hβC, hγβ⟩ := hC_unb γ hγθ
      obtain ⟨ξ, hξτ, hrβξ⟩ := hrC_fun.1 β hβC
      have hβγ : MemZ β γ := hγbd ξ β hξτ ((he_p ξ β).mpr ⟨hξτ, hβC, hrβξ⟩)
      exact mem_asymm hM hγβ hβγ
    · exact heq
  subst τ
  -- Push the pure `{∈}` bijection properties of `(e, θ, C)` across `j`!
  let ePropsF : SFormula :=
    isFunF 0 1 1 ⊓
    all 10 (all 11 (all 12 ((mem 10 1 ⊓ mem 11 1 ⊓ pairIn 0 10 12 ⊓ pairIn 0 11 12) ⟹ eq 10 11))) ⊓
    all 10 (all 11 ((mem 10 1 ⊓ pairIn 0 10 11) ⟹ mem 11 2))
  have heProps_r : ∀ env' : ℕ → M, Formula.Realize ePropsF env' ↔
      IsFunZ (env' 0) (env' 1) (env' 1) ∧
      (∀ ξ₁ ξ₂ y : M, MemZ ξ₁ (env' 1) → MemZ ξ₂ (env' 1) → PairInZ (env' 0) ξ₁ y → PairInZ (env' 0) ξ₂ y → ξ₁ = ξ₂) ∧
      (∀ ξ y : M, MemZ ξ (env' 1) → PairInZ (env' 0) ξ y → MemZ y (env' 2)) := fun env' => by
    simp only [ePropsF, Formula.realize_inf, realize_all, Formula.realize_imp, realize_mem, realize_eq,
      r_isFunF (f := 0) (A := 1) (B := 1) _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      r_pairIn (f := 0) (a := 10) (b := 12) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 0) (a := 11) (b := 12) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      r_pairIn (f := 0) (a := 10) (b := 11) _ (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩,
      Function.update_self,
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 10), Function.update_of_ne (by omega : (0 : ℕ) ≠ 11),
      Function.update_of_ne (by omega : (0 : ℕ) ≠ 12),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 10), Function.update_of_ne (by omega : (1 : ℕ) ≠ 11),
      Function.update_of_ne (by omega : (1 : ℕ) ≠ 12),
      Function.update_of_ne (by omega : (2 : ℕ) ≠ 10), Function.update_of_ne (by omega : (2 : ℕ) ≠ 11),
      Function.update_of_ne (by omega : (10 : ℕ) ≠ 11), Function.update_of_ne (by omega : (10 : ℕ) ≠ 12),
      Function.update_of_ne (by omega : (11 : ℕ) ≠ 12), and_imp, and_assoc]
  have heProps : IsFunZ e θ θ ∧
      (∀ ξ₁ ξ₂ y : M, MemZ ξ₁ θ → MemZ ξ₂ θ → PairInZ e ξ₁ y → PairInZ e ξ₂ y → ξ₁ = ξ₂) ∧
      (∀ ξ y : M, MemZ ξ θ → PairInZ e ξ y → MemZ y C) :=
    ⟨heFun_τ,
     fun ξ₁ ξ₂ y _ _ h1 h2 =>
       hrC_fun.2 y ξ₁ ξ₂ ((he_p ξ₁ y).mp h1).2.1 ((he_p ξ₁ y).mp h1).2.2 ((he_p ξ₂ y).mp h2).2.2,
     fun ξ y _ h => ((he_p ξ y).mp h).2.1⟩
  let vE : ℕ → M := Function.update (Function.update (fun _ => C) 0 e) 1 θ
  have hjeProps := (heProps_r (jApp ∘ vE)).mp ((ax_elem hM ePropsF vE).mp ((heProps_r vE).mpr (by simpa [vE] using heProps)))
  simp only [vE, Function.comp, Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 0), hjθ] at hjeProps
  obtain ⟨hjeFun, hjeInj, hjeRan⟩ := hjeProps
  -- Final punch: evaluate `j(e)(κ₀) ∈ j(C) ⊆ j[θ]`!
  obtain ⟨γ, _, hjeκ₀⟩ := hjeFun.1 κ₀ hκ₀_lt_θ
  have hγ_jC : MemZ γ (jApp C) := hjeRan κ₀ γ hκ₀_lt_θ hjeκ₀
  obtain ⟨η, _, hjηγ⟩ := hjC_sub γ hγ_jC
  have hηC : MemZ η C := (j_mem hM η C).mpr (hjηγ.symm ▸ hγ_jC)
  obtain ⟨α, hαθ, hrηα⟩ := hrC_fun.1 η hηC
  have heαη : PairInZ e α η := (he_p α η).mpr ⟨hαθ, hηC, hrηα⟩
  have hje_jα : PairInZ (jApp e) (jApp α) γ := hjηγ ▸ (j_pairIn hM e α η).mp heαη
  have hjαθ : MemZ (jApp α) θ := hjθ ▸ (j_mem hM α θ).mp hαθ
  have hjα_eq_κ₀ : jApp α = κ₀ := hjeInj (jApp α) κ₀ γ hjαθ hκ₀_lt_θ hje_jα hjeκ₀
  rcases ord_trichotomy hM (ord_mem hθO hαθ) hcrit.1 with hlt | rfl | hgt
  · exact mem_irrefl hM α ((hcrit.2.2 α hlt).symm.trans hjα_eq_κ₀ ▸ hlt)
  · exact hcrit.2.1 hjα_eq_κ₀
  · have hjκ₀_lt : MemZ (jApp κ₀) κ₀ := hjα_eq_κ₀ ▸ (j_mem hM κ₀ α).mp hgt
    rcases j_ord_le hM hcrit.1 with hlt | heq
    · exact mem_asymm hM hlt hjκ₀_lt
    · exact hcrit.2.1 heq.symm

end BarrierSemantics

end GoldbergBarrierProof

theorem solution {M : Type u} [setLangJ.Structure M] [Nonempty M]
    (hM : M ⊨ reinhardtTheory) :
    let _ : ContinuumHypothesis.setLang.Structure M := incl.reduct M
    ∀ ε v₁ θ : M,
      IsEvenOrdZ ε →
      (∃ κ₀ : M, IsCritPointJ κ₀ ∧ MemZ κ₀ ε) →
      jApp ε = ε →
      (∃ s₁ : M, IsSuccZ s₁ ε ∧ IsVAtZ v₁ s₁) →
      IsThetaZ θ v₁ →
      ¬ ∃ F : M,
        (∀ α : M, MemZ α θ → ∃ f : M, PairInZ F α f ∧ IsPartSurjZ f v₁ α) ∧
        (∀ α f₁ f₂ : M, MemZ α θ → PairInZ F α f₁ → PairInZ F α f₂ → f₁ = f₂) :=
  GoldbergBarrierProof.reinhardt_no_surjection_seq_even_proof hM
