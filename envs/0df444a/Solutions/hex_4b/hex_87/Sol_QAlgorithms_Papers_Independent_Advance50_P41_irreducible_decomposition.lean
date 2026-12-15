-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P41.irreducible_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:32:50.465109+00:00
-- url     : https://prove2.me/submissions/c0430538-ac17-460c-9fb9-67e7b995f45c

import Definitions.hex_90.hex_e3.Def_QAlgorithms_Papers_Independent_Advance50_P41

noncomputable section

open QAlgorithms.Papers.Independent.Advance50.P41

open Filter

open scoped Topology BigOperators Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

namespace P41IrrHelpers

variable {X A C : Type} [Fintype A] [Fintype C]

lemma label_eq_iff (s : ProductPureSource X A C) (x z : X) :
    s.label x = s.label z ↔ Relation.EqvGen s.adjacent x z := by
  unfold ProductPureSource.label
  exact Quotient.eq (r := Relation.EqvGen.setoid s.adjacent)

lemma eq_of_adjacent_of_decomp (s : ProductPureSource X A C) {Y : Type} (h : X → Y)
    (hd : s.IsDecomposition h) {x z : X} (hxz : s.adjacent x z) : h x = h z := by
  by_contra hne
  apply hxz
  exact hd.2.2 (h x) (h z) hne _ (Submodule.subset_span ⟨x, rfl, rfl⟩) _
    (Submodule.subset_span ⟨z, rfl, rfl⟩)

lemma eq_of_eqvGen_of_decomp (s : ProductPureSource X A C) {Y : Type} (h : X → Y)
    (hd : s.IsDecomposition h) {x z : X} (hxz : Relation.EqvGen s.adjacent x z) : h x = h z := by
  induction hxz with
  | rel a b hab => exact eq_of_adjacent_of_decomp s h hd hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma eqvGen_of_subtype {Y : Type} (s : ProductPureSource X A C) (h : X → Y) (y : Y)
    {u v : {x // h x = y}}
    (huv : Relation.EqvGen (fun a b : {x // h x = y} => s.adjacent a.val b.val) u v) :
    Relation.EqvGen s.adjacent u.val v.val := by
  induction huv with
  | rel a b hab => exact Relation.EqvGen.rel _ _ hab
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma subtype_of_eqvGen (s : ProductPureSource X A C) (y : IrreducibleLabel s)
    {a b : X} (hab : Relation.EqvGen s.adjacent a b) :
    ∀ (ha : s.label a = y) (hb : s.label b = y),
      Relation.EqvGen (fun u v : {x // s.label x = y} => s.adjacent u.val v.val)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction hab with
  | rel a b h => intro ha hb; exact Relation.EqvGen.rel _ _ h
  | refl a => intro ha hb; exact Relation.EqvGen.refl _
  | symm a b _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c h1 _ ih1 ih2 =>
    intro ha hc
    have hb : s.label b = y := ((label_eq_iff s a b).2 h1).symm.trans ha
    exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)

lemma label_isDecomposition (s : ProductPureSource X A C) : s.IsDecomposition s.label := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    induction y using Quotient.inductionOn with
    | h x => exact ⟨x, rfl⟩
  · intro y u v
    have h1 : Relation.EqvGen s.adjacent u.val v.val := (label_eq_iff s _ _).1 (u.2.trans v.2.symm)
    exact subtype_of_eqvGen s y h1 u.2 v.2
  · intro y z hyz u hu v hv
    have hortho : Submodule.IsOrtho (s.fiberSpan s.label y) (s.fiberSpan s.label z) := by
      unfold ProductPureSource.fiberSpan
      rw [Submodule.isOrtho_span]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
      by_contra hne
      have : s.label x = s.label w := (label_eq_iff s x w).2 (Relation.EqvGen.rel _ _ hne)
      exact hyz (hx.symm.trans (this.trans hw))
    exact hortho.inner_eq hu hv

end P41IrrHelpers

open P41IrrHelpers in
theorem solution {X A C : Type} [Fintype A] [Fintype C] [Countable X]
    (s : ProductPureSource X A C) (hs : s.Valid) :
    s.IsDecomposition s.label ∧
    (∀ y : IrreducibleLabel s, 0 < s.componentProbability y ∧
      HasSum (fun x : {x // s.label x = y} => s.conditionalProbability y x.val) 1) ∧
    HasSum s.componentProbability 1 ∧
    (∀ x, s.componentProbability (s.label x) *
      s.conditionalProbability (s.label x) x = s.law.weight x) ∧
    (∀ (Y : Type) (h : X → Y), s.IsDecomposition h →
      ∃ e : IrreducibleLabel s ≃ Y, ∀ x, e (s.label x) = h x) := by
  have hw := s.law.summable
  have hnn := s.law.nonnegative
  -- fiber sums
  have hfib : ∀ y : IrreducibleLabel s,
      HasSum (fun x : {x // s.label x = y} => s.law.weight x) (s.componentProbability y) := by
    intro y
    have h1 : Summable (fun x : {x // s.label x = y} => s.law.weight x) :=
      hw.subtype {x | s.label x = y}
    have h2 := h1.hasSum
    convert h2 using 1
    unfold ProductPureSource.componentProbability
    exact (tsum_congr fun x => by simp [Set.indicator_apply]).trans
      (tsum_subtype {x | s.label x = y} s.law.weight).symm
  have hpos : ∀ y : IrreducibleLabel s, 0 < s.componentProbability y := by
    intro y
    induction y using Quotient.inductionOn with
    | h x0 =>
      have hle : s.law.weight x0 ≤ s.componentProbability (s.label x0) := by
        have := (hfib (s.label x0)).summable.le_tsum ⟨x0, rfl⟩ (fun j _ => hnn _)
        rw [(hfib (s.label x0)).tsum_eq] at this
        exact this
      exact lt_of_lt_of_le (hs.1 x0) hle
  refine ⟨label_isDecomposition s, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨hpos y, ?_⟩
    have := (hfib y).div_const (s.componentProbability y)
    rw [div_self (hpos y).ne'] at this
    have e : (fun x : {x // s.label x = y} => s.conditionalProbability y x.val) =
        fun i : {x // s.label x = y} => s.law.weight i.val / s.componentProbability y := by
      funext x
      simp [ProductPureSource.conditionalProbability, x.2]
    rw [e]; exact this
  · have htot : HasSum s.law.weight 1 := by
      have := hw.hasSum; rwa [s.law.total] at this
    have hsig : HasSum (fun p : (Σ y : IrreducibleLabel s, {x // s.label x = y}) =>
        s.law.weight p.2.val) 1 := by
      have := (Equiv.sigmaFiberEquiv s.label).hasSum_iff.2 htot
      convert this using 1
      funext p; rfl
    exact hsig.sigma (fun y => hfib y)
  · intro x
    simp only [ProductPureSource.conditionalProbability, if_true]
    field_simp [(hpos (s.label x)).ne']
  · intro Y h hd
    let f : IrreducibleLabel s → Y := Quotient.lift h (fun a b hab =>
      eq_of_eqvGen_of_decomp s h hd hab)
    have hinj : Function.Injective f := by
      intro p q
      induction p using Quotient.inductionOn with
      | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        intro hab
        change h a = h b at hab
        have := hd.2.1 (h b) ⟨a, hab⟩ ⟨b, rfl⟩
        exact (label_eq_iff s a b).2 (eqvGen_of_subtype s h (h b) this)
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := hd.1 y
      exact ⟨s.label x, hx⟩
    exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => rfl⟩
