-- Prove2me | solution 1 for Lu2026OA.lem_quotient
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:31:28.750639+00:00
-- url     : https://prove2.me/submissions/b21af357-7607-4f14-a2a5-8e0e76d8260f

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G)
    (h₁ : HasDMAdder H) (h₂ : HasDMAdder (G ⧸ H)) : HasDMAdder G := by
  classical
  obtain ⟨D1, w1, hD1, hw1b, hw1⟩ := h₁
  obtain ⟨D2, w2, hD2, hw2b, hw2⟩ := h₂
  let π : G → G ⧸ H := fun g => (g : G ⧸ H)
  let s : G ⧸ H → G := fun q => q.out
  have hs : ∀ q, π (s q) = q := fun q => QuotientAddGroup.out_eq' q
  have hπadd : ∀ a b, π (a + b) = π a + π b := fun a b => QuotientAddGroup.mk_add (N := H) a b
  have hπsub : ∀ a b, π (a - b) = π a - π b := fun a b => QuotientAddGroup.mk_sub (N := H) a b
  have hπH : ∀ x : H, π (x : G) = 0 := fun x => (QuotientAddGroup.eq_zero_iff _).mpr x.2
  have hmem : ∀ g, g - s (π g) ∈ H := by
    intro g
    rw [← QuotientAddGroup.eq_zero_iff]
    show π (g - s (π g)) = 0
    rw [hπsub, hs, sub_self]
  let hh : G → H := fun g => ⟨g - s (π g), hmem g⟩
  have hdec : ∀ g, g = (hh g : G) + s (π g) := by intro g; simp [hh]
  let P : (G → G) → (H → H) → (G ⧸ H → G ⧸ H) → Prop := fun Φ e1 e2 =>
    (∀ g, π (Φ g) = e2 (π g)) ∧
      (∀ g g', π g = π g' → Φ g - Φ g' = (e1 (hh g) : G) - (e1 (hh g') : G))
  have Pbase : ∀ x y, P (fun g => (x (hh g) : G) + s (y (π g))) x y := by
    intro x y
    refine ⟨fun g => ?_, fun g g' hq => ?_⟩
    · show π ((x (hh g) : G) + s (y (π g))) = y (π g)
      rw [hπadd, hπH, hs, zero_add]
    · show (x (hh g) : G) + s (y (π g)) - ((x (hh g') : G) + s (y (π g'))) = _
      rw [hq]; abel
  have Psub : ∀ Φ Ψ e1 e2 f1 f2, P Φ e1 e2 → P Ψ f1 f2 → P (Φ - Ψ) (e1 - f1) (e2 - f2) := by
    rintro Φ Ψ e1 e2 f1 f2 ⟨h1, h2⟩ ⟨k1, k2⟩
    refine ⟨fun g => ?_, fun g g' hq => ?_⟩
    · simp only [Pi.sub_apply]; rw [hπsub, h1, k1]
    · simp only [Pi.sub_apply, AddSubgroup.coe_sub]
      rw [show Φ g - Ψ g - (Φ g' - Ψ g') = (Φ g - Φ g') - (Ψ g - Ψ g') by abel, h2 g g' hq, k2 g g' hq]
      abel
  have Padd : ∀ Φ Ψ e1 e2 f1 f2, P Φ e1 e2 → P Ψ f1 f2 → P (Φ + Ψ) (e1 + f1) (e2 + f2) := by
    rintro Φ Ψ e1 e2 f1 f2 ⟨h1, h2⟩ ⟨k1, k2⟩
    refine ⟨fun g => ?_, fun g g' hq => ?_⟩
    · simp only [Pi.add_apply]; rw [hπadd, h1, k1]
    · simp only [Pi.add_apply, AddSubgroup.coe_add]
      rw [show Φ g + Ψ g - (Φ g' + Ψ g') = (Φ g - Φ g') + (Ψ g - Ψ g') by abel, h2 g g' hq, k2 g g' hq]
      abel
  have Pbij : ∀ Φ e1 e2, P Φ e1 e2 → Function.Injective e1 → Function.Injective e2 →
      Function.Bijective Φ := by
    rintro Φ e1 e2 ⟨h1, h2⟩ i1 i2
    apply Finite.injective_iff_bijective.mp
    intro g g' he
    have hq : π g = π g' := i2 (by rw [← h1, ← h1, he])
    have h3 := h2 g g' hq
    rw [he, sub_self] at h3
    have he1 : e1 (hh g) = e1 (hh g') := Subtype.ext (sub_eq_zero.mp h3.symm)
    have h4 := i1 he1
    rw [hdec g, hdec g', h4, hq]
  let D : Fin 4 → G → G := fun i g => (D1 i (hh g) : G) + s (D2 i (π g))
  let w : G → G := fun g => (w1 (hh g) : G) + s (w2 (π g))
  have Prow : ∀ i, P (withAdder D w i) (withAdder D1 w1 i) (withAdder D2 w2 i) := by
    intro i
    by_cases hi : (i : ℕ) < 2
    · have e0 : withAdder D w i = D i := by funext j; simp [withAdder, hi]
      have e1 : withAdder D1 w1 i = D1 i := by funext j; simp [withAdder, hi]
      have e2 : withAdder D2 w2 i = D2 i := by funext j; simp [withAdder, hi]
      rw [e0, e1, e2]; exact Pbase _ _
    · have e0 : withAdder D w i = D i + w := by funext j; simp [withAdder, hi]
      have e1 : withAdder D1 w1 i = D1 i + w1 := by funext j; simp [withAdder, hi]
      have e2 : withAdder D2 w2 i = D2 i + w2 := by funext j; simp [withAdder, hi]
      rw [e0, e1, e2]; exact Padd _ _ _ _ _ _ (Pbase _ _) (Pbase _ _)
  refine ⟨D, w, ?_, ?_, ?_⟩
  · intro a b hab
    exact Pbij _ _ _ (Psub _ _ _ _ _ _ (Pbase (D1 a) (D2 a)) (Pbase (D1 b) (D2 b)))
      (hD1 a b hab).1 (hD2 a b hab).1
  · exact Pbij _ _ _ (Pbase w1 w2) hw1b.1 hw2b.1
  · intro a b hab
    exact Pbij _ _ _ (Psub _ _ _ _ _ _ (Prow a) (Prow b)) (hw1 a b hab).1 (hw2 a b hab).1


