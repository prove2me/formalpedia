-- Prove2me | solution 1 for Gratzer2026.eq42_N0_lt_N1
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:29:26.671816+00:00
-- url     : https://prove2.me/submissions/f2b871d2-8f51-42d5-9b77-ffcc11dcce9e

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

universe u

private lemma lc_r_inj {α : Type*} [Lattice α] : Function.Injective (fun θ : LatticeCon α => θ.r) := by
  rintro ⟨⟨r1, h1⟩, i1, s1⟩ ⟨⟨r2, h2⟩, i2, s2⟩ h
  simp only at h
  subst h
  rfl

private def botCon (α : Type*) [Lattice α] : LatticeCon α where
  r := Eq
  iseqv := eq_equivalence
  inf := by rintro _ _ _ _ rfl rfl; rfl
  sup := by rintro _ _ _ _ rfl rfl; rfl

private abbrev L3 : Type u := ULift.{u} (Fin 3)

private def cc : L3.{u} := ⟨1⟩

private def T3 : Sublattice L3.{u} where
  carrier := {cc}ᶜ
  supClosed' := by
    intro x hx y hy
    rcases le_total x y with h | h
    · simpa [sup_eq_right.2 h] using hy
    · simpa [sup_eq_left.2 h] using hx
  infClosed' := by
    intro x hx y hy
    rcases le_total x y with h | h
    · simpa [inf_eq_left.2 h] using hx
    · simpa [inf_eq_right.2 h] using hy

private lemma T3_coe : ((T3.{u} : Sublattice L3.{u}) : Set L3.{u}) = {cc}ᶜ := rfl

private def aa : T3.{u} := ⟨⟨0⟩, by simp [T3, cc]⟩
private def bb : T3.{u} := ⟨⟨2⟩, by simp [T3, cc]⟩

private lemma T3_cases (x : T3.{u}) : x = aa ∨ x = bb := by
  rcases x with ⟨⟨x⟩, hx⟩
  have hx' : x ≠ 1 := by
    intro h; subst h; exact hx rfl
  fin_cases x
  · left; rfl
  · exact absurd rfl hx'
  · right; rfl

private theorem aux : ¬ (∀ {L : Type u} [Lattice L] [Fintype L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ)
    (a b : T) (hac : (a : L) ⋖ c) (hcb : c ⋖ (b : L))
    (hup : ∀ z : T, a < z → b ≤ z) (hdown : ∀ z : T, z < b → z ≤ a),
    Nat.card {θ : LatticeCon T // ¬ θ.r a b} < Nat.card {θ : LatticeCon T // θ.r a b}) := by
  intro H
  have hac : ((aa.{u} : T3.{u}) : L3.{u}) ⋖ cc := by
    refine ⟨?_, ?_⟩
    · show (0 : Fin 3) < 1; decide
    · rintro ⟨z⟩ h1 h2
      change (0 : Fin 3) < z at h1
      change z < (1 : Fin 3) at h2
      omega
  have hcb : (cc : L3.{u}) ⋖ ((bb.{u} : T3.{u}) : L3.{u}) := by
    refine ⟨?_, ?_⟩
    · show (1 : Fin 3) < 2; decide
    · rintro ⟨z⟩ h1 h2
      change (1 : Fin 3) < z at h1
      change z < (2 : Fin 3) at h2
      omega
  have hup : ∀ z : T3.{u}, aa < z → bb ≤ z := by
    intro z hz
    rcases T3_cases z with rfl | rfl
    · exact absurd hz (lt_irrefl _)
    · exact le_rfl
  have hdown : ∀ z : T3.{u}, z < bb → z ≤ aa := by
    intro z hz
    rcases T3_cases z with rfl | rfl
    · exact le_rfl
    · exact absurd hz (lt_irrefl _)
  have key := @H L3.{u} _ _ T3 cc T3_coe aa bb hac hcb hup hdown
  have : Finite (LatticeCon T3.{u}) := Finite.of_injective _ lc_r_inj
  have h1 : Nat.card {θ : LatticeCon T3.{u} // θ.r aa bb} ≤ 1 := by
    apply Finite.card_le_one_iff_subsingleton.mpr
    constructor
    rintro ⟨θ1, h1⟩ ⟨θ2, h2⟩
    apply Subtype.ext
    apply lc_r_inj
    funext x y
    apply propext
    have all : ∀ θ : LatticeCon T3.{u}, θ.r aa bb → θ.r x y := by
      intro θ h
      have hba : θ.r bb aa := θ.symm h
      rcases T3_cases x with rfl | rfl <;> rcases T3_cases y with rfl | rfl <;>
        first | exact θ.refl _ | assumption
    exact ⟨fun _ => all θ2 h2, fun _ => all θ1 h1⟩
  have h0 : 1 ≤ Nat.card {θ : LatticeCon T3.{u} // ¬ θ.r aa bb} := by
    have : Nonempty {θ : LatticeCon T3.{u} // ¬ θ.r aa bb} := by
      refine ⟨⟨botCon _, ?_⟩⟩
      intro h
      have : (aa.{u} : T3.{u}) = bb := h
      have := congrArg (fun x : T3.{u} => (x : L3.{u}).down) this
      simp [aa, bb] at this
    exact Finite.card_pos
  omega

theorem solution : ¬ (∀ {L : Type} [Lattice L] [Fintype L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ)
    (a b : T) (hac : (a : L) ⋖ c) (hcb : c ⋖ (b : L))
    (hup : ∀ z : T, a < z → b ≤ z) (hdown : ∀ z : T, z < b → z ≤ a),
    Nat.card {θ : LatticeCon T // ¬ θ.r a b} < Nat.card {θ : LatticeCon T // θ.r a b}) := aux.{0}

