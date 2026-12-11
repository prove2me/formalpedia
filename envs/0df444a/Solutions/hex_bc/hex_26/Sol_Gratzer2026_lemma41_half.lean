-- Prove2me | solution 1 for Gratzer2026.lemma41_half
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T10:34:18.745879+00:00
-- url     : https://prove2.me/submissions/974c9417-8aa8-48c7-a19b-e566a99a932b

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026.Lemma41Aux

variable {L : Type*} [Lattice L]

theorem conv (θ : LatticeCon L) {p m q : L} (hpm : p ≤ m) (hmq : m ≤ q) :
    θ.r p q ↔ θ.r p m ∧ θ.r m q := by
  constructor
  · intro h
    have h1 : θ.r m q := by
      have := θ.sup (θ.refl m) h
      rwa [sup_eq_left.2 hpm, sup_eq_right.2 hmq] at this
    exact ⟨θ.trans h (θ.symm h1), h1⟩
  · rintro ⟨h1, h2⟩
    exact θ.trans h1 h2

theorem lattice_con_ext {θ ψ : LatticeCon L} (h : ∀ p q, θ.r p q ↔ ψ.r p q) : θ = ψ := by
  obtain ⟨⟨r, hr⟩, hi, hs⟩ := θ
  obtain ⟨⟨r', hr'⟩, hi', hs'⟩ := ψ
  have : r = r' := funext fun p => funext fun q => propext (h p q)
  subst this
  rfl

/-- Restriction of a congruence to a sublattice. -/
def res (T : Sublattice L) (θ : LatticeCon L) : LatticeCon T where
  r u v := θ.r u.1 v.1
  iseqv := ⟨fun u => θ.refl u.1, fun h => θ.symm h, fun h h' => θ.trans h h'⟩
  inf h h' := θ.inf h h'
  sup h h' := θ.sup h h'

section

variable {T : Sublattice L} {c : L} (hT : (T : Set L) = {c}ᶜ) {a b x : L}
  (hac : a ⋖ c) (hcb : c ⋖ b) (hxc : x ≠ c) (hax : a < x) (hxb : x < b)
include hT hac hcb hxc hax hxb

theorem memT {y : L} : y ∈ T ↔ y ≠ c := by
  have := Set.ext_iff.1 hT y
  simpa using this

theorem below {y : L} (hy : y < c) : y ≤ a := by
  have hyT : y ∈ T := (memT hT hac hcb hxc hax hxb).2 hy.ne
  have haT : a ∈ T := (memT hT hac hcb hxc hax hxb).2 hac.lt.ne
  have hne : y ⊔ a ≠ c := (memT hT hac hcb hxc hax hxb).1 (T.supClosed hyT haT)
  have hlt : y ⊔ a < c := lt_of_le_of_ne (sup_le hy.le hac.lt.le) hne
  have : y ⊔ a = a := by
    by_contra h
    exact hac.2 (lt_of_le_of_ne le_sup_right (Ne.symm h)) hlt
  exact sup_eq_right.1 this

theorem above {y : L} (hy : c < y) : b ≤ y := by
  have hyT : y ∈ T := (memT hT hac hcb hxc hax hxb).2 hy.ne'
  have hbT : b ∈ T := (memT hT hac hcb hxc hax hxb).2 hcb.lt.ne'
  have hne : y ⊓ b ≠ c := (memT hT hac hcb hxc hax hxb).1 (T.infClosed hyT hbT)
  have hlt : c < y ⊓ b := lt_of_le_of_ne (le_inf hy.le hcb.lt.le) (Ne.symm hne)
  have : y ⊓ b = b := by
    by_contra h
    exact hcb.2 hlt (lt_of_le_of_ne inf_le_right h)
  exact inf_eq_right.1 this

theorem cx_inf : c ⊓ x = a := by
  have hle : a ≤ c ⊓ x := le_inf hac.lt.le hax.le
  rcases lt_or_eq_of_le (inf_le_left : c ⊓ x ≤ c) with h | h
  · exact le_antisymm (below hT hac hcb hxc hax hxb h) hle
  · exfalso
    have hcx : c < x := lt_of_le_of_ne (h ▸ inf_le_right) (Ne.symm hxc)
    exact hcb.2 hcx hxb

theorem cx_sup : c ⊔ x = b := by
  have hle : c ⊔ x ≤ b := sup_le hcb.lt.le hxb.le
  rcases lt_or_eq_of_le (le_sup_left : c ≤ c ⊔ x) with h | h
  · exact le_antisymm hle (above hT hac hcb hxc hax hxb h)
  · exfalso
    have hxc' : x < c := lt_of_le_of_ne (h ▸ le_sup_right) hxc
    exact hac.2 hax hxc'

theorem key_a (θ : LatticeCon L) : θ.r a c ↔ θ.r x b := by
  constructor
  · intro h
    have := θ.sup h (θ.refl x)
    rwa [sup_eq_right.2 hax.le, cx_sup hT hac hcb hxc hax hxb] at this
  · intro h
    have := θ.inf (θ.refl c) h
    rwa [inf_eq_left.2 hcb.lt.le, cx_inf hT hac hcb hxc hax hxb] at this

theorem key_b (θ : LatticeCon L) : θ.r c b ↔ θ.r a x := by
  constructor
  · intro h
    have := θ.inf h (θ.refl x)
    rwa [cx_inf hT hac hcb hxc hax hxb, inf_eq_right.2 hxb.le] at this
  · intro h
    have := θ.sup (θ.refl c) h
    rwa [sup_eq_left.2 hac.lt.le, cx_sup hT hac hcb hxc hax hxb] at this

theorem agree_c (θ ψ : LatticeCon L)
    (hag : ∀ p q, p ≠ c → q ≠ c → (θ.r p q ↔ ψ.r p q)) (y : L) (hy : y ≠ c) :
    θ.r c y ↔ ψ.r c y := by
  have ha : a ≠ c := hac.lt.ne
  have hb : b ≠ c := hcb.lt.ne'
  by_cases h1 : y < c
  · have hya := below hT hac hcb hxc hax hxb h1
    have e : ∀ φ : LatticeCon L, φ.r c y ↔ φ.r y a ∧ φ.r x b := fun φ => by
      rw [← key_a hT hac hcb hxc hax hxb φ, ← conv φ hya hac.lt.le]
      exact ⟨φ.symm, φ.symm⟩
    rw [e θ, e ψ, hag y a hy ha, hag x b hxc hb]
  by_cases h2 : c < y
  · have hby := above hT hac hcb hxc hax hxb h2
    have e : ∀ φ : LatticeCon L, φ.r c y ↔ φ.r a x ∧ φ.r b y := fun φ => by
      rw [← key_b hT hac hcb hxc hax hxb φ, ← conv φ hcb.lt.le hby]
    rw [e θ, e ψ, hag a x ha hxc, hag b y hb hy]
  · have hi : c ⊓ y ≠ c := by
      intro h
      exact h2 (lt_of_le_of_ne (h ▸ inf_le_right) (Ne.symm hy))
    have hs : c ⊔ y ≠ c := by
      intro h
      exact h1 (lt_of_le_of_ne (h ▸ le_sup_right) hy)
    rw [← θ.r_inf_sup_iff, ← ψ.r_inf_sup_iff, hag _ _ hi hs]

theorem res_injective : Function.Injective (res (L := L) T) := by
  intro θ ψ h
  have hag : ∀ p q, p ≠ c → q ≠ c → (θ.r p q ↔ ψ.r p q) := by
    intro p q hp hq
    have := congrArg (fun φ : LatticeCon T => φ.r ⟨p, (memT hT hac hcb hxc hax hxb).2 hp⟩
      ⟨q, (memT hT hac hcb hxc hax hxb).2 hq⟩) h
    exact Iff.of_eq this
  apply lattice_con_ext
  intro p q
  by_cases hp : p = c
  · subst hp
    by_cases hq : q = p
    · subst hq
      exact ⟨fun _ => ψ.refl _, fun _ => θ.refl _⟩
    · exact agree_c hT hac hcb hxc hax hxb θ ψ hag q hq
  · by_cases hq : q = c
    · subst hq
      have := agree_c hT hac hcb hxc hax hxb θ ψ hag p hp
      exact ⟨fun h => ψ.symm (this.1 (θ.symm h)), fun h => θ.symm (this.2 (ψ.symm h))⟩
    · exact hag p q hp hq

end

instance finite_con [Finite L] : Finite (LatticeCon L) :=
  Finite.of_injective (fun θ : LatticeCon L => θ.r) fun θ ψ h =>
    lattice_con_ext fun p q => Iff.of_eq (congrFun (congrFun h p) q)

end Gratzer2026.Lemma41Aux

open Gratzer2026 Gratzer2026.Lemma41Aux in
theorem solution {L : Type*} [Lattice L] [Fintype L] (T : Sublattice L) (c : L)
    (hT : (T : Set L) = {c}ᶜ) {a b x : L} (hac : a ⋖ c) (hcb : c ⋖ b) (hxc : x ≠ c)
    (hax : a < x) (hxb : x < b) : cd L ≤ cd T / 2 := by
  classical
  have hnum : numCon L ≤ numCon T :=
    Nat.card_le_card_of_injective _ (res_injective hT hac hcb hxc hax hxb)
  have hcardT : Nat.card T = Nat.card L - 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun y => memT hT hac hcb hxc hax hxb (y := y)),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_ne_eq c
  have hL2 : 2 ≤ Nat.card L := by
    rw [Nat.card_eq_fintype_card]
    have : ({a, c} : Finset L).card = 2 := Finset.card_pair hac.lt.ne
    rw [← this]
    exact Finset.card_le_univ _
  unfold cd
  rw [hcardT]
  obtain ⟨m, hm⟩ : ∃ m, Nat.card L = m + 2 := ⟨Nat.card L - 2, by omega⟩
  rw [hm, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, pow_succ,
    div_div]
  gcongr
