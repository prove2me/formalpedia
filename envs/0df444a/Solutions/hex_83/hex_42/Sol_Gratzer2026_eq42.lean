-- Prove2me | solution 1 for Gratzer2026.eq42
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:35:26.434026+00:00
-- url     : https://prove2.me/submissions/02a29ccb-9f67-40d3-a65f-92c8950c956a

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

namespace Eq42Aux

lemma lc_r_inj {α : Type*} [Lattice α] : Function.Injective (fun θ : LatticeCon α => θ.r) := by
  rintro ⟨⟨r1, h1⟩, i1, s1⟩ ⟨⟨r2, h2⟩, i2, s2⟩ h
  simp only at h
  subst h
  rfl

lemma lc_ext {α : Type*} [Lattice α] {θ1 θ2 : LatticeCon α} (h : ∀ x y, θ1.r x y ↔ θ2.r x y) :
    θ1 = θ2 := lc_r_inj (funext fun x => funext fun y => propext (h x y))

/-- pull back a congruence along a map preserving joins and meets -/
def comapCon {α β : Type*} [Lattice α] [Lattice β] (f : α → β)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (φ : LatticeCon β) : LatticeCon α where
  r x y := φ.r (f x) (f y)
  iseqv := ⟨fun x => φ.refl _, fun h => φ.symm h, fun h1 h2 => φ.trans h1 h2⟩
  inf := by
    intro w x y z h1 h2
    show φ.r (f (w ⊓ y)) (f (x ⊓ z))
    rw [hi, hi]; exact φ.inf h1 h2
  sup := by
    intro w x y z h1 h2
    show φ.r (f (w ⊔ y)) (f (x ⊔ z))
    rw [hs, hs]; exact φ.sup h1 h2

def infCon {α : Type*} [Lattice α] (θ1 θ2 : LatticeCon α) : LatticeCon α where
  r x y := θ1.r x y ∧ θ2.r x y
  iseqv := ⟨fun x => ⟨θ1.refl _, θ2.refl _⟩, fun h => ⟨θ1.symm h.1, θ2.symm h.2⟩,
    fun h1 h2 => ⟨θ1.trans h1.1 h2.1, θ2.trans h1.2 h2.2⟩⟩
  inf := fun h1 h2 => ⟨θ1.inf h1.1 h2.1, θ2.inf h1.2 h2.2⟩
  sup := fun h1 h2 => ⟨θ1.sup h1.1 h2.1, θ2.sup h1.2 h2.2⟩

def restr {L : Type*} [Lattice L] (T : Sublattice L) (θ : LatticeCon L) : LatticeCon T where
  r x y := θ.r x y
  iseqv := ⟨fun x => θ.refl _, fun h => θ.symm h, fun h1 h2 => θ.trans h1 h2⟩
  inf := by
    intro w x y z h1 h2
    show θ.r ((w ⊓ y : T) : L) ((x ⊓ z : T) : L)
    simpa using θ.inf h1 h2
  sup := by
    intro w x y z h1 h2
    show θ.r ((w ⊔ y : T) : L) ((x ⊔ z : T) : L)
    simpa using θ.sup h1 h2

lemma convex {α : Type*} [Lattice α] (θ : LatticeCon α) {u v w : α} (h : θ.r u w)
    (huv : u ≤ v) (hvw : v ≤ w) : θ.r v w := by
  have := θ.sup (θ.refl v) h
  rwa [sup_eq_left.2 huv, sup_eq_right.2 hvw] at this

section
variable {L : Type*} [Lattice L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ)

include hT in
lemma memT (x : L) : x ∈ T ↔ x ≠ c := by
  rw [← SetLike.mem_coe, hT]; simp

open Classical in
/-- the map sending `c` to `e` and fixing everything else -/
noncomputable def fe (e : T) (x : L) : T :=
  if h : x = c then e else ⟨x, (memT T c hT x).2 h⟩

lemma fe_c (e : T) : fe T c hT e c = e := by simp [fe]

lemma fe_ne (e : T) {x : L} (h : x ≠ c) : (fe T c hT e x : L) = x := by simp [fe, h]

lemma fe_T (e : T) (z : T) : fe T c hT e z = z := by
  apply Subtype.ext
  exact fe_ne T c hT e ((memT T c hT z).1 z.2)

variable (a b : T) (hac : (a : L) ⋖ c) (hcb : c ⋖ (b : L))
    (hup : ∀ z : T, a < z → b ≤ z) (hdown : ∀ z : T, z < b → z ≤ a)

include hT hac hcb hup in
lemma sup_a (z : T) (hz : ¬ (z : L) ≤ a) : c ⊔ (z : L) = a ⊔ z := by
  have h1 : (a : L) < ((a ⊔ z : T) : L) := by
    simp only [Sublattice.coe_sup]
    exact lt_of_le_of_ne le_sup_left (fun h => hz (h ▸ le_sup_right))
  have h2' : (b : L) ≤ (a : L) ⊔ z := by simpa using Subtype.coe_le_coe.2 (hup (a ⊔ z) h1)
  apply le_antisymm
  · exact sup_le (hcb.le.trans h2') le_sup_right
  · exact sup_le_sup_right hac.le _

include hT hac hcb hup in
lemma sup_b (z : T) (hz : ¬ (z : L) ≤ a) : c ⊔ (z : L) = b ⊔ z := by
  have h1 : (a : L) < ((a ⊔ z : T) : L) := by
    simp only [Sublattice.coe_sup]
    exact lt_of_le_of_ne le_sup_left (fun h => hz (h ▸ le_sup_right))
  have h2' : (b : L) ≤ (a : L) ⊔ z := by simpa using Subtype.coe_le_coe.2 (hup (a ⊔ z) h1)
  apply le_antisymm
  · exact sup_le_sup_right hcb.le _
  · exact sup_le (h2'.trans (sup_le_sup_right hac.le _)) le_sup_right

include hT hac hcb hdown in
lemma inf_b (z : T) (hz : ¬ (b : L) ≤ z) : c ⊓ (z : L) = b ⊓ z := by
  have h1 : ((b ⊓ z : T) : L) < (b : L) := by
    simp only [Sublattice.coe_inf]
    exact lt_of_le_of_ne inf_le_left (fun h => hz (h ▸ inf_le_right))
  have h2' : (b : L) ⊓ z ≤ (a : L) := by simpa using Subtype.coe_le_coe.2 (hdown (b ⊓ z) h1)
  apply le_antisymm
  · exact inf_le_inf_right _ hcb.le
  · exact le_inf (h2'.trans hac.le) inf_le_right

include hT hac hcb hdown in
lemma inf_a (z : T) (hz : ¬ (b : L) ≤ z) : c ⊓ (z : L) = a ⊓ z := by
  have h1 : ((b ⊓ z : T) : L) < (b : L) := by
    simp only [Sublattice.coe_inf]
    exact lt_of_le_of_ne inf_le_left (fun h => hz (h ▸ inf_le_right))
  have h2' : (b : L) ⊓ z ≤ (a : L) := by simpa using Subtype.coe_le_coe.2 (hdown (b ⊓ z) h1)
  apply le_antisymm
  · exact le_inf ((inf_le_inf_right _ hcb.le).trans h2') inf_le_right
  · exact inf_le_inf_right _ hac.le

end

section
variable {L : Type*} [Lattice L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ)

open Classical in
lemma fe_val (e : T) (x : L) : (fe T c hT e x : L) = if x = c then (e : L) else x := by
  by_cases h : x = c
  · subst h; simp [fe_c]
  · simp [fe_ne T c hT e h, h]

variable (a b e : T) (hac : (a : L) ≤ c) (hcb : c ≤ (b : L))
  (hS : ∀ z : T, (z : L) ≤ a → (z : L) ≤ e) (hS' : ∀ z : T, ¬ (z : L) ≤ a → c ⊔ (z : L) = (e : L) ⊔ (z : L))
  (hI : ∀ z : T, (b : L) ≤ z → (e : L) ≤ z) (hI' : ∀ z : T, ¬ (b : L) ≤ z → c ⊓ (z : L) = (e : L) ⊓ (z : L))

include hac hS hS' in
lemma fe_sup_c (y : L) (hy : y ≠ c) : (fe T c hT e (c ⊔ y) : L) = (e : L) ⊔ y := by
  have hyT : y ∈ T := (memT T c hT y).2 hy
  by_cases hya : y ≤ a
  · have h1 : c ⊔ y = c := sup_eq_left.2 (hya.trans hac)
    rw [h1, fe_c, sup_eq_left.2 (hS ⟨y, hyT⟩ hya)]
  · have h1 := hS' ⟨y, hyT⟩ hya
    simp only at h1
    have hne : c ⊔ y ≠ c := by
      rw [h1]; exact (memT T c hT _).1 (T.supClosed e.2 hyT)
    rw [fe_ne T c hT e hne, h1]

include hac hS hS' in
lemma fe_sup (x y : L) : fe T c hT e (x ⊔ y) = fe T c hT e x ⊔ fe T c hT e y := by
  apply Subtype.ext
  simp only [Sublattice.coe_sup]
  by_cases hx : x = c <;> by_cases hy : y = c
  · rw [hx, hy]; simp [fe_c]
  · rw [hx]
    rw [fe_sup_c T c hT a e hac hS hS' y hy, fe_c, fe_ne T c hT e hy]
  · rw [hy]
    rw [sup_comm, fe_sup_c T c hT a e hac hS hS' x hx, fe_c, fe_ne T c hT e hx, sup_comm]
  · have hne : x ⊔ y ≠ c := (memT T c hT _).1
      (T.supClosed ((memT T c hT x).2 hx) ((memT T c hT y).2 hy))
    rw [fe_ne T c hT e hne, fe_ne T c hT e hx, fe_ne T c hT e hy]

include hcb hI hI' in
lemma fe_inf_c (y : L) (hy : y ≠ c) : (fe T c hT e (c ⊓ y) : L) = (e : L) ⊓ y := by
  have hyT : y ∈ T := (memT T c hT y).2 hy
  by_cases hya : (b : L) ≤ y
  · have h1 : c ⊓ y = c := inf_eq_left.2 (hcb.trans hya)
    rw [h1, fe_c, inf_eq_left.2 (hI ⟨y, hyT⟩ hya)]
  · have h1 := hI' ⟨y, hyT⟩ hya
    simp only at h1
    have hne : c ⊓ y ≠ c := by
      rw [h1]; exact (memT T c hT _).1 (T.infClosed e.2 hyT)
    rw [fe_ne T c hT e hne, h1]

include hcb hI hI' in
lemma fe_inf (x y : L) : fe T c hT e (x ⊓ y) = fe T c hT e x ⊓ fe T c hT e y := by
  apply Subtype.ext
  simp only [Sublattice.coe_inf]
  by_cases hx : x = c <;> by_cases hy : y = c
  · rw [hx, hy]; simp [fe_c]
  · rw [hx]
    rw [fe_inf_c T c hT b e hcb hI hI' y hy, fe_c, fe_ne T c hT e hy]
  · rw [hy]
    rw [inf_comm, fe_inf_c T c hT b e hcb hI hI' x hx, fe_c, fe_ne T c hT e hx, inf_comm]
  · have hne : x ⊓ y ≠ c := (memT T c hT _).1
      (T.infClosed ((memT T c hT x).2 hx) ((memT T c hT y).2 hy))
    rw [fe_ne T c hT e hne, fe_ne T c hT e hx, fe_ne T c hT e hy]

end

end Eq42Aux

open Eq42Aux in
theorem solution {L : Type*} [Lattice L] [Fintype L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ)
    (a b : T) (hac : (a : L) ⋖ c) (hcb : c ⋖ (b : L))
    (hup : ∀ z : T, a < z → b ≤ z) (hdown : ∀ z : T, z < b → z ≤ a) :
    numCon L = 3 * Nat.card {θ : LatticeCon T // ¬ θ.r a b} + Nat.card {θ : LatticeCon T // θ.r a b} := by
  have hab : (a : L) ≤ b := hac.le.trans hcb.le
  -- the two retractions
  have saA := fe_sup T c hT a a hac.le (fun z h => h) (sup_a T c hT a b hac hcb hup)
  have iaA := fe_inf T c hT b a hcb.le (fun z h => hac.le.trans (hcb.le.trans h))
    (inf_a T c hT a b hac hcb hdown)
  have sbB := fe_sup T c hT a b hac.le (fun z h => h.trans hab) (sup_b T c hT a b hac hcb hup)
  have ibB := fe_inf T c hT b b hcb.le (fun z h => h) (inf_b T c hT a b hac hcb hdown)
  let EA : LatticeCon T → LatticeCon L := comapCon (fe T c hT a) saA iaA
  let EB : LatticeCon T → LatticeCon L := comapCon (fe T c hT b) sbB ibB
  let E0 : LatticeCon T → LatticeCon L := fun φ => infCon (EA φ) (EB φ)
  have faT : ∀ z : T, fe T c hT a z = z := fe_T T c hT a
  have fbT : ∀ z : T, fe T c hT b z = z := fe_T T c hT b
  have fac : fe T c hT a c = a := fe_c T c hT a
  have fbc : fe T c hT b c = b := fe_c T c hT b
  have rA : ∀ φ, restr T (EA φ) = φ := by
    intro φ; apply lc_ext; intro x y
    show φ.r (fe T c hT a x) (fe T c hT a y) ↔ _
    rw [faT, faT]
  have rB : ∀ φ, restr T (EB φ) = φ := by
    intro φ; apply lc_ext; intro x y
    show φ.r (fe T c hT b x) (fe T c hT b y) ↔ _
    rw [fbT, fbT]
  have r0 : ∀ φ, restr T (E0 φ) = φ := by
    intro φ; apply lc_ext; intro x y
    show φ.r (fe T c hT a x) (fe T c hT a y) ∧ φ.r (fe T c hT b x) (fe T c hT b y) ↔ _
    rw [faT, faT, fbT, fbT, and_self]
  -- values at (c, a) and (c, b)
  have EA_ca : ∀ φ, (EA φ).r c a := by
    intro φ; show φ.r (fe T c hT a c) (fe T c hT a a) ; rw [fac, faT]
  have EB_cb : ∀ φ, (EB φ).r c b := by
    intro φ; show φ.r (fe T c hT b c) (fe T c hT b b) ; rw [fbc, fbT]
  have EB_ca : ∀ φ : LatticeCon T, ¬ φ.r a b → ¬ (EB φ).r c a := by
    intro φ h h'
    change φ.r (fe T c hT b c) (fe T c hT b a) at h'
    rw [fbc, fbT] at h'; exact h (φ.symm h')
  have E0_ca : ∀ φ : LatticeCon T, ¬ φ.r a b → ¬ (E0 φ).r c a := fun φ h h' => EB_ca φ h h'.2
  have E0_cb : ∀ φ : LatticeCon T, ¬ φ.r a b → ¬ (E0 φ).r c b := by
    intro φ h h'
    have h1 : φ.r (fe T c hT a c) (fe T c hT a b) := h'.1
    rw [fac, faT] at h1; exact h h1
  -- reconstruction
  have convex' : ∀ (θ : LatticeCon L) {u v w : L}, θ.r u w → u ≤ v → v ≤ w → θ.r u v := by
    intro θ u v w h huv hvw
    have := θ.inf h (θ.refl v)
    rwa [inf_eq_left.2 huv, inf_eq_right.2 hvw] at this
  have recA : ∀ θ : LatticeCon L, θ.r c a → EA (restr T θ) = θ := by
    intro θ hca
    have hx : ∀ x : L, θ.r x (fe T c hT a x) := by
      intro x
      by_cases h : x = c
      · rw [h, fac]; exact hca
      · rw [fe_ne T c hT a h]
    apply lc_ext; intro x y
    show θ.r (fe T c hT a x) (fe T c hT a y) ↔ θ.r x y
    exact ⟨fun h => θ.trans (hx x) (θ.trans h (θ.symm (hx y))),
      fun h => θ.trans (θ.symm (hx x)) (θ.trans h (hx y))⟩
  have recB : ∀ θ : LatticeCon L, θ.r c b → EB (restr T θ) = θ := by
    intro θ hcb'
    have hx : ∀ x : L, θ.r x (fe T c hT b x) := by
      intro x
      by_cases h : x = c
      · rw [h, fbc]; exact hcb'
      · rw [fe_ne T c hT b h]
    apply lc_ext; intro x y
    show θ.r (fe T c hT b x) (fe T c hT b y) ↔ θ.r x y
    exact ⟨fun h => θ.trans (hx x) (θ.trans h (θ.symm (hx y))),
      fun h => θ.trans (θ.symm (hx x)) (θ.trans h (hx y))⟩
  have attach : ∀ θ : LatticeCon L, ∀ y : L, y ≠ c → θ.r c y → θ.r c a ∨ θ.r c b := by
    intro θ y hy h
    have hyT : y ∈ T := (memT T c hT y).2 hy
    by_cases hby : (b : L) ≤ y
    · right; exact convex' θ h hcb.le hby
    · left
      have h1 : θ.r (c ⊓ c) (c ⊓ y) := θ.inf (θ.refl c) h
      rw [inf_idem, inf_a T c hT a b hac hcb hdown ⟨y, hyT⟩ hby] at h1
      have h2 : θ.r ((a : L) ⊓ y) c := θ.symm h1
      exact θ.symm (convex θ h2 inf_le_left hac.le)
  have rec0 : ∀ θ : LatticeCon L, ¬ θ.r c a → ¬ θ.r c b → E0 (restr T θ) = θ := by
    intro θ hca hcb'
    have hnab : ¬ θ.r a b := fun h => hca (θ.symm (convex' θ h hac.le hcb.le))
    have key : ∀ y : L, y ≠ c → (θ.r c y ↔ (θ.r a (fe T c hT a y) ∧ θ.r b (fe T c hT b y))) := by
      intro y hy
      rw [fe_ne T c hT a hy, fe_ne T c hT b hy]
      constructor
      · intro h; exact absurd (attach θ y hy h) (by tauto)
      · intro h; exact absurd (θ.trans h.1 (θ.symm h.2)) hnab
    apply lc_ext; intro x y
    show θ.r (fe T c hT a x) (fe T c hT a y) ∧ θ.r (fe T c hT b x) (fe T c hT b y) ↔ θ.r x y
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy, fac, fbc]; exact ⟨fun _ => θ.refl _, fun _ => ⟨θ.refl _, θ.refl _⟩⟩
    · rw [hx, fac, fbc]; exact (key y hy).symm
    · rw [hy, fac, fbc]
      exact ⟨fun h => θ.symm ((key x hx).2 ⟨θ.symm h.1, θ.symm h.2⟩),
        fun h => by
          have := (key x hx).1 (θ.symm h)
          exact ⟨θ.symm this.1, θ.symm this.2⟩⟩
    · rw [fe_ne T c hT a hx, fe_ne T c hT a hy, fe_ne T c hT b hx, fe_ne T c hT b hy, and_self]
  -- the bijection
  let N0 := {θ : LatticeCon T // ¬ θ.r a b}
  let N1 := {θ : LatticeCon T // θ.r a b}
  let G : (N0 × Fin 3) ⊕ N1 → LatticeCon L := fun p =>
    match p with
    | Sum.inl (φ, i) => if i = 1 then EA φ.1 else if i = 2 then EB φ.1 else E0 φ.1
    | Sum.inr φ => E0 φ.1
  have hres : ∀ p, restr T (G p) = (match p with | Sum.inl (φ, _) => φ.1 | Sum.inr φ => φ.1) := by
    rintro (⟨φ, i⟩ | φ)
    · simp only [G]
      split_ifs
      · exact rA _
      · exact rB _
      · exact r0 _
    · exact r0 _
  have hbij : Function.Bijective G := by
    constructor
    · rintro (⟨φ, i⟩ | φ) (⟨ψ, j⟩ | ψ) h
      · have h1 := hres (Sum.inl (φ, i)); have h2 := hres (Sum.inl (ψ, j))
        rw [h] at h1; rw [h1] at h2
        have hφ : φ = ψ := Subtype.ext h2
        subst hφ
        have hn := φ.2
        have g0 : G (Sum.inl (φ, 0)) = E0 φ.1 := rfl
        have g1 : G (Sum.inl (φ, 1)) = EA φ.1 := rfl
        have g2 : G (Sum.inl (φ, 2)) = EB φ.1 := rfl
        have A1 := EA_ca φ.1; have A2 := EB_cb φ.1; have A3 := EB_ca φ.1 hn
        have A4 := E0_ca φ.1 hn; have A5 := E0_cb φ.1 hn
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso; change G (Sum.inl (φ, 0)) = G (Sum.inl (φ, 1)) at h
          rw [g0, g1] at h; rw [h] at A4; exact A4 A1
        · exfalso; change G (Sum.inl (φ, 0)) = G (Sum.inl (φ, 2)) at h
          rw [g0, g2] at h; rw [h] at A5; exact A5 A2
        · exfalso; change G (Sum.inl (φ, 1)) = G (Sum.inl (φ, 0)) at h
          rw [g0, g1] at h; rw [← h] at A4; exact A4 A1
        · rfl
        · exfalso; change G (Sum.inl (φ, 1)) = G (Sum.inl (φ, 2)) at h
          rw [g1, g2] at h; rw [h] at A1; exact A3 A1
        · exfalso; change G (Sum.inl (φ, 2)) = G (Sum.inl (φ, 0)) at h
          rw [g0, g2] at h; rw [← h] at A5; exact A5 A2
        · exfalso; change G (Sum.inl (φ, 2)) = G (Sum.inl (φ, 1)) at h
          rw [g1, g2] at h; rw [← h] at A1; exact A3 A1
        · rfl
      · exfalso
        have h1 := hres (Sum.inl (φ, i)); have h2 := hres (Sum.inr ψ)
        rw [h] at h1; rw [h1] at h2
        simp only at h2
        exact φ.2 (h2 ▸ ψ.2)
      · exfalso
        have h1 := hres (Sum.inr φ); have h2 := hres (Sum.inl (ψ, j))
        rw [h] at h1; rw [h1] at h2
        simp only at h2
        exact ψ.2 (h2 ▸ φ.2)
      · have h1 := hres (Sum.inr φ); have h2 := hres (Sum.inr ψ)
        rw [h] at h1; rw [h1] at h2
        rw [Subtype.ext h2]
    · intro θ
      by_cases hab' : θ.r a b
      · have hca : θ.r c a := θ.symm (convex' θ hab' hac.le hcb.le)
        have hcb' : θ.r c b := convex θ hab' hac.le hcb.le
        refine ⟨Sum.inr ⟨restr T θ, hab'⟩, ?_⟩
        show infCon (EA (restr T θ)) (EB (restr T θ)) = θ
        apply lc_ext; intro x y
        show (EA (restr T θ)).r x y ∧ (EB (restr T θ)).r x y ↔ θ.r x y
        rw [recA θ hca, recB θ hcb', and_self]
      · by_cases hca : θ.r c a
        · exact ⟨Sum.inl (⟨restr T θ, hab'⟩, 1), by simp only [G]; exact recA θ hca⟩
        · by_cases hcb' : θ.r c b
          · exact ⟨Sum.inl (⟨restr T θ, hab'⟩, 2), by simp only [G]; exact recB θ hcb'⟩
          · exact ⟨Sum.inl (⟨restr T θ, hab'⟩, 0), by simp only [G]; exact rec0 θ hca hcb'⟩
  have : Finite (LatticeCon T) := Finite.of_injective _ lc_r_inj
  unfold numCon
  rw [← Nat.card_eq_of_bijective G hbij, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3),
    Fintype.card_fin, mul_comm]
