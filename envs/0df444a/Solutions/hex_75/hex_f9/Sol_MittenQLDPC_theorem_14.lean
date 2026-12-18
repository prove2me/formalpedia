-- Prove2me | solution 1 for MittenQLDPC.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:52:05.065119+00:00
-- url     : https://prove2.me/submissions/89022928-0b88-4b74-81ee-0d2843011e8f

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_1f.hex_29.Def_MittenQLDPC_TannerThickness
import Theorems.hex_ce.hex_6a.Thm_MittenQLDPC_corollary_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Kronecker

noncomputable section

open MittenQLDPC ZSZLPCodes
open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

namespace T14

/-! ## Counting classes -/

lemma numClasses_congr {D D' : Type*} (s : Setoid D) (s' : Setoid D') (e : D ≃ D')
    (h : ∀ a b, s a b ↔ s' (e a) (e b)) : numClasses s = numClasses s' := by
  unfold numClasses
  exact Nat.card_congr (Quotient.congr e h)

lemma numClasses_prod {D β : Type*} (s : Setoid D) (s' : Setoid (D × β))
    (h : ∀ a b, s' a b ↔ s a.1 b.1 ∧ a.2 = b.2) :
    numClasses s' = numClasses s * Nat.card β := by
  unfold numClasses
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := Quotient.lift (fun p => (Quotient.mk s p.1, p.2)) (fun a b hab => by
      obtain ⟨h1, h2⟩ := (h a b).mp hab
      simp only [Prod.mk.injEq]
      exact ⟨Quotient.sound h1, h2⟩)
    invFun := fun q => Quotient.lift (fun x => Quotient.mk s' (x, q.2))
      (fun a b hab => Quotient.sound ((h _ _).mpr ⟨hab, rfl⟩)) q.1
    left_inv := by
      intro x
      induction x using Quotient.inductionOn with
      | h p => rfl
    right_inv := by
      rintro ⟨q, b⟩
      induction q using Quotient.inductionOn with
      | h x => rfl }

lemma numClasses_eq_of_fun {D K : Type*} (s : Setoid D) (f : D → K)
    (hf : ∀ a b, s a b ↔ f a = f b) (hs : Function.Surjective f) :
    numClasses s = Nat.card K := by
  unfold numClasses
  apply Nat.card_eq_of_bijective (Quotient.lift f (fun a b hab => (hf a b).mp hab))
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound ((hf a b).mpr hxy)
  · intro k
    obtain ⟨a, rfl⟩ := hs k
    exact ⟨Quotient.mk s a, rfl⟩

/-! ## Transport along equivalences -/

lemma permCongr_zpow {D D' : Type*} (e : D ≃ D') (π : Perm D) (i : ℤ) :
    (e.permCongr π) ^ i = e.permCongr (π ^ i) := by
  rw [← Equiv.permCongrHom_coe, map_zpow]

lemma sameCycle_permCongr {D D' : Type*} (e : D ≃ D') (π : Perm D) (a b : D) :
    SameCycle (e.permCongr π) (e a) (e b) ↔ SameCycle π a b := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hi
    exact e.injective hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, hi]

lemma cycleCount_permCongr {D D' : Type*} (e : D ≃ D') (π : Perm D) :
    cycleCount (e.permCongr π) = cycleCount π := by
  unfold cycleCount
  exact (numClasses_congr _ _ e (fun a b => (sameCycle_permCongr e π a b).symm)).symm

lemma eqvGen_map {D D' : Type*} (f : D → D') (r : D → D → Prop) (r' : D' → D' → Prop)
    (h : ∀ a b, r a b → r' (f a) (f b)) {a b : D} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen r' (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (h x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma numComponents_permCongr {D D' : Type*} (e : D ≃ D') (σ α : Perm D) :
    numComponents (e.permCongr σ) (e.permCongr α) = numComponents σ α := by
  unfold numComponents
  symm
  apply numClasses_congr _ _ e
  intro a b
  show Relation.EqvGen _ a b ↔ Relation.EqvGen _ (e a) (e b)
  constructor
  · intro hab
    apply eqvGen_map e _ _ _ hab
    rintro x y (h | h) <;> simp [h, Equiv.permCongr_apply]
  · intro hab
    have := eqvGen_map e.symm _ (fun x y : D => y = σ x ∨ y = α x) ?_ hab
    · simpa using this
    rintro x y (h | h) <;> simp [h, Equiv.permCongr_apply]

lemma eulerDefect_permCongr {D D' : Type*} (e : D ≃ D') (σ α : Perm D) :
    eulerDefect (e.permCongr σ) (e.permCongr α) = eulerDefect σ α := by
  have hmul : e.permCongr σ * e.permCongr α = e.permCongr (σ * α) := by
    ext x; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  unfold eulerDefect
  rw [hmul, cycleCount_permCongr, cycleCount_permCongr, cycleCount_permCongr,
    numComponents_permCongr, Nat.card_congr e]

/-! ## Products with a trivial factor -/

/-- `π ↦ π × id`. -/
def prodHom (D β : Type*) : Perm D →* Perm (D × β) where
  toFun p := Equiv.prodCongr p (Equiv.refl β)
  map_one' := by ext <;> rfl
  map_mul' p q := by ext <;> rfl

lemma prodHom_apply {D β : Type*} (p : Perm D) (x : D × β) :
    prodHom D β p x = (p x.1, x.2) := rfl

lemma sameCycle_prodHom {D β : Type*} (π : Perm D) (a b : D × β) :
    SameCycle (prodHom D β π) a b ↔ SameCycle π a.1 b.1 ∧ a.2 = b.2 := by
  constructor
  · rintro ⟨i, hi⟩
    rw [← map_zpow, prodHom_apply] at hi
    rw [← hi]
    exact ⟨⟨i, rfl⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, h2⟩
    refine ⟨i, ?_⟩
    rw [← map_zpow, prodHom_apply, hi, h2]

lemma eqvGen_prod {D β : Type*} (σ α : Perm D) (a b : D × β) :
    Relation.EqvGen (fun x y : D × β => y = prodHom D β σ x ∨ y = prodHom D β α x) a b ↔
      Relation.EqvGen (fun x y : D => y = σ x ∨ y = α x) a.1 b.1 ∧ a.2 = b.2 := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with h | h <;> subst h
      · exact ⟨Relation.EqvGen.rel _ _ (Or.inl rfl), rfl⟩
      · exact ⟨Relation.EqvGen.rel _ _ (Or.inr rfl), rfl⟩
    | refl x => exact ⟨Relation.EqvGen.refl _, rfl⟩
    | symm x y _ ih => exact ⟨Relation.EqvGen.symm _ _ ih.1, ih.2.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      exact ⟨Relation.EqvGen.trans _ _ _ ih1.1 ih2.1, ih1.2.trans ih2.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at h1 h2
    subst h2
    exact eqvGen_map (fun d : D => (d, a2)) _ _ (by
      rintro x y (h | h) <;> subst h
      · exact Or.inl rfl
      · exact Or.inr rfl) h1

lemma eulerDefect_prodHom {D β : Type*} (σ α : Perm D) :
    eulerDefect (prodHom D β σ) (prodHom D β α) = (Nat.card β : ℤ) * eulerDefect σ α := by
  have hc : ∀ π : Perm D, cycleCount (prodHom D β π) = cycleCount π * Nat.card β :=
    fun π => numClasses_prod _ _ (fun a b => sameCycle_prodHom π a b)
  have hn : numComponents (prodHom D β σ) (prodHom D β α) = numComponents σ α * Nat.card β :=
    numClasses_prod _ _ (fun a b => eqvGen_prod σ α a b)
  unfold eulerDefect
  rw [← map_mul, hc, hc, hc, hn, Nat.card_prod]
  push_cast
  ring

/-! ## Planarity is preserved by disjoint copies and isomorphisms -/

theorem planar_of_equiv {V P β : Type*} (H : SimpleGraph V) (W : SimpleGraph P)
    (φ : V ≃ P × β)
    (hadj : ∀ u v, H.Adj u v ↔ (φ u).2 = (φ v).2 ∧ W.Adj (φ u).1 (φ v).1)
    (hW : IsPlanar W) : IsPlanar H := by
  obtain ⟨M⟩ := hW
  let e : W.Dart × β ≃ H.Dart := {
    toFun := fun p => ⟨(φ.symm (p.1.fst, p.2), φ.symm (p.1.snd, p.2)), by
      rw [hadj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ⟨rfl, p.1.adj⟩⟩
    invFun := fun d => (⟨((φ d.fst).1, (φ d.snd).1), ((hadj _ _).mp d.adj).2⟩, (φ d.fst).2)
    left_inv := by
      rintro ⟨d, b⟩
      simp only [Equiv.apply_symm_apply]
    right_inv := by
      intro d
      have h2 := ((hadj _ _).mp d.adj).1
      apply SimpleGraph.Dart.ext
      have e1 : φ.symm ((φ d.fst).1, (φ d.fst).2) = d.fst := by simp
      have e2 : φ.symm ((φ d.snd).1, (φ d.fst).2) = d.snd := by rw [h2]; simp
      exact Prod.ext e1 e2 }
  have he_symm : ∀ d : H.Dart, e.symm d =
      (⟨((φ d.fst).1, (φ d.snd).1), ((hadj _ _).mp d.adj).2⟩, (φ d.fst).2) := fun d => rfl
  have he : ∀ p : W.Dart × β, (e p).fst = φ.symm (p.1.fst, p.2) := fun p => rfl
  refine ⟨⟨e.permCongr (prodHom W.Dart β M.rot), ⟨?_, ?_⟩, ?_⟩⟩
  · intro d
    rw [Equiv.permCongr_apply, he, prodHom_apply, he_symm]
    simp only
    rw [M.isRotationSystem.fst_apply]
    simp
  · intro d d' hdd'
    have := (sameCycle_permCongr e (prodHom W.Dart β M.rot) (e.symm d) (e.symm d')).mpr
    simp only [Equiv.apply_symm_apply] at this
    apply this
    rw [sameCycle_prodHom, he_symm, he_symm]
    refine ⟨M.isRotationSystem.sameCycle _ _ ?_, ?_⟩
    · show (φ d.fst).1 = (φ d'.fst).1
      rw [hdd']
    · show (φ d.fst).2 = (φ d'.fst).2
      rw [hdd']
  · have hsymm : dartSymm H = e.permCongr (prodHom W.Dart β (dartSymm W)) := by
      ext d
      · rw [Equiv.permCongr_apply, prodHom_apply, he_symm]
        show d.snd = φ.symm ((φ d.snd).1, (φ d.fst).2)
        have h2 := ((hadj _ _).mp d.adj).1
        rw [h2]; simp
      · rw [Equiv.permCongr_apply, prodHom_apply, he_symm]
        show d.fst = φ.symm ((φ d.fst).1, (φ d.fst).2)
        simp
    rw [hsymm, eulerDefect_permCongr, eulerDefect_prodHom, M.eulerDefect_eq_zero, mul_zero]


/-! ## Generic facts on cycles -/

lemma eq_of_sameCycle_of_inv {D K : Type*} (π : Perm D) (f : D → K) (hf : ∀ x, f (π x) = f x)
    {a b : D} (h : SameCycle π a b) : f a = f b := by
  obtain ⟨i, rfl⟩ := h
  have hinv : ∀ y, f (π⁻¹ y) = f y := fun y => by
    simpa using (hf (π⁻¹ y)).symm
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + n by ring, _root_.zpow_add, zpow_one, Perm.mul_apply, hf, ih]
  | pred n ih =>
    rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, _root_.zpow_add, _root_.zpow_neg_one, Perm.mul_apply,
      hinv, ih]

lemma eqvGen_of_sameCycle {D : Type*} (σ α : Perm D) {a b : D} (h : SameCycle σ a b) :
    Relation.EqvGen (fun x y : D => y = σ x ∨ y = α x) a b := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simpa using Relation.EqvGen.refl a
  | succ n ih =>
    rw [show ((n : ℤ) + 1) = 1 + n by ring, _root_.zpow_add, zpow_one, Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))
  | pred n ih =>
    rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, _root_.zpow_add, _root_.zpow_neg_one, Perm.mul_apply]
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_))
    left; simp

/-! ## The `3 × 3` grid -/

/-- Grid positions: each coordinate is `some 0`, `none` (the middle) or `some 1`. -/
abbrev Pos := Option (Fin 2) × Option (Fin 2)

def gAdj (x y : Pos) : Prop :=
  (x.1 = y.1 ∧ x.2.isNone ≠ y.2.isNone) ∨ (x.2 = y.2 ∧ x.1.isNone ≠ y.1.isNone)

instance gAdjDec : DecidableRel gAdj := fun x y => by unfold gAdj; infer_instance

/-- The `3 × 3` grid graph `P₃ □ P₃` (the middle of each path is `none`). -/
def Grid : SimpleGraph Pos where
  Adj := gAdj
  symm := ⟨by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, Ne.symm h2⟩
    · exact Or.inr ⟨h1.symm, Ne.symm h2⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 rfl⟩

instance gridDec : DecidableRel Grid.Adj := gAdjDec

def inc (p : Option (Fin 2)) : Option (Option (Fin 2)) :=
  if p = some 0 then some none else if p = none then some (some 1) else none

def dec (p : Option (Fin 2)) : Option (Option (Fin 2)) :=
  if p = some 1 then some none else if p = none then some (some 0) else none

/-- The neighbour in direction `k` (east, north, west, south). -/
def nbr (x : Pos) (k : Fin 4) : Option Pos :=
  if k = 0 then (inc x.1).map (fun p => (p, x.2))
  else if k = 1 then (inc x.2).map (fun q => (x.1, q))
  else if k = 2 then (dec x.1).map (fun p => (p, x.2))
  else (dec x.2).map (fun q => (x.1, q))

def dirOf (x y : Pos) : Fin 4 :=
  if nbr x 0 = some y then 0 else if nbr x 1 = some y then 1 else if nbr x 2 = some y then 2
  else 3

def firstSome (a b c : Option Pos) (d : Pos) : Pos :=
  match a with
  | some z => z
  | none => match b with
    | some z => z
    | none => match c with
      | some z => z
      | none => d

/-- The next neighbour of `x` after `y` in counterclockwise order. -/
def nextN (x y : Pos) : Pos :=
  firstSome (nbr x (dirOf x y + 1)) (nbr x (dirOf x y + 2)) (nbr x (dirOf x y + 3)) y

/-- The previous neighbour of `x` before `y` in counterclockwise order. -/
def prevN (x y : Pos) : Pos :=
  firstSome (nbr x (dirOf x y - 1)) (nbr x (dirOf x y - 2)) (nbr x (dirOf x y - 3)) y

lemma adj_next : ∀ x y : Pos, Grid.Adj x y → Grid.Adj x (nextN x y) := by decide
lemma adj_prev : ∀ x y : Pos, Grid.Adj x y → Grid.Adj x (prevN x y) := by decide
lemma prev_next : ∀ x y : Pos, Grid.Adj x y → prevN x (nextN x y) = y := by decide
lemma next_prev : ∀ x y : Pos, Grid.Adj x y → nextN x (prevN x y) = y := by decide
lemma rot_trans : ∀ x y z : Pos, Grid.Adj x y → Grid.Adj x z →
    ∃ n : Fin 4, (nextN x)^[(n : ℕ)] y = z := by decide
lemma has_nbr : ∀ x : Pos, ∃ y : Pos, Grid.Adj x y := by decide

def rotF (d : Grid.Dart) : Grid.Dart := ⟨(d.fst, nextN d.fst d.snd), adj_next _ _ d.adj⟩
def rotB (d : Grid.Dart) : Grid.Dart := ⟨(d.fst, prevN d.fst d.snd), adj_prev _ _ d.adj⟩

/-- The rotation system of the standard plane drawing of the grid. -/
def rot : Perm Grid.Dart where
  toFun := rotF
  invFun := rotB
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (prev_next _ _ d.adj))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (next_prev _ _ d.adj))

lemma rot_toProd (d : Grid.Dart) : (rot d).toProd = (d.fst, nextN d.fst d.snd) := rfl

lemma rot_pow_toProd (d : Grid.Dart) (n : ℕ) :
    ((rot ^ n) d).toProd = (d.fst, (nextN d.fst)^[n] d.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', rot_toProd]
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only at h1 h2
    show (((rot ^ n) d).toProd.1, nextN ((rot ^ n) d).toProd.1 ((rot ^ n) d).toProd.2) = _
    rw [h1, h2]

lemma rot_isRot : IsRotationSystem Grid rot where
  fst_apply d := rfl
  sameCycle d e h := by
    obtain ⟨n, hn⟩ := rot_trans d.fst d.snd e.snd d.adj (by rw [h]; exact e.adj)
    refine ⟨(n : ℕ), ?_⟩
    rw [zpow_natCast]
    apply SimpleGraph.Dart.ext
    rw [rot_pow_toProd, hn]
    exact Prod.ext h rfl

lemma card_dart : Fintype.card Grid.Dart = 24 := by decide


/-! ### Vertex, edge, face and component counts of the grid map -/

lemma cc_rot : cycleCount rot = 9 := by
  unfold cycleCount
  rw [numClasses_eq_of_fun (SameCycle.setoid rot) (fun d : Grid.Dart => d.fst)
    (fun a b => ⟨fun h => eq_of_sameCycle_of_inv rot (fun d => d.fst) (fun x => rfl) h,
      fun h => rot_isRot.sameCycle a b h⟩)
    (fun x => by obtain ⟨y, hy⟩ := has_nbr x; exact ⟨⟨(x, y), hy⟩, rfl⟩)]
  rw [Nat.card_eq_fintype_card]; rfl

lemma card_edgeSet : Nat.card Grid.edgeSet = 12 := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have := SimpleGraph.dart_card_eq_twice_card_edges (G := Grid)
  rw [card_dart] at this
  omega

lemma cc_symm : cycleCount (dartSymm Grid) = 12 := by
  unfold cycleCount
  rw [numClasses_eq_of_fun (SameCycle.setoid (dartSymm Grid))
    (fun d : Grid.Dart => (⟨d.edge, d.edge_mem⟩ : Grid.edgeSet)) ?_ ?_]
  · exact card_edgeSet
  · intro a b
    constructor
    · intro h
      exact eq_of_sameCycle_of_inv _ (fun d : Grid.Dart => (⟨d.edge, d.edge_mem⟩ : Grid.edgeSet))
        (fun x => Subtype.ext (SimpleGraph.Dart.edge_symm x)) h
    · intro h
      have h' : a.edge = b.edge := congrArg Subtype.val h
      rcases (SimpleGraph.dart_edge_eq_iff a b).mp h' with h1 | h1
      · rw [h1]
      · refine ⟨1, ?_⟩
        rw [zpow_one]
        show a.symm = b
        rw [h1, SimpleGraph.Dart.symm_symm]
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v => exact ⟨⟨(u, v), he⟩, rfl⟩

def face0 : List (Pos × Pos) := [((some 0, some 0), (some 0, none)), ((some 0, none), (none, none)), ((none, none), (none, some 0)), ((none, some 0), (some 0, some 0))]
def face1 : List (Pos × Pos) := [((some 0, none), (some 0, some 1)), ((some 0, some 1), (none, some 1)), ((none, some 1), (none, none)), ((none, none), (some 0, none))]
def face2 : List (Pos × Pos) := [((none, some 0), (none, none)), ((none, none), (some 1, none)), ((some 1, none), (some 1, some 0)), ((some 1, some 0), (none, some 0))]
def face3 : List (Pos × Pos) := [((none, none), (none, some 1)), ((none, some 1), (some 1, some 1)), ((some 1, some 1), (some 1, none)), ((some 1, none), (none, none))]

def faceLbl (p : Pos × Pos) : Fin 5 :=
  if p ∈ face0 then 0 else if p ∈ face1 then 1 else if p ∈ face2 then 2 else if p ∈ face3 then 3
  else 4

def faceRep : Fin 5 → Pos × Pos :=
  ![((some 0, some 0), (some 0, none)), ((some 0, none), (some 0, some 1)),
    ((none, some 0), (none, none)), ((none, none), (none, some 1)),
    ((some 0, some 0), (none, some 0))]

/-- The face permutation on pairs. -/
def fm (p : Pos × Pos) : Pos × Pos := (p.2, nextN p.2 p.1)

lemma fm_inv : ∀ x y : Pos, Grid.Adj x y → faceLbl (fm (x, y)) = faceLbl (x, y) := by decide
lemma faceRep_adj : ∀ i : Fin 5, Grid.Adj (faceRep i).1 (faceRep i).2 := by decide
lemma faceRep_lbl : ∀ i : Fin 5, faceLbl (faceRep i) = i := by decide
lemma fm_reach : ∀ x y : Pos, Grid.Adj x y →
    ∃ n : Fin 8, fm^[(n : ℕ)] (x, y) = faceRep (faceLbl (x, y)) := by decide

lemma rho_toProd (d : Grid.Dart) : ((rot * dartSymm Grid) d).toProd = fm d.toProd := rfl

lemma rho_pow_toProd (d : Grid.Dart) (n : ℕ) :
    (((rot * dartSymm Grid) ^ n) d).toProd = fm^[n] d.toProd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', rho_toProd, ih]

lemma cc_face : cycleCount (rot * dartSymm Grid) = 5 := by
  unfold cycleCount
  rw [numClasses_eq_of_fun (SameCycle.setoid (rot * dartSymm Grid))
    (fun d : Grid.Dart => faceLbl d.toProd) ?_ ?_]
  · simp
  · intro a b
    constructor
    · intro h
      exact eq_of_sameCycle_of_inv _ (fun d : Grid.Dart => faceLbl d.toProd)
        (fun x => fm_inv x.fst x.snd x.adj) h
    · intro h
      have hr : ∀ d : Grid.Dart, SameCycle (rot * dartSymm Grid) d
          ⟨faceRep (faceLbl d.toProd), faceRep_adj _⟩ := by
        intro d
        obtain ⟨n, hn⟩ := fm_reach d.fst d.snd d.adj
        refine ⟨(n : ℕ), ?_⟩
        rw [zpow_natCast]
        apply SimpleGraph.Dart.ext
        rw [rho_pow_toProd]
        exact hn
      have ha := hr a
      have hb := hr b
      have h' : faceLbl a.toProd = faceLbl b.toProd := h
      rw [h'] at ha
      exact ha.trans hb.symm
  · intro i
    exact ⟨⟨faceRep i, faceRep_adj i⟩, faceRep_lbl i⟩

def center : Pos := (none, none)

def tw (p : Pos × Pos) : Pos × Pos := (nextN p.1 (nextN p.1 p.2), p.1)

lemma tw_reach : ∀ x y : Pos, Grid.Adj x y → ∃ n : Fin 6, (tw^[(n : ℕ)] (x, y)).1 = center := by
  decide

def twD (d : Grid.Dart) : Grid.Dart := (rot (rot d)).symm

lemma twD_toProd (d : Grid.Dart) : (twD d).toProd = tw d.toProd := rfl

lemma twD_iter_toProd (d : Grid.Dart) (n : ℕ) : (twD^[n] d).toProd = tw^[n] d.toProd := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', twD_toProd, ih]

abbrev GR : Grid.Dart → Grid.Dart → Prop := fun x y => y = rot x ∨ y = dartSymm Grid x

lemma eqv_twD (d : Grid.Dart) : Relation.EqvGen GR d (twD d) := by
  refine Relation.EqvGen.trans _ (rot d) _ (Relation.EqvGen.rel _ _ (Or.inl rfl)) ?_
  refine Relation.EqvGen.trans _ (rot (rot d)) _ (Relation.EqvGen.rel _ _ (Or.inl rfl)) ?_
  exact Relation.EqvGen.rel _ _ (Or.inr rfl)

lemma eqv_twD_iter (d : Grid.Dart) (n : ℕ) : Relation.EqvGen GR d (twD^[n] d) := by
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.EqvGen.trans _ _ _ ih (eqv_twD _)

def d₀ : Grid.Dart := ⟨(center, (some 1, none)), by decide⟩

lemma conn (d : Grid.Dart) : Relation.EqvGen GR d d₀ := by
  obtain ⟨n, hn⟩ := tw_reach d.fst d.snd d.adj
  refine Relation.EqvGen.trans _ _ _ (eqv_twD_iter d n) ?_
  apply eqvGen_of_sameCycle
  apply rot_isRot.sameCycle
  have := congrArg Prod.fst (twD_iter_toProd d n)
  exact this.trans hn

lemma nc_grid : numComponents rot (dartSymm Grid) = 1 := by
  unfold numComponents
  rw [numClasses_eq_of_fun (compSetoid rot (dartSymm Grid)) (fun _ : Grid.Dart => ()) ?_ ?_]
  · simp
  · intro a b
    simp only [iff_true]
    exact Relation.EqvGen.trans _ _ _ (conn a) (Relation.EqvGen.symm _ _ (conn b))
  · intro u; exact ⟨d₀, rfl⟩

theorem grid_planar : IsPlanar Grid := by
  refine ⟨⟨rot, rot_isRot, ?_⟩⟩
  unfold eulerDefect
  rw [cc_rot, cc_symm, cc_face, nc_grid, Nat.card_eq_fintype_card, card_dart]
  norm_num


/-! ## The layers of the Tanner graph of a mitten code -/

section Tanner

variable {G : Type*} [Group G]

/-- The vertex type of the Tanner graph of `LP([a₀ a₁], [b₀ b₁])`. -/
abbrev TV (G : Type*) [Group G] :=
  LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G ⊕ (((Fin 1 × Fin 2) × G) ⊕ ((Fin 2 × Fin 1) × G))

/-- Grid coordinates of a vertex in the layer with group elements `s i` (from `a_i`) and `t j`
(from `b_j`): `D_{ij} ↦ (i, j)`, `X_j ↦ (*, j)`, `Z_i ↦ (i, *)`, `D₅ ↦ (*, *)`, together with the
index of the grid copy. -/
def phiF (s t : Fin 2 → G) : TV G → Pos × G
  | Sum.inl (Sum.inl ((i, j), x)) => ((some i, some j), s i * x * (t j)⁻¹)
  | Sum.inl (Sum.inr (_, x)) => ((none, none), x)
  | Sum.inr (Sum.inl ((_, j), y)) => ((none, some j), y * (t j)⁻¹)
  | Sum.inr (Sum.inr ((i, _), y)) => ((some i, none), s i * y)

def phiInv (s t : Fin 2 → G) : Pos × G → TV G
  | ((some i, some j), w) => Sum.inl (Sum.inl ((i, j), (s i)⁻¹ * w * t j))
  | ((none, none), w) => Sum.inl (Sum.inr ((0, 0), w))
  | ((none, some j), w) => Sum.inr (Sum.inl ((0, j), w * t j))
  | ((some i, none), w) => Sum.inr (Sum.inr ((i, 0), (s i)⁻¹ * w))

def phiE (s t : Fin 2 → G) : TV G ≃ Pos × G where
  toFun := phiF s t
  invFun := phiInv s t
  left_inv := by
    rintro ((⟨⟨i, j⟩, x⟩ | ⟨⟨a, b⟩, x⟩) | (⟨⟨a, j⟩, y⟩ | ⟨⟨i, b⟩, y⟩))
    · simp [phiF, phiInv, mul_assoc]
    · simp [phiF, phiInv, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    · simp [phiF, phiInv, Fin.fin_one_eq_zero a]
    · simp [phiF, phiInv, Fin.fin_one_eq_zero b]
  right_inv := by
    rintro ⟨⟨(_ | i), (_ | j)⟩, w⟩ <;> simp [phiF, phiInv, mul_assoc]

/-- One layer: `|G|` disjoint copies of the grid, placed by `phiF s t`. -/
def Lay (s t : Fin 2 → G) : SimpleGraph (TV G) where
  Adj u v := (phiF s t u).2 = (phiF s t v).2 ∧ Grid.Adj (phiF s t u).1 (phiF s t v).1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

lemma lay_adj (s t : Fin 2 → G) (u v : TV G) :
    (Lay s t).Adj u v ↔ (phiF s t u).2 = (phiF s t v).2 ∧ Grid.Adj (phiF s t u).1 (phiF s t v).1 :=
  Iff.rfl

lemma lay_planar (s t : Fin 2 → G) : IsPlanar (Lay s t) :=
  planar_of_equiv (Lay s t) Grid (phiE s t) (fun _ _ => Iff.rfl) grid_planar

end Tanner


section Tanner2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma star_coeff' (p : GA G) (x : G) : (MittenQLDPC.star p).coeff x = p.coeff x⁻¹ := by
  show (MonoidAlgebra.mapDomain (fun g : G => g⁻¹) p).coeff x = p.coeff x⁻¹
  rw [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
  have := Finsupp.mapDomain_apply inv_injective p.coeff x⁻¹
  rw [inv_inv] at this
  exact this

lemma hx_inl (a₀ a₁ b₀ b₁ : GA G) (k : Fin 1) (j : Fin 2) (y : G) (i j' : Fin 2) (x : G) :
    lpHX (row2 a₀ a₁) (row2 b₀ b₁) ((k, j), y) (Sum.inl ((i, j'), x)) =
      if j = j' then (![a₀, a₁] i).coeff (y * x⁻¹) else 0 := by
  simp only [lpHX, Matrix.fromCols_apply_inl, matL, Matrix.kroneckerMap_apply, Matrix.one_apply,
    row2]
  split_ifs <;> simp

lemma hx_inr (a₀ a₁ b₀ b₁ : GA G) (k : Fin 1) (j : Fin 2) (y : G) (p : Fin 1 × Fin 1) (x : G) :
    lpHX (row2 a₀ a₁) (row2 b₀ b₁) ((k, j), y) (Sum.inr (p, x)) =
      (![b₀, b₁] j).coeff (x⁻¹ * y) := by
  simp only [lpHX, Matrix.fromCols_apply_inr, matR, Matrix.kroneckerMap_apply, Matrix.one_apply,
    row2, conjT]
  rw [if_pos (Subsingleton.elim _ _), one_mul, star_coeff']
  simp

lemma hz_inl (a₀ a₁ b₀ b₁ : GA G) (i : Fin 2) (k : Fin 1) (y : G) (i' j : Fin 2) (x : G) :
    lpHZ (row2 a₀ a₁) (row2 b₀ b₁) ((i, k), y) (Sum.inl ((i', j), x)) =
      if i = i' then (![b₀, b₁] j).coeff (y⁻¹ * x) else 0 := by
  simp only [lpHZ, Matrix.fromCols_apply_inl, matR, Matrix.kroneckerMap_apply, Matrix.one_apply,
    row2]
  split_ifs <;> simp

lemma hz_inr (a₀ a₁ b₀ b₁ : GA G) (i : Fin 2) (k : Fin 1) (y : G) (p : Fin 1 × Fin 1) (x : G) :
    lpHZ (row2 a₀ a₁) (row2 b₀ b₁) ((i, k), y) (Sum.inr (p, x)) =
      (![a₀, a₁] i).coeff (x * y⁻¹) := by
  simp only [lpHZ, Matrix.fromCols_apply_inr, matL, Matrix.kroneckerMap_apply, Matrix.one_apply,
    row2, conjT]
  rw [if_pos (Subsingleton.elim _ _), mul_one, star_coeff']
  simp

end Tanner2


/-! ### Grid adjacency between the blocks -/

lemma gDD : ∀ i j i' j' : Fin 2, ¬ Grid.Adj (some i, some j) (some i', some j') := by decide
lemma gD5 : ∀ i j : Fin 2, ¬ Grid.Adj (some i, some j) (none, none) := by decide
lemma g5D : ∀ i j : Fin 2, ¬ Grid.Adj (none, none) (some i, some j) := by decide
lemma g55 : ¬ Grid.Adj (none, none) (none, none) := by decide
lemma gXX : ∀ j j' : Fin 2, ¬ Grid.Adj (none, some j) (none, some j') := by decide
lemma gXZ : ∀ j i : Fin 2, ¬ Grid.Adj (none, some j) (some i, none) := by decide
lemma gZX : ∀ i j : Fin 2, ¬ Grid.Adj (some i, none) (none, some j) := by decide
lemma gZZ : ∀ i i' : Fin 2, ¬ Grid.Adj (some i, none) (some i', none) := by decide
lemma gDX : ∀ i j j' : Fin 2, Grid.Adj (some i, some j) (none, some j') ↔ j = j' := by decide
lemma gDZ : ∀ i j i' : Fin 2, Grid.Adj (some i, some j) (some i', none) ↔ i = i' := by decide
lemma g5X : ∀ j : Fin 2, Grid.Adj (none, none) (none, some j) := by decide
lemma g5Z : ∀ i : Fin 2, Grid.Adj (none, none) (some i, none) := by decide

section Tanner3

variable {G : Type*} [Group G]

lemma lay_DX (s t : Fin 2 → G) (i j : Fin 2) (x : G) (k : Fin 1) (j' : Fin 2) (y : G) :
    (Lay s t).Adj (Sum.inl (Sum.inl ((i, j), x))) (Sum.inr (Sum.inl ((k, j'), y))) ↔
      j' = j ∧ y * x⁻¹ = s i := by
  rw [lay_adj]
  simp only [phiF]
  constructor
  · rintro ⟨h1, h2⟩
    have hj : j = j' := (gDX i j j').mp h2
    subst hj
    refine ⟨rfl, ?_⟩
    have := mul_right_cancel h1
    rw [← this]; group
  · rintro ⟨rfl, h⟩
    refine ⟨?_, (gDX _ _ _).mpr rfl⟩
    rw [← h]; group

lemma lay_DZ (s t : Fin 2 → G) (i j : Fin 2) (x : G) (i' : Fin 2) (k : Fin 1) (y : G) :
    (Lay s t).Adj (Sum.inl (Sum.inl ((i, j), x))) (Sum.inr (Sum.inr ((i', k), y))) ↔
      i' = i ∧ y⁻¹ * x = t j := by
  rw [lay_adj]
  simp only [phiF]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : i = i' := (gDZ i j i').mp h2
    subst hi
    refine ⟨rfl, ?_⟩
    have h3 : x * (t j)⁻¹ = y := by
      rw [mul_assoc] at h1
      exact mul_left_cancel h1
    rw [← h3]; group
  · rintro ⟨rfl, h⟩
    refine ⟨?_, (gDZ _ _ _).mpr rfl⟩
    rw [← h]; group

lemma lay_5X (s t : Fin 2 → G) (p : Fin 1 × Fin 1) (x : G) (k : Fin 1) (j : Fin 2) (y : G) :
    (Lay s t).Adj (Sum.inl (Sum.inr (p, x))) (Sum.inr (Sum.inl ((k, j), y))) ↔
      x⁻¹ * y = t j := by
  rw [lay_adj]
  simp only [phiF]
  constructor
  · rintro ⟨h1, _⟩
    rw [h1]; group
  · intro h
    refine ⟨?_, g5X j⟩
    rw [← h]; group

lemma lay_5Z (s t : Fin 2 → G) (p : Fin 1 × Fin 1) (x : G) (i : Fin 2) (k : Fin 1) (y : G) :
    (Lay s t).Adj (Sum.inl (Sum.inr (p, x))) (Sum.inr (Sum.inr ((i, k), y))) ↔
      x * y⁻¹ = s i := by
  rw [lay_adj]
  simp only [phiF]
  constructor
  · rintro ⟨h1, _⟩
    rw [h1]; group
  · intro h
    refine ⟨?_, g5Z i⟩
    rw [← h]; group

lemma lay_qq (s t : Fin 2 → G) (q q' : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G) :
    ¬ (Lay s t).Adj (Sum.inl q) (Sum.inl q') := by
  rw [lay_adj]
  rintro ⟨_, h⟩
  rcases q with ⟨⟨i, j⟩, x⟩ | ⟨p, x⟩ <;> rcases q' with ⟨⟨i', j'⟩, y⟩ | ⟨p', y⟩ <;>
    simp only [phiF] at h
  · exact gDD _ _ _ _ h
  · exact gD5 _ _ h
  · exact g5D _ _ h
  · exact g55 h

lemma lay_cc (s t : Fin 2 → G) (a b : ((Fin 1 × Fin 2) × G) ⊕ ((Fin 2 × Fin 1) × G)) :
    ¬ (Lay s t).Adj (Sum.inr a) (Sum.inr b) := by
  rw [lay_adj]
  rintro ⟨_, h⟩
  rcases a with ⟨⟨k, j⟩, x⟩ | ⟨⟨i, k⟩, x⟩ <;> rcases b with ⟨⟨k', j'⟩, y⟩ | ⟨⟨i', k'⟩, y⟩ <;>
    simp only [phiF] at h
  · exact gXX _ _ h
  · exact gXZ _ _ h
  · exact gZX _ _ h
  · exact gZZ _ _ h

end Tanner3

lemma tadj_qX {n mX mZ : Type*} (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (q : n)
    (α : mX) : (tannerGraph HX HZ).Adj (Sum.inl q) (Sum.inr (Sum.inl α)) ↔ HX α q ≠ 0 := by
  unfold tannerGraph; rw [SimpleGraph.fromRel_adj]; simp

lemma tadj_qZ {n mX mZ : Type*} (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (q : n)
    (α : mZ) : (tannerGraph HX HZ).Adj (Sum.inl q) (Sum.inr (Sum.inr α)) ↔ HZ α q ≠ 0 := by
  unfold tannerGraph; rw [SimpleGraph.fromRel_adj]; simp

lemma tadj_qq {n mX mZ : Type*} (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (q q' : n) : ¬ (tannerGraph HX HZ).Adj (Sum.inl q) (Sum.inl q') := by
  unfold tannerGraph; rw [SimpleGraph.fromRel_adj]; simp

lemma tadj_cc {n mX mZ : Type*} (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2))
    (a b : mX ⊕ mZ) : ¬ (tannerGraph HX HZ).Adj (Sum.inr a) (Sum.inr b) := by
  unfold tannerGraph; rw [SimpleGraph.fromRel_adj]
  rcases a with a | a <;> rcases b with b | b <;> simp


/-! ## The decomposition of the Tanner graph into three layers -/

section Decomp

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma coeff_three_iff (a : GA G) (x₁ x₂ x₃ : G) (h : IsThreeTerm a x₁ x₂ x₃) (z : G) :
    a.coeff z ≠ 0 ↔ ∃ c : Fin 3, z = ![x₁, x₂, x₃] c := by
  have key : a.coeff z ≠ 0 ↔ (z = x₁ ∨ z = x₂ ∨ z = x₃) := by
    obtain ⟨rfl, h12, h13, h23⟩ := h
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, gOf, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases e1 : z = x₁
    · subst e1
      simp [Ne.symm h12, Ne.symm h13]
    · by_cases e2 : z = x₂
      · subst e2
        simp [h12, Ne.symm h23, Ne.symm e1]
      · by_cases e3 : z = x₃
        · subst e3
          simp [h13, h23, Ne.symm e1, Ne.symm e2]
        · simp [Ne.symm e1, Ne.symm e2, Ne.symm e3, e1, e2, e3]
  rw [key]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨c, hc⟩
    fin_cases c
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)

lemma three_inj (x₁ x₂ x₃ : G) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Function.Injective ![x₁, x₂, x₃] := by
  intro c c' h
  fin_cases c <;> fin_cases c' <;> simp_all [eq_comm]

/-- The adjacency relation of the Tanner graph, edge type by edge type, in terms of the three
group elements of every entry. -/
theorem tanner_layers (a₀ a₁ b₀ b₁ : GA G) (AA BB : Fin 2 → Fin 3 → G)
    (hA : ∀ i z, (![a₀, a₁] i).coeff z ≠ 0 ↔ ∃ c, z = AA i c)
    (hB : ∀ j z, (![b₀, b₁] j).coeff z ≠ 0 ↔ ∃ c, z = BB j c) (u v : TV G) :
    (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))).Adj u v ↔
      ∃ c, (Lay (fun i => AA i c) (fun j => BB j c)).Adj u v := by
  -- the four oriented edge types
  have hDX : ∀ (i j : Fin 2) (x : G) (k : Fin 1) (j' : Fin 2) (y : G),
      (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))).Adj
        (Sum.inl (Sum.inl ((i, j), x))) (Sum.inr (Sum.inl ((k, j'), y))) ↔
      ∃ c, (Lay (fun i => AA i c) (fun j => BB j c)).Adj
        (Sum.inl (Sum.inl ((i, j), x))) (Sum.inr (Sum.inl ((k, j'), y))) := by
    intro i j x k j' y
    rw [tadj_qX, hx_inl]
    simp only [lay_DX]
    by_cases hj : j' = j
    · rw [if_pos hj, hA]
      constructor
      · rintro ⟨c, hc⟩; exact ⟨c, hj, hc⟩
      · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
    · rw [if_neg hj]
      simp [hj]
  have hDZ : ∀ (i j : Fin 2) (x : G) (i' : Fin 2) (k : Fin 1) (y : G),
      (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))).Adj
        (Sum.inl (Sum.inl ((i, j), x))) (Sum.inr (Sum.inr ((i', k), y))) ↔
      ∃ c, (Lay (fun i => AA i c) (fun j => BB j c)).Adj
        (Sum.inl (Sum.inl ((i, j), x))) (Sum.inr (Sum.inr ((i', k), y))) := by
    intro i j x i' k y
    rw [tadj_qZ, hz_inl]
    simp only [lay_DZ]
    by_cases hi : i' = i
    · rw [if_pos hi, hB]
      constructor
      · rintro ⟨c, hc⟩; exact ⟨c, hi, hc⟩
      · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
    · rw [if_neg hi]
      simp [hi]
  have h5X : ∀ (p : Fin 1 × Fin 1) (x : G) (k : Fin 1) (j : Fin 2) (y : G),
      (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))).Adj
        (Sum.inl (Sum.inr (p, x))) (Sum.inr (Sum.inl ((k, j), y))) ↔
      ∃ c, (Lay (fun i => AA i c) (fun j => BB j c)).Adj
        (Sum.inl (Sum.inr (p, x))) (Sum.inr (Sum.inl ((k, j), y))) := by
    intro p x k j y
    rw [tadj_qX, hx_inr, hB]
    simp only [lay_5X]
  have h5Z : ∀ (p : Fin 1 × Fin 1) (x : G) (i : Fin 2) (k : Fin 1) (y : G),
      (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))).Adj
        (Sum.inl (Sum.inr (p, x))) (Sum.inr (Sum.inr ((i, k), y))) ↔
      ∃ c, (Lay (fun i => AA i c) (fun j => BB j c)).Adj
        (Sum.inl (Sum.inr (p, x))) (Sum.inr (Sum.inr ((i, k), y))) := by
    intro p x i k y
    rw [tadj_qZ, hz_inr, hA]
    simp only [lay_5Z]
  -- the oriented statement for every qubit–check pair
  have hqc : ∀ (q : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G)
      (w : ((Fin 1 × Fin 2) × G) ⊕ ((Fin 2 × Fin 1) × G)),
      (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))).Adj
        (Sum.inl q) (Sum.inr w) ↔
      ∃ c, (Lay (fun i => AA i c) (fun j => BB j c)).Adj (Sum.inl q) (Sum.inr w) := by
    rintro (⟨⟨i, j⟩, x⟩ | ⟨p, x⟩) (⟨⟨k, j'⟩, y⟩ | ⟨⟨i', k⟩, y⟩)
    · exact hDX i j x k j' y
    · exact hDZ i j x i' k y
    · exact h5X p x k j' y
    · exact h5Z p x i' k y
  rcases u with q | w <;> rcases v with q' | w'
  · exact ⟨fun h => absurd h (tadj_qq _ _ _ _), fun ⟨c, hc⟩ => absurd hc (lay_qq _ _ _ _)⟩
  · exact hqc q w'
  · rw [SimpleGraph.adj_comm, hqc q' w]
    exact exists_congr (fun c => SimpleGraph.adj_comm _ _ _)
  · exact ⟨fun h => absurd h (tadj_cc _ _ _ _), fun ⟨c, hc⟩ => absurd hc (lay_cc _ _ _ _)⟩

/-- Distinct layers share no edge. -/
theorem layers_disj (AA BB : Fin 2 → Fin 3 → G)
    (hAi : ∀ i, Function.Injective (AA i)) (hBi : ∀ j, Function.Injective (BB j)) (u v : TV G)
    (c c' : Fin 3) (h : (Lay (fun i => AA i c) (fun j => BB j c)).Adj u v)
    (h' : (Lay (fun i => AA i c') (fun j => BB j c')).Adj u v) : c = c' := by
  have hqc : ∀ (q : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G)
      (w : ((Fin 1 × Fin 2) × G) ⊕ ((Fin 2 × Fin 1) × G)),
      (Lay (fun i => AA i c) (fun j => BB j c)).Adj (Sum.inl q) (Sum.inr w) →
      (Lay (fun i => AA i c') (fun j => BB j c')).Adj (Sum.inl q) (Sum.inr w) → c = c' := by
    rintro (⟨⟨i, j⟩, x⟩ | ⟨p, x⟩) (⟨⟨k, j'⟩, y⟩ | ⟨⟨i', k⟩, y⟩) h h'
    · rw [lay_DX] at h h'
      exact hAi i (h.2.symm.trans h'.2)
    · rw [lay_DZ] at h h'
      exact hBi j (h.2.symm.trans h'.2)
    · rw [lay_5X] at h h'
      exact hBi j' (h.symm.trans h')
    · rw [lay_5Z] at h h'
      exact hAi i' (h.symm.trans h')
  rcases u with q | w <;> rcases v with q' | w'
  · exact absurd h (lay_qq _ _ _ _)
  · exact hqc q w' h h'
  · exact hqc q' w h.symm h'.symm
  · exact absurd h (lay_cc _ _ _ _)

theorem decomp (a₀ a₁ b₀ b₁ : GA G) (h : IsMittenForm a₀ a₁ b₀ b₁) :
    HasPlanarDecomposition
      (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))) 3 := by
  obtain ⟨⟨g₁, g₂, g₃, g₄, g₅, ha₀, ha₁⟩, ⟨h₁, h₂, h₃, h₄, h₅, hb₀, hb₁⟩, _, _⟩ := h
  let AA : Fin 2 → Fin 3 → G := ![![g₁, g₂, g₃], ![1, g₄, g₅]]
  let BB : Fin 2 → Fin 3 → G := ![![h₁, h₂, h₃], ![1, h₄, h₅]]
  have hA : ∀ i z, (![a₀, a₁] i).coeff z ≠ 0 ↔ ∃ c, z = AA i c := by
    intro i z
    fin_cases i
    · exact coeff_three_iff a₀ _ _ _ ha₀ z
    · exact coeff_three_iff a₁ _ _ _ ha₁ z
  have hB : ∀ j z, (![b₀, b₁] j).coeff z ≠ 0 ↔ ∃ c, z = BB j c := by
    intro j z
    fin_cases j
    · exact coeff_three_iff b₀ _ _ _ hb₀ z
    · exact coeff_three_iff b₁ _ _ _ hb₁ z
  have hAi : ∀ i, Function.Injective (AA i) := by
    intro i
    fin_cases i
    · exact three_inj _ _ _ ha₀.2.1 ha₀.2.2.1 ha₀.2.2.2
    · exact three_inj _ _ _ ha₁.2.1 ha₁.2.2.1 ha₁.2.2.2
  have hBi : ∀ j, Function.Injective (BB j) := by
    intro j
    fin_cases j
    · exact three_inj _ _ _ hb₀.2.1 hb₀.2.2.1 hb₀.2.2.2
    · exact three_inj _ _ _ hb₁.2.1 hb₁.2.2.1 hb₁.2.2.2
  refine ⟨fun c => Lay (fun i => AA i c) (fun j => BB j c), ?_, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | h u v => exact tanner_layers a₀ a₁ b₀ b₁ AA BB hA hB u v
  · intro c c' hcc'
    rw [Set.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | h u v => exact hcc' (layers_disj AA BB hAi hBi u v c c' he he')
  · intro c
    exact lay_planar _ _

end Decomp

end T14

/-- **Theorem 14** (arXiv:2607.28795v2, p. 90). The Tanner graph of every mitten code
(Definition 4: check weight `w = 9`, encoding rate `r = 20%`) has planar thickness exactly `3`. -/
theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (h : IsMittenCode a₀ a₁ b₀ b₁) :
    planarThickness (tannerGraph (lpHX (row2 a₀ a₁) (row2 b₀ b₁))
      (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))) = 3 := by
  apply le_antisymm
  · exact Nat.sInf_le (T14.decomp a₀ a₁ b₀ b₁ h.1)
  · exact MittenQLDPC.corollary_2 a₀ a₁ b₀ b₁ h
