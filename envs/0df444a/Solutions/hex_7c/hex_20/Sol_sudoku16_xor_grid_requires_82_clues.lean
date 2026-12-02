-- Prove2me | solution 1 for sudoku16_xor_grid_requires_82_clues
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T16:42:36.296135+00:00
-- url     : https://prove2.me/submissions/6db037aa-d93e-4287-ab02-404869b2d1b9

import Theorems.hex_52.hex_f5.Thm_sudoku16_xor_fifteen_five_clue_panels_leave_an_alternative
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.BitIndices

set_option autoImplicit false

namespace Sudoku81

abbrev Q := Fin 4
abbrev Cell := Q × Q × Q × Q
abbrev Symbol := Q × Q
abbrev Grid := Cell → Symbol

/-- The first and third coordinates identify the band and stack. -/
def Valid (g : Grid) : Prop :=
  (∀ a b c d c' d', g (a, b, c, d) = g (a, b, c', d') → c = c' ∧ d = d') ∧
  (∀ a b c d a' b', g (a, b, c, d) = g (a', b', c, d) → a = a' ∧ b = b') ∧
  (∀ a b c d b' d', g (a, b, c, d) = g (a, b', c, d') → b = b' ∧ d = d')

def Determines (g : Grid) (clues : Finset Cell) : Prop :=
  ∀ other : Grid, Valid other → (∀ p ∈ clues, other p = g p) → other = g

def xor4 (x y : Q) : Q := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem xor_left_cancel : ∀ a b c : Q, xor4 a b = xor4 a c → b = c := by decide
private theorem xor_right_cancel : ∀ a b c : Q, xor4 b a = xor4 c a → b = c := by decide
private theorem xor_comm : ∀ a b : Q, xor4 a b = xor4 b a := by decide

def grid : Grid := fun (a, b, c, d) => (xor4 a d, xor4 b c)

def Latin (f : Q → Q → Q) : Prop :=
  (∀ a, Function.Injective (f a)) ∧ (∀ b, Function.Injective (fun a => f a b))

theorem xor_latin : Latin xor4 :=
  ⟨fun a _ _ h => xor_left_cancel a _ _ h, fun b _ _ h => xor_right_cancel b _ _ h⟩

/-- Replace a panel indexed by the band and the column within a stack. -/
def replaceSecond (a₀ d₀ : Q) (f : Q → Q → Q) : Grid :=
  fun (a, b, c, d) => (xor4 a d, if a = a₀ ∧ d = d₀ then f b c else xor4 b c)

theorem replaceSecond_valid (a₀ d₀ : Q) (f : Q → Q → Q) (hf : Latin f) :
    Valid (replaceSecond a₀ d₀ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d c' d' h
    have hd := xor_left_cancel a d d' (congrArg Prod.fst h)
    subst d'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨hf.1 b (by simpa [replaceSecond, test] using h'), rfl⟩
    · exact ⟨xor_left_cancel b c c' (by simpa [replaceSecond, test] using h'), rfl⟩
  · intro a b c d a' b' h
    have ha := xor_right_cancel d a a' (congrArg Prod.fst h)
    subst a'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨rfl, hf.2 c (by simpa [replaceSecond, test] using h')⟩
    · exact ⟨rfl, xor_right_cancel c b b' (by simpa [replaceSecond, test] using h')⟩
  · intro a b c d b' d' h
    have hd := xor_left_cancel a d d' (congrArg Prod.fst h)
    subst d'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨hf.2 c (by simpa [replaceSecond, test] using h'), rfl⟩
    · exact ⟨xor_right_cancel c b b' (by simpa [replaceSecond, test] using h'), rfl⟩

theorem grid_valid : Valid grid := by
  have eq : replaceSecond 0 0 xor4 = grid := by
    funext p
    rcases p with ⟨a, b, c, d⟩
    simp [replaceSecond, grid]
  exact eq ▸ replaceSecond_valid 0 0 xor4 xor_latin

/-- Replacing the first symbol coordinate respects the same three house rules. -/
def replaceFirst (b₀ c₀ : Q) (f : Q → Q → Q) : Grid :=
  fun (a, b, c, d) => (if b = b₀ ∧ c = c₀ then f a d else xor4 a d, xor4 b c)

theorem replaceFirst_valid (b₀ c₀ : Q) (f : Q → Q → Q) (hf : Latin f) :
    Valid (replaceFirst b₀ c₀ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d c' d' h
    have hc := xor_left_cancel b c c' (congrArg Prod.snd h)
    subst c'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨rfl, hf.1 a (by simpa [replaceFirst, test] using h')⟩
    · exact ⟨rfl, xor_left_cancel a d d' (by simpa [replaceFirst, test] using h')⟩
  · intro a b c d a' b' h
    have hb := xor_right_cancel c b b' (congrArg Prod.snd h)
    subst b'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨hf.2 d (by simpa [replaceFirst, test] using h'), rfl⟩
    · exact ⟨xor_right_cancel d a a' (by simpa [replaceFirst, test] using h'), rfl⟩
  · intro a b c d b' d' h
    have hb := xor_right_cancel c b b' (congrArg Prod.snd h)
    subst b'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨rfl, hf.1 a (by simpa [replaceFirst, test] using h')⟩
    · exact ⟨rfl, xor_left_cancel a d d' (by simpa [replaceFirst, test] using h')⟩

theorem hits_changed {clues : Finset Cell} {other : Grid}
    (h : Determines grid clues) (hv : Valid other) (hne : other ≠ grid) :
    ∃ p ∈ clues, other p ≠ grid p := by
  classical
  by_contra hn
  apply hne (h other hv ?_)
  intro p hp
  by_contra hp'
  exact hn ⟨p, hp, hp'⟩


def rowOf (p : Cell) : Q × Q := (p.1, p.2.1)
def columnOf (p : Cell) : Q × Q := (p.2.2.1, p.2.2.2)
def boxOf (p : Cell) : Q × Q := (p.1, p.2.2.1)

def InjectiveIn (g : Grid) (house : Cell → Q × Q) : Prop :=
  ∀ p q, house p = house q → g p = g q → p = q

theorem valid_iff (g : Grid) :
    Valid g ↔ InjectiveIn g rowOf ∧ InjectiveIn g columnOf ∧ InjectiveIn g boxOf := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hr hg
      change (a,b) = (u,v) at hr
      have ⟨ha,hb⟩ := Prod.mk.inj hr
      subst u; subst v
      obtain ⟨hc,hd⟩ := h.1 a b c d w z hg
      subst w; subst z
      rfl
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hc hg
      change (c,d) = (w,z) at hc
      have ⟨hx,hy⟩ := Prod.mk.inj hc
      subst w; subst z
      obtain ⟨ha,hb⟩ := h.2.1 a b c d u v hg
      subst u; subst v
      rfl
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hh hg
      change (a,c) = (u,w) at hh
      have ⟨hx,hy⟩ := Prod.mk.inj hh
      subst u; subst w
      obtain ⟨hb,hd⟩ := h.2.2 a b c d v z hg
      subst v; subst z
      rfl
  · rintro ⟨hr, hc, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d u v eq
      have h := hr (a,b,c,d) (a,b,u,v) rfl eq
      exact ⟨congrArg (fun p : Cell => p.2.2.1) h, congrArg (fun p : Cell => p.2.2.2) h⟩
    · intro a b c d u v eq
      have h := hc (a,b,c,d) (u,v,c,d) rfl eq
      exact ⟨congrArg (fun p : Cell => p.1) h, congrArg (fun p : Cell => p.2.1) h⟩
    · intro a b c d u v eq
      have h := hb (a,b,c,d) (a,u,c,v) rfl eq
      exact ⟨congrArg (fun p : Cell => p.2.1) h, congrArg (fun p : Cell => p.2.2.2) h⟩

private theorem xor_assoc' : ∀ a b c : Q, xor4 (xor4 a b) c = xor4 a (xor4 b c) := by decide
private theorem xor_swap : ∀ a b c : Q, xor4 (xor4 a b) c = xor4 (xor4 a c) b := by decide

def rowMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (a,b,xor4 c y,xor4 d x)
def colMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (xor4 a x,xor4 b y,c,d)
def boxMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (a,xor4 b y,c,xor4 d x)

def toggle (x y : Q) (v : Symbol) : Symbol := (xor4 v.1 x, xor4 v.2 y)

def switch (x y : Q) (support : Finset Cell) (p : Cell) : Symbol :=
  if p ∈ support then toggle x y (grid p) else grid p

private theorem mate_preserves (house : Cell → Q × Q) (mate : Cell → Cell)
    (x y : Q) (support : Finset Cell)
    (hg : InjectiveIn grid house) (hi : Function.Injective mate)
    (hs : ∀ p ∈ support, mate p ∈ support)
    (hh : ∀ p, house (mate p) = house p)
    (hv : ∀ p, grid (mate p) = toggle x y (grid p)) :
    InjectiveIn (switch x y support) house := by
  intro p q hpq hval
  unfold switch at hval
  by_cases hp : p ∈ support <;> by_cases hq : q ∈ support
  · rw [if_pos hp, if_pos hq, ← hv p, ← hv q] at hval
    exact hi (hg _ _ (by rw [hh, hh, hpq]) hval)
  · rw [if_pos hp, if_neg hq, ← hv p] at hval
    have eq := hg (mate p) q (by rw [hh, hpq]) hval
    exact False.elim (hq (eq ▸ hs p hp))
  · rw [if_neg hp, if_pos hq, ← hv q] at hval
    have eq := hg p (mate q) (by rw [hh, hpq]) hval
    exact False.elim (hp (eq.symm ▸ hs q hq))
  · rw [if_neg hp, if_neg hq] at hval
    exact hg _ _ hpq hval

theorem switch_valid (x y : Q) (support : Finset Cell)
    (hr : ∀ p ∈ support, rowMate x y p ∈ support)
    (hc : ∀ p ∈ support, colMate x y p ∈ support)
    (hb : ∀ p ∈ support, boxMate x y p ∈ support) :
    Valid (switch x y support) := by
  obtain ⟨hrow,hcol,hbox⟩ := (valid_iff grid).mp grid_valid
  apply (valid_iff _).mpr
  refine ⟨mate_preserves rowOf (rowMate x y) x y support hrow ?_ hr ?_ ?_,
    mate_preserves columnOf (colMate x y) x y support hcol ?_ hc ?_ ?_,
    mate_preserves boxOf (boxMate x y) x y support hbox ?_ hb ?_ ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [rowMate, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,hc,hd⟩ := eq
    rw [xor_right_cancel y _ _ hc, xor_right_cancel x _ _ hd]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [rowMate, grid, toggle, xor_assoc']
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [colMate, Prod.mk.injEq] at eq
    obtain ⟨ha,hb,rfl,rfl⟩ := eq
    rw [xor_right_cancel x _ _ ha, xor_right_cancel y _ _ hb]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [colMate, grid, toggle, xor_swap]
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [boxMate, Prod.mk.injEq] at eq
    obtain ⟨rfl,hb,rfl,hd⟩ := eq
    rw [xor_right_cancel y _ _ hb, xor_right_cancel x _ _ hd]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [boxMate, grid, toggle, xor_swap, xor_assoc']
    rw [xor_comm d x]

theorem must_hit_switch {clues support : Finset Cell} {x y : Q}
    (h : Determines grid clues) (hne : support.Nonempty) (hxy : (x,y) ≠ (0,0))
    (hr : ∀ p ∈ support, rowMate x y p ∈ support)
    (hc : ∀ p ∈ support, colMate x y p ∈ support)
    (hb : ∀ p ∈ support, boxMate x y p ∈ support) :
    ∃ p ∈ clues, p ∈ support := by
  have zero : ∀ a : Q, xor4 a 0 = a := by decide
  obtain ⟨p,hp⟩ := hne
  have diff : switch x y support ≠ grid := by
    intro eq
    have rel := congrFun eq p
    rw [switch, if_pos hp] at rel
    have h1 := congrArg Prod.fst rel
    have h2 := congrArg Prod.snd rel
    change xor4 (grid p).1 x = (grid p).1 at h1
    change xor4 (grid p).2 y = (grid p).2 at h2
    exact hxy (Prod.ext (xor_left_cancel _ _ 0 (h1.trans (zero _).symm))
      (xor_left_cancel _ _ 0 (h2.trans (zero _).symm)))
  obtain ⟨q,hq,hval⟩ := hits_changed h (switch_valid x y support hr hc hb) diff
  refine ⟨q,hq,?_⟩
  by_contra hn
  exact hval (if_neg hn)



theorem must_hit_second {clues : Finset Cell} (h : Determines grid clues)
    (a₀ d₀ : Q) (f : Q → Q → Q) (hf : Latin f) (hdiff : f ≠ xor4) :
    ∃ b c, (a₀,b,c,d₀) ∈ clues ∧ f b c ≠ xor4 b c := by
  have hd : replaceSecond a₀ d₀ f ≠ grid := by
    intro eq
    apply hdiff
    funext b c
    have e := congrArg Prod.snd (congrFun eq (a₀,b,c,d₀))
    simpa [replaceSecond, grid] using e
  obtain ⟨⟨a,b,c,d⟩,hp,hval⟩ := hits_changed h (replaceSecond_valid a₀ d₀ f hf) hd
  by_cases test : a = a₀ ∧ d = d₀
  · obtain ⟨rfl,rfl⟩ := test
    exact ⟨b,c,hp,by simpa [replaceSecond, grid] using hval⟩
  · exact False.elim (hval (by simp [replaceSecond, grid, test]))

theorem must_hit_first {clues : Finset Cell} (h : Determines grid clues)
    (b₀ c₀ : Q) (f : Q → Q → Q) (hf : Latin f) (hdiff : f ≠ xor4) :
    ∃ a d, (a,b₀,c₀,d) ∈ clues ∧ f a d ≠ xor4 a d := by
  have hd : replaceFirst b₀ c₀ f ≠ grid := by
    intro eq
    apply hdiff
    funext a d
    have e := congrArg Prod.fst (congrFun eq (a,b₀,c₀,d))
    simpa [replaceFirst, grid] using e
  obtain ⟨⟨a,b,c,d⟩,hp,hval⟩ := hits_changed h (replaceFirst_valid b₀ c₀ f hf) hd
  by_cases test : b = b₀ ∧ c = c₀
  · obtain ⟨rfl,rfl⟩ := test
    exact ⟨a,d,hp,by simpa [replaceFirst, grid] using hval⟩
  · exact False.elim (hval (by simp [replaceFirst, grid, test]))


end Sudoku81



namespace Sudoku81

abbrev Pair := Q × Q

def panelKey (second : Bool) (p : Cell) : Pair :=
  if second then (p.1, p.2.2.2) else (p.2.1, p.2.2.1)

def slot (second : Bool) (key t : Pair) : Cell :=
  if second then (key.1,t.1,t.2,key.2) else (t.1,key.1,key.2,t.2)

def selected (clues : Finset Cell) (second : Bool) (key : Pair) : Finset Pair :=
  Finset.univ.filter fun t => slot second key t ∈ clues

theorem selected_card (clues : Finset Cell) (second : Bool) (key : Pair) :
    (selected clues second key).card = (clues.filter (fun p => panelKey second p = key)).card := by
  apply Finset.card_bij (fun t _ => slot second key t)
  · intro t h
    rcases key with ⟨a,b⟩
    cases second <;> simpa [selected,slot,panelKey] using h
  · intro x hx y hy eq
    cases second <;> simpa [slot,Prod.ext_iff] using eq
  · rintro ⟨a,b,c,d⟩ h
    rcases key with ⟨u,v⟩
    cases second
    · obtain ⟨hp,rfl,rfl⟩ := (show (a,b,c,d) ∈ clues ∧ b = u ∧ c = v by simpa [panelKey] using h)
      exact ⟨(a,d),by simpa [selected,slot] using hp,rfl⟩
    · obtain ⟨hp,rfl,rfl⟩ := (show (a,b,c,d) ∈ clues ∧ a = u ∧ d = v by simpa [panelKey] using h)
      exact ⟨(b,c),by simpa [selected,slot] using hp,rfl⟩

theorem sum_selected (clues : Finset Cell) (second : Bool) :
    ∑ k : Pair, (selected clues second k).card = clues.card := by
  simp_rw [selected_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := panelKey second)
    (t := Finset.univ) (s := clues) (fun _ _ => Finset.mem_univ _)).symm

theorem five_each {clues : Finset Cell} {second : Bool} (total : clues.card ≤ 80)
    (lower : ∀ k, 5 ≤ (selected clues second k).card) (k : Pair) :
    (selected clues second k).card = 5 := by
  by_contra hn
  have strict : (∑ _ : Pair, (5 : Nat)) < ∑ j : Pair, (selected clues second j).card :=
    Finset.sum_lt_sum (fun j _ => lower j) ⟨k,Finset.mem_univ _,by have := lower k; omega⟩
  rw [sum_selected] at strict
  have card : (∑ _ : Pair, (5 : Nat)) = 80 := by decide
  omega

def moveCell (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d) => (a,u b,v c,d)
  invFun := fun (a,b,c,d) => (a,u.symm b,v.symm c,d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp

def moveSymbol (w : Q ≃ Q) : Symbol ≃ Symbol := Equiv.prodCongr (Equiv.refl _) w

theorem determines_move {clues : Finset Cell} (hd : Determines grid clues)
    (u v w : Q ≃ Q) (hx : ∀ b c, w (xor4 b c) = xor4 (u b) (v c)) :
    Determines grid (clues.map (moveCell u v).toEmbedding) := by
  intro other hv hclues
  let back : Grid := fun p => (moveSymbol w).symm (other (moveCell u v p))
  have hb : Valid back := by
    refine ⟨?_,?_,?_⟩
    · intro a b c d c' d' he
      obtain ⟨h1,h2⟩ := hv.1 a (u b) (v c) d (v c') d' ((moveSymbol w).symm.injective he)
      exact ⟨v.injective h1,h2⟩
    · intro a b c d a' b' he
      obtain ⟨h1,h2⟩ := hv.2.1 a (u b) (v c) d a' (u b') ((moveSymbol w).symm.injective he)
      exact ⟨h1,u.injective h2⟩
    · intro a b c d b' d' he
      obtain ⟨h1,h2⟩ := hv.2.2 a (u b) (v c) d (u b') d' ((moveSymbol w).symm.injective he)
      exact ⟨u.injective h1,h2⟩
  have commute (p : Cell) : (moveSymbol w) (grid p) = grid (moveCell u v p) := by
    rcases p with ⟨a,b,c,d⟩
    exact Prod.ext rfl (hx b c)
  have eq := hd back hb (by
    intro p hp
    change (moveSymbol w).symm (other (moveCell u v p)) = grid p
    have same : other (moveCell u v p) = grid (moveCell u v p) :=
      hclues (moveCell u v p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [same, ← commute, Equiv.symm_apply_apply])
  funext p
  obtain ⟨q,rfl⟩ := (moveCell u v).surjective p
  rw [← commute]
  exact ((moveSymbol w).symm_apply_eq).mp (congrFun eq q)

end Sudoku81


namespace Sudoku81

def pairIndex (p : Pair) : Nat := 4 * p.1.val + p.2.val

theorem pairIndex_inj : Function.Injective pairIndex := by
  intro p q eq
  have : ∀ x y : Pair, pairIndex x = pairIndex y → x = y := by decide
  exact this p q eq

private def pack : List Pair → Nat
  | [] => 0
  | p :: ps => 2^(pairIndex p) ||| pack ps

private theorem pack_bit (xs : List Pair) (i : Nat) :
    (pack xs).testBit i = true ↔ ∃ p ∈ xs, pairIndex p = i := by
  induction xs with
  | nil => simp [pack]
  | cons p ps ih =>
    simp only [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (eq | ⟨q,hq,eq⟩)
      · exact ⟨p,Or.inl rfl,eq⟩
      · exact ⟨q,Or.inr hq,eq⟩
    · rintro ⟨q,rfl|hq,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨q,hq,eq⟩

private theorem pack_lt (xs : List Pair) : pack xs < 2 ^ 16 := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    apply Nat.or_lt_two_pow _ ih
    have small : ∀ q : Pair, 2 ^ pairIndex q < (2 : Nat)^16 := by decide
    exact small p

noncomputable def panelMask (s : Finset Pair) : Fin 65536 :=
  ⟨pack s.toList,pack_lt s.toList⟩

theorem panelMask_bit (s : Finset Pair) (p : Pair) :
    (panelMask s).val.testBit (pairIndex p) = true ↔ p ∈ s := by
  change (pack s.toList).testBit _ = true ↔ _
  rw [pack_bit]
  constructor
  · rintro ⟨q,hq,eq⟩
    simpa [← pairIndex_inj eq] using hq
  · exact fun h => ⟨p,Finset.mem_toList.mpr h,rfl⟩

theorem panelMask_pop (s : Finset Pair) : (panelMask s).val.bitIndices.length = s.card := by
  have e : (panelMask s).val.bitIndices.toFinset = s.image pairIndex := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_image]
    change (pack s.toList).testBit i = true ↔ _
    simpa using pack_bit s.toList i
  rw [← List.toFinset_card_of_nodup (Nat.bitIndices_nodup), e,
    Finset.card_image_of_injective _ pairIndex_inj]

end Sudoku81


namespace Sudoku81

/-- Check all binary words whose number of set bits, plus the offset, is at most five. -/
def visitSmall : Nat → Nat → (Nat → Bool) → Bool
  | 0, w, f => if 5 < w then true else f 0
  | n+1, w, f => if 5 < w then true else
      visitSmall n w (fun x => f (2*x)) && visitSmall n (w+1) (fun x => f (2*x+1))

theorem visitSmall_sound (n w : Nat) (f : Nat → Bool)
    (checked : visitSmall n w f = true) (m : Nat) (bound : m < 2^n)
    (weight : w + m.bitIndices.length ≤ 5) : f m = true := by
  induction n generalizing w m f with
  | zero =>
    have eq : m = 0 := by simpa using bound
    subst m
    simpa [visitSmall,show ¬5 < w by omega] using checked
  | succ n ih =>
    have hw : ¬5 < w := by omega
    simp only [visitSmall,if_neg hw,Bool.and_eq_true] at checked
    have divBound : m/2 < 2^n := by rw [Nat.pow_succ] at bound; omega
    by_cases even : m%2 = 0
    · have eq : 2*(m/2) = m := by omega
      have count : (m/2).bitIndices.length = m.bitIndices.length := by
        conv_rhs => rw [← eq, Nat.bitIndices_two_mul, List.length_map]
      have h := ih w (fun x => f (2*x)) checked.1 (m/2) divBound (by omega)
      exact eq ▸ h
    · have eq : 2*(m/2)+1 = m := by omega
      have count : (m/2).bitIndices.length + 1 = m.bitIndices.length := by
        conv_rhs => rw [← eq,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      have h := ih (w+1) (fun x => f (2*x+1)) checked.2 (m/2) divBound (by omega)
      exact eq ▸ h

end Sudoku81


namespace Sudoku81

def witnesses : List (Nat × Nat) := [(51, 458142945), (204, 458154420), (1285, 460108230), (1632, 460492260), (2448, 462254820), (2570, 466006380), (13056, 508277220), (20560, 961450980), (24582, 659468760), (32235, 916244835), (32445, 768768135), (36873, 3629035815), (41120, 2471377380), (48510, 3526199160), (48855, 2620810185), (52224, 1260302820), (55230, 3378722460), (56295, 2022125010), (59355, 2272842285), (60285, 1674157110)]
def shapes : List Nat := [5251, 5254, 5258, 5266, 5282, 5314, 5506, 5762, 6181, 6182, 6188, 6196, 6244, 6308, 6436, 6692, 7204, 7298, 9241, 9242, 9244, 9272, 9304, 9368, 9496, 9752, 10307, 10309, 10313, 10321, 10337, 10433, 10561, 10817, 11288, 11329, 13336, 13442, 14372, 14401, 16681, 16682, 16684, 16696, 16744, 16808, 17027, 17029, 17033, 17041, 17057, 17089, 17192, 17281, 17704, 18049, 18728, 19073, 20776, 21121, 21634, 22564, 24872, 25217, 25624, 26689, 33091, 33094, 33098, 33106, 33122, 33218, 33301, 33302, 33308, 33332, 33364, 33428, 33556, 33602, 34114, 34324, 35138, 35348, 37186, 37396, 38018, 38948, 41282, 41492, 42008, 43073, 49448, 49474, 49684, 49793]
def hitsPanels (m : Nat) := witnesses.all fun e => m &&& e.1 != 0
def shapeTest (m : Nat) := !hitsPanels m || shapes.contains m

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_shapes : visitSmall 16 0 shapeTest = true := by decide +kernel

def squareFrom (code : Nat) (b c : Q) : Q :=
  ⟨(code >>> (2 * pairIndex (b,c))) % 4, Nat.mod_lt _ (by decide)⟩

def WitnessFacts (e : Nat × Nat) : Prop :=
  (∀ a b c, squareFrom e.2 a b = squareFrom e.2 a c → b = c) ∧
  (∀ b a c, squareFrom e.2 a b = squareFrom e.2 c b → a = c) ∧
  (∃ b c, squareFrom e.2 b c ≠ xor4 b c) ∧
  (∀ b c, squareFrom e.2 b c ≠ xor4 b c → e.1.testBit (pairIndex (b,c)) = true)

instance (e : Nat × Nat) : Decidable (WitnessFacts e) := by unfold WitnessFacts; infer_instance

set_option maxHeartbeats 0 in
theorem witness_facts (e : Nat × Nat) (he : e ∈ witnesses) : WitnessFacts e := by
  have allFacts : witnesses.all (fun t => decide (WitnessFacts t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allFacts e he)

theorem panel_hits {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    hitsPanels (panelMask (selected s second k)).val = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨row,col,⟨b,c,hne⟩,bits⟩ := witness_facts e he
  have lat : Latin (squareFrom e.2) := ⟨fun i _ _ => row i _ _, fun i _ _ => col i _ _⟩
  have diff : squareFrom e.2 ≠ xor4 := fun eq => hne (congrFun (congrFun eq b) c)
  have hit : ∃ t ∈ selected s second k, e.1.testBit (pairIndex t) = true := by
    rcases k with ⟨u,v⟩
    cases second
    · obtain ⟨i,j,hc,hn⟩ := must_hit_first hd u v _ lat diff
      exact ⟨(i,j),by simpa [selected,slot] using hc,bits i j hn⟩
    · obtain ⟨i,j,hc,hn⟩ := must_hit_second hd u v _ lat diff
      exact ⟨(i,j),by simpa [selected,slot] using hc,bits i j hn⟩
  obtain ⟨t,ht,bt⟩ := hit
  apply bne_iff_ne.mpr
  intro hz
  have yes := (panelMask_bit _ t).mpr ht
  have hb : ((panelMask (selected s second k)).val &&& e.1).testBit (pairIndex t) = true := by
    rw [Nat.testBit_and,yes,bt]; rfl
  simp [hz] at hb

theorem shape_or_six {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    (panelMask (selected s second k)).val ∈ shapes ∨ 6 ≤ (selected s second k).card := by
  by_cases h : 6 ≤ (selected s second k).card
  · exact Or.inr h
  left
  let m := panelMask (selected s second k)
  have weight : 0 + m.val.bitIndices.length ≤ 5 := by
    dsimp [m]; rw [panelMask_pop]; omega
  have checked := visitSmall_sound 16 0 shapeTest checked_shapes m.val m.isLt weight
  simpa [shapeTest,m,panel_hits hd] using checked

theorem shapes_five (m : Nat) (hm : m ∈ shapes) : m.bitIndices.length = 5 := by
  have check : shapes.all (fun t => t.bitIndices.length == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check _ hm)

theorem panel_lower {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    5 ≤ (selected s second k).card := by
  rcases shape_or_six hd second k with h | h
  · have eq := shapes_five _ h
    rw [panelMask_pop] at eq
    omega
  · omega

theorem panel_shape {s : Finset Cell} (hd : Determines grid s) (hs : s.card ≤ 80)
    (second : Bool) (k : Pair) : (panelMask (selected s second k)).val ∈ shapes := by
  rcases shape_or_six hd second k with h | h
  · exact h
  · have eq := five_each hs (panel_lower hd second) k
    omega

end Sudoku81


namespace Sudoku81

/-- In either partition, a defining set of 81 clues has one six and fifteen fives. -/
theorem exceptional_panel {s : Finset Cell} (hd : Determines grid s)
    (total : s.card = 81) (dir : Bool) :
    ∃ e : Pair, (selected s dir e).card = 6 ∧
      ∀ k : Pair, k ≠ e → (selected s dir k).card = 5 := by
  classical
  let w := fun k : Pair => (selected s dir k).card - 5
  have counts (k : Pair) : (selected s dir k).card = w k + 5 := by
    have := panel_lower hd dir k
    dsimp [w]; omega
  have sum := sum_selected s dir
  simp_rw [counts] at sum
  rw [Finset.sum_add_distrib, total] at sum
  have base : (∑ _ : Pair, (5 : Nat)) = 80 := by decide
  have one : ∑ k : Pair, w k = 1 := by omega
  obtain ⟨e,he⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    simp [h] at one
  have split := Finset.sum_erase_add Finset.univ w (Finset.mem_univ e)
  have we : w e = 1 := by omega
  have rest : ∑ j ∈ Finset.univ.erase e, w j = 0 := by omega
  refine ⟨e, by have := counts e; omega, ?_⟩
  intro k hk
  have bound : w k ≤ ∑ j ∈ Finset.univ.erase e, w j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
  have := counts k
  omega

end Sudoku81

theorem solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧ ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 81 →
      ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by
  change Sudoku81.Valid Sudoku81.grid ∧ ∀ s : Finset Sudoku81.Cell, s.card ≤ 81 →
    ∃ other, Sudoku81.Valid other ∧ other ≠ Sudoku81.grid ∧ ∀ p ∈ s, other p = Sudoku81.grid p
  refine ⟨Sudoku81.grid_valid, ?_⟩
  intro s small
  classical
  by_contra absent
  have hd : Sudoku81.Determines Sudoku81.grid s := by
    intro other good agree
    by_contra diff
    exact absent ⟨other,good,diff,agree⟩
  have almost : ∃ e : Sudoku81.Pair, ∀ k : Sudoku81.Pair, k ≠ e → (Sudoku81.selected s true k).card = 5 := by
    by_cases exactSize : s.card = 81
    · obtain ⟨e,_,rest⟩ := Sudoku81.exceptional_panel hd exactSize true
      exact ⟨e,rest⟩
    · exact ⟨(0,0), fun k _ => Sudoku81.five_each (by omega) (Sudoku81.panel_lower hd true) k⟩
  obtain ⟨e,rest⟩ := almost
  obtain ⟨other,good,diff,agree⟩ := sudoku16_xor_fifteen_five_clue_panels_leave_an_alternative e s rest
  exact absent ⟨other,good,diff,fun p hp => agree p (Or.inl hp)⟩
