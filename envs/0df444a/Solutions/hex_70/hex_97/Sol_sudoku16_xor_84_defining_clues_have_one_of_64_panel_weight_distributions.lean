-- Prove2me | solution 1 for sudoku16_xor_84_defining_clues_have_one_of_64_panel_weight_distributions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T21:42:19.94999+00:00
-- url     : https://prove2.me/submissions/82a90aec-a9ba-4810-a32e-2063c9878e8c

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 0
set_option Elab.async false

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
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace XorPanelClasses
private theorem decomposeWeights {α : Type} [Fintype α] [DecidableEq α] (n : Nat) :
    ∀ w : α → Nat, ∑ i, w i = n →
      ∃ xs : List α, xs.length = n ∧ ∀ i, xs.count i = w i := by
  classical
  induction n with
  | zero =>
    intro w hw
    refine ⟨[],rfl,?_⟩
    intro i
    have h : w i ≤ ∑ j, w j :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (w j)) (Finset.mem_univ i)
    simp [hw] at h
    simp [h]
  | succ n ih =>
    intro w hw
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! h
      have empty : ∑ i, w i = 0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (h j))
      omega
    let tail := fun j => if j=i then w j-1 else w j
    have decomp (j) : w j = tail j + if j=i then 1 else 0 := by
      by_cases hj : j=i
      · subst j; simp [tail]; omega
      · simp [tail,hj]
    have sum : ∑ j, tail j = n := by
      conv at hw => lhs; arg 2; ext j; rw [decomp j]
      rw [Finset.sum_add_distrib] at hw
      have one : (∑ j : α, if j=i then (1:Nat) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ h; simp [h]
        · simp
      omega
    obtain ⟨xs,hn,hc⟩ := ih tail sum
    refine ⟨i::xs,by simp [hn],?_⟩
    intro j
    by_cases hj : i=j
    · subst j; simp [hc,tail]; omega
    · simp [hj,hc,tail,Ne.symm hj]

private theorem fourSurplus (w : Fin 16 → Nat) (lo : ∀ i, 5 ≤ w i) (total : ∑ i, w i = 84) :
    ∃ a b c d : Fin 16, ∀ i, w i=5+([a,b,c,d].count i) := by
  let delta := fun i => w i-5
  have recover (i) : w i = delta i + 5 := by have := lo i; dsimp [delta]; omega
  have sum : ∑ i, delta i = 4 := by
    conv at total => lhs; arg 2; ext i; rw [recover i]
    rw [Finset.sum_add_distrib] at total
    have base : (∑ _ : Fin 16, (5:Nat))=80 := by decide
    omega
  obtain ⟨xs,size,counts⟩ := decomposeWeights 4 delta sum
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, xs=[a,b,c,d] := by
    rcases xs with _ | ⟨a,xs⟩ <;> simp_all
    rcases xs with _ | ⟨b,xs⟩ <;> simp_all
    rcases xs with _ | ⟨c,xs⟩ <;> simp_all
    rcases xs with _ | ⟨d,xs⟩ <;> simp_all
  exact ⟨a,b,c,d,fun i => by have := counts i; have := recover i; omega⟩

private def pick (k : Nat) : Nat :=
  let r := k/32
  (((if r<64 then (if r<32 then (if r<16 then (if r<8 then (if r<4 then (if r<2 then (if r<1 then 0x22448910204081024408144c80016b59b348c953242c182846284080 else 0x62c68b1a3468d162c58b1600913183060c142860a142850a10481921) else (if r<3 then 0x54155542ae9d4454e8004628408508102282850a3870a02006284084 else 0x94ad5d47316dc420195386284096aaa65d47769dc40c01d286284886)) else (if r<6 then (if r<5 then 0x6a6c4b44d69008b6edd14a3040a64891208b0904208912238a2840a4 else 0x342c5b4802935872eca94a2840c614292b41482d248b69d14a2840a5) else (if r<7 then 0x94d981816944a4572d504a3048b66920c3068d1a08a952a2863048b4 else 0x606a5343429aa4955550463048b53541b481628da456a428463048d6))) else (if r<12 then (if r<10 then (if r<9 then 0x204081000000002000000608000022448910204081024408144c8001 else 0xa2c18308489122020409002018226549932410502000008800001032) else (if r<11 then 0x22448910204081024408002440012040810000000020000002000001 else 0x20408100204081020009002008012244891000000000008800200011)) else (if r<14 then (if r<13 then 0x2040814c04080020008044800010000000009000002000804480001 else 0x204890020130002000808480001000089000000a402000804504001) else (if r<15 then 0x22d88902244080204489060c881168408102040080204489060c8811 else 0x20408b402000802044890a2c88112045b10020008020448906148811)))) else (if r<24 then (if r<20 then (if r<18 then (if r<17 then 0x654993241050200000880000103283060c142860a142850a10481921 else 0x62c58d042850c0240810242c40028102040808102040810206280020) else (if r<19 then 0x41050404285020408500404808a14081020428502040802200480021 else 0x43050c042850204219020248002142850a142850200c850a00480021)) else (if r<22 then (if r<21 then 0x83060c14105020408102042810418102040808102040810208081021 else 0x8102040428504042850a1430102183060c142860a042850a142820a1) else (if r<23 then 0x815a09881060c042850206301941a900c4081060c08086020a101941 else 0x806e05481060c0428502063019413706b4081060c082860a06302941))) else (if r<28 then (if r<26 then (if r<25 then 0xa2c183084891220204090020182262c68b1a3468d162c58b16009131 else 0x6141830a14285060c183060840b062c58d042850c0240810242c4002) else (if r<27 then 0x62c5830a2c185056c181460080b162c583060c183060a0a306008831 else 0x62c583062c58b162595b060480b162c5830a2c58d02cc582860080b1)) else (if r<30 then (if r<29 then 0xa3428d08d4288862c5830a085151a3428d0a1104506342830a101151 else 0xa3428d0a22e35063468b0a086151a3428d0174284462c5830a085151) else (if r<31 then 0xa2c1830a3468d160c183060c58516141830a14285060c18306141831 else 0x62c68b0a3468d162c58b160c68b162c5850a14285062c58b1a0c5831))))) else (if r<48 then (if r<40 then (if r<36 then (if r<34 then (if r<33 then 0x204081000000002000000200000108102282850a3870a02006284084 else 0x62c583060c183060a0a3060088314081020428502040802200480021) else (if r<35 then 0x8102042850a14281020528100042040830000002072a42806080000 else 0x70e1c3872e5c387018a39608083852a542850a14280ca02295080028)) else (if r<38 then (if r<37 then 0x28000048d6800870a0a0060800147080000b11040070a0a206080038 else 0x2010830282a35872a0a00608401400002281402d4472a0a006084014) else (if r<39 then 0x955820c201000070a02106080804a92060460a020070a02306080828 else 0x203a5542000a3870a421062808041c12b48080002070a42106280804))) else (if r<44 then (if r<42 then (if r<41 then 0x224489102040810244080024400154155542ae9d4454e80046284085 else 0x62c5830a2c185056c181460080b141050404285020408500404808a1) else (if r<43 then 0x60425b00082da056ec004608008008102042850a1428102052810004 else 0x56ad52a9caa7aa541d59456800aa757afba76edd3a0ee9d8460848ba)) else (if r<46 then (if r<45 then 0x74f86b08d6dd089eead9460800ba4091008b31042054e9014a0800c4 else 0x1e01734002a3599cec014a28409500295301402dc454ed01460840ba) else (if r<47 then 0x975950d5ca86a0557e58460808aaa9246b068c180854e980461008d4 else 0xa3e5d41e01d2056e980462808aa1e16b490029f2457788046304885)))) else (if r<56 then (if r<52 then (if r<50 then (if r<49 then 0x2244891000000000008800200011aaa65d47769dc40c01d286284886 else 0x62c5830a2c58d02cc582860080b142850a142850200c850a00480021) else (if r<51 then 0x757afba76edd3a0ee9d8460848ba52a542850a14280ca02295080028 else 0xc183062c58b160c583862c1800661258548d6ada02c01d286284000)) else (if r<54 then (if r<53 then 0x6124cb48d69d882d6dd28628003b8881024b1104202c81d28a080044 else 0x3ca4050007e3582d19da8a28403b7eb6f503eeed442d69da8628405a) else (if r<55 then 0x97583180178ca00cc2fa860848cba924c30a141a240d51d2860848d4 else 0x603a5d43cfd8440cc1d2962848d51ca6b4952b64a00d26f2962848a9))) else (if r<60 then (if r<58 then (if r<57 then 0x204081002040810200090020080194ad5d47316dc420195386284096 else 0x62c583062c58b162595b060480b143050c0428502042190202480021) else (if r<59 then 0x56ad52a9caa7aa541d59456800aa70e1c3872e5c387018a396080838 else 0x955a5b0b281044201953862840900c183062c58b160c583862c18006)) else (if r<62 then (if r<61 then 0x9c404b08d6cb08405a7b862800db8101234b310420885953862800c4 else 0x7ae6cb0727a359b25a73962840b95e390543c82dc4405953962840c5) else (if r<63 then 0x9559598b2804a49619538608482ba920c30615183460195386100854 else 0x563e5547abe74094195b8628484a1e42b487238840ac195b8630482b)))))) else (if r<96 then (if r<80 then (if r<72 then (if r<68 then (if r<66 then (if r<65 then 0x90000020008044800014891208b0904208912238a2840a4 else 0xa3428d0a1104506342830a1011518102040808102040810208081021) else (if r<67 then 0x4091008b31042054e9014a0800c47080000b11040070a0a206080038 else 0x8101234b310420885953862800c48881024b1104202c81d28a080044)) else (if r<70 then (if r<69 then 0x12204884c90409102040810800088102034b2944a04081000a080020 else 0x7b62c3cb111359b362cd8a1000584891224889122589122448881224) else (if r<71 then 0x5cd9218b0904c04881000a30002468b0c2478904346890400a100008 else 0x80697347a904c08111038a3000243491b2cb0904408081220a100024))) else (if r<76 then (if r<74 then (if r<73 then 0x2040814c04080020008044800016a6c4b44d69008b6edd14a3040a6 else 0xa3428d08d4288862c5830a08515183060c1410502040810204281041) else (if r<75 then 0x74f86b08d6dd089eead9460800ba28000048d6800870a0a006080014 else 0x9c404b08d6cb08405a7b862800db6124cb48d69d882d6dd28628003b)) else (if r<78 then (if r<77 then 0x6b40cb48d690082cedd00a2800a012204884c9040910204081080008 else 0x4c993264c9e3268d1a3468c813267efdf3e4f6ed24b76addaa1040da) else (if r<79 then 0x5cd84994cf8c891264680a3040896920cd04cf9a0860d1804a1040b4 else 0xa06d7344cfda899cc1d14a3040b53699b484cfe8082125f00a10409b)))) else (if r<88 then (if r<84 then (if r<82 then (if r<81 then 0x89000000a40200080450400114292b41482d248b69d14a2840a5 else 0xa3428d0174284462c5830a08515183060c142860a042850a142820a1) else (if r<83 then 0x295301402dc454ed01460840ba00002281402d4472a0a006084014 else 0x5e390543c82dc4405953962840c57eb6f503eeed442d69da8628405a)) else (if r<86 then (if r<85 then 0x7efdf3e4f6ed24b76addaa1040da4891224889122589122448881224 else 0x162858a142d3c43c7c50a168400a6a6e0501682da440ec000a084020) else (if r<87 then 0x5ed92991701f244179504a3048a568b4cd01541f24a941828a104834 else 0x4a6d7b416d5fa45efc000a30400a3629b2d146dfa41cb4500a10400a))) else (if r<92 then (if r<90 then (if r<89 then 0x204890020130002000808480001342c5b4802935872eca94a2840c6 else 0xa3428d0a22e35063468b0a0861518102040428504042850a14301021) else (if r<91 then 0x1e01734002a3599cec014a2840952010830282a35872a0a006084014 else 0x7ae6cb0727a359b25a73962840b93ca4050007e3582d19da8a28403b)) else (if r<94 then (if r<93 then 0x4c993264c9e3268d1a3468c813267b62c3cb111359b362cd8a100058 else 0x346db3480293587200014a2840c0162858a142d3c43c7c50a168400a) else (if r<95 then 0x5eda0186c2d358b201710a30088b6920c50682933c6141a30a100834 else 0x16697b4342d33d7a78790a30009a342db48362935872a4004a10008b))))) else (if r<112 then (if r<104 then (if r<100 then (if r<98 then (if r<97 then 0x68408102040080204489060c88116920c3068d1a08a952a2863048b4 else 0x6141830a14285060c18306141831a900c4081060c08086020a101941) else (if r<99 then 0xa9246b068c180854e980461008d4a92060460a020070a02306080828 else 0xa920c30615183460195386100854a924c30a141a240d51d2860848d4)) else (if r<102 then (if r<101 then 0x6920cd04cf9a0860d1804a1040b468b0c2478904346890400a100008 else 0x6920c50682933c6141a30a10083468b4cd01541f24a941828a104834) else (if r<103 then 0x68d8c193064c98306068c60608186b24cb0a14282460c18046100830 else 0x6951a3568d1a34a952a546151a34a921b4990b642c91264c8a100848))) else (if r<108 then (if r<106 then (if r<105 then 0x22d88902244080204489060c881194d981816944a4572d504a3048b6 else 0xa2c1830a3468d160c183060c5851815a09881060c042850206301941) else (if r<107 then 0x975950d5ca86a0557e58460808aa955820c201000070a02106080804 else 0x9559598b2804a49619538608482b97583180178ca00cc2fa860848cb)) else (if r<110 then (if r<109 then 0x5cd84994cf8c891264680a3040895cd9218b0904c04881000a300024 else 0x5eda0186c2d358b201710a30088b5ed92991701f244179504a3048a5) else (if r<111 then 0x955981880944a4561950461048b068d8c193064c98306068c6060818 else 0x96de5345ebd72e952e5caa3008ca6edab366cd9b36ad5ab566159b36)))) else (if r<120 then (if r<116 then (if r<114 then (if r<113 then 0x2045b100200080204489061488113541b481628da456a428463048d6 else 0x62c5850a14285062c58b1a0c58313706b4081060c082860a06302941) else (if r<115 then 0x1e16b490029f24577880463048851c12b48080002070a42106280804 else 0x1e42b487238840ac195b8630482b1ca6b4952b64a00d26f2962848a9)) else (if r<118 then (if r<117 then 0x3699b484cfe8082125f00a10409b3491b2cb0904408081220a100024 else 0x342db48362935872a4004a10008b3629b2d146dfa41cb4500a10400a) else (if r<119 then 0x6edab366cd9b36ad5ab566159b36a921b4990b642c91264c8a100848 else 0x3669bd4346cd9a1e3878e626c81a3541b48162932420a428463048d0))) else (if r<124 then (if r<122 then (if r<121 then 0x20408b402000802044890a2c8811606a5343429aa4955550463048b5 else 0x62c68b0a3468d162c58b160c68b1806e05481060c042850206301941) else (if r<123 then 0xa3e5d41e01d2056e980462808aa203a5542000a3870a42106280804 else 0x563e5547abe74094195b8628484a603a5d43cfd8440cc1d2962848d5)) else (if r<126 then (if r<125 then 0xa06d7344cfda899cc1d14a3040b580697347a904c08111038a300024 else 0x16697b4342d33d7a78790a30009a4a6d7b416d5fa45efc000a30400a) else (if r<127 then 0x96de5345ebd72e952e5caa3008ca6951a3568d1a34a952a546151a34 else 0x606e5b4169684056c029063008303669bd4346cd9a1e3878e626c81a)))))))) >>> (7*(k%32))) % 128
private def word (k : Nat) : Nat :=
  let r := k/4
  (((if r<12 then (if r<6 then (if r<3 then (if r<1 then 0xcdef89ab45670123dcfe98ba54761032efcdab8967452301fedcba9876543210 else (if r<2 then 0x89abcdef0123456798badcfe10325476ab89efcd23016745ba98fedc32107654 else 0x45670123cdef89ab54761032dcfe98ba67452301efcdab8976543210fedcba98)) else (if r<4 then 0x123456789abcdef1032547698badcfe23016745ab89efcd32107654ba98fedc else (if r<5 then 0x98abdcef5467102389bacdfe45760132ba89fecd76453201ab98efdc67542310 else 0xdcef98ab10235467cdfe89ba01324576fecdba8932017645efdcab9823106754))) else (if r<9 then (if r<7 then 0x10235467dcef98ab01324576cdfe89ba32017645fecdba8923106754efdcab98 else (if r<8 then 0x5467102398abdcef4576013289bacdfe76453201ba89fecd67542310ab98efdc else 0xcedf46578a9b0213dfce57469b8a1302ecfd6475a8b92031fdec7564b9a83120)) else (if r<10 then 0x8a9b0213cedf46579b8a1302dfce5746a8b92031ecfd6475b9a83120fdec7564 else (if r<11 then 0x4657cedf02138a9b5746dfce13029b8a6475ecfd2031a8b97564fdec3120b9a8 else 0x2138a9b4657cedf13029b8a5746dfce2031a8b96475ecfd3120b9a87564fdec)))) else (if r<18 then (if r<15 then (if r<13 then 0x6457ecdfa89b20137546fdceb98a31024675cefd8ab902315764dfec9ba81320 else (if r<14 then 0x2013a89becdf64573102b98afdce754602318ab9cefd467513209ba8dfec5764 else 0xecdf64572013a89bfdce75463102b98acefd467502318ab9dfec576413209ba8)) else (if r<16 then 0xa89b20136457ecdfb98a31027546fdce8ab902314675cefd9ba813205764dfec else (if r<17 then 0x9a8b5647decf12038b9a4756cfde0312b8a97465fced3021a9b86574edfc2130 else 0xdecf12039a8b5647cfde03128b9a4756fced3021b8a97465edfc2130a9b86574))) else (if r<21 then (if r<19 then 0x1203decf56479a8b0312cfde47568b9a3021fced7465b8a92130edfc6574a9b8 else (if r<20 then 0x56479a8b1203decf47568b9a0312cfde7465b8a93021fced6574a9b82130edfc else 0x6547a98bedcf21037456b89afcde301247658ba9cfed032156749ab8defc1230)) else (if r<22 then 0x2103edcfa98b65473012fcdeb89a74560321cfed8ba947651230defc9ab85674 else (if r<23 then 0xedcf21036547a98bfcde30127456b89acfed032147658ba9defc123056749ab8 else 0xa98b65472103edcfb89a74563012fcde8ba947650321cfed9ab856741230defc)))))) >>> (64*(k%4))) % 18446744073709551616
private def patterns : List Nat := [0x4,0x1111,0x10111,0x1000111,0x10000111,0x211,0x110011,0x1010011,0x100010011,0x1000010011,0x10000010011,0x100000010011,0x20011,0x11000011,0x101000011,0x1001000011,0x10001000011,0x100001000011,0x2000011,0x1100000011,0x100100000011,0x1000100000011,0x10000100000011,0x100000100000011,0x1000000100000011,0x200000011,0x110000000011,0x100010000000011,0x1000010000000011,0x20000000011,0x10021,0x100021,0x1000021,0x100000021,0x1000000021,0x10000000021,0x100000000021,0x31,0x1000100010001,0x10000100010001,0x200010001,0x10001000010001,0x100001000010001,0x2000010001,0x100010000010001,0x1000010000010001,0x20000010001,0x1000020001,0x10000020001,0x100000020001,0x30001,0x1000010000100001,0x20000100001,0x100100000100001,0x200000100001,0x100000200001,0x300001,0x10100001000001,0x200001000001,0x3000001,0x22,0x20002,0x200002,0x2000002]
private def words : List Nat := [0xfedcba9876543210,0xefcdab8967452301,0xdcfe98ba54761032,0xcdef89ab45670123,0xba98fedc32107654,0xab89efcd23016745,0x98badcfe10325476,0x89abcdef01234567,0x76543210fedcba98,0x67452301efcdab89,0x54761032dcfe98ba,0x45670123cdef89ab,0x32107654ba98fedc,0x23016745ab89efcd,0x1032547698badcfe,0x123456789abcdef,0xab98efdc67542310,0xba89fecd76453201,0x89bacdfe45760132,0x98abdcef54671023,0xefdcab9823106754,0xfecdba8932017645,0xcdfe89ba01324576,0xdcef98ab10235467,0x23106754efdcab98,0x32017645fecdba89,0x1324576cdfe89ba,0x10235467dcef98ab,0x67542310ab98efdc,0x76453201ba89fecd,0x4576013289bacdfe,0x5467102398abdcef,0xfdec7564b9a83120,0xecfd6475a8b92031,0xdfce57469b8a1302,0xcedf46578a9b0213,0xb9a83120fdec7564,0xa8b92031ecfd6475,0x9b8a1302dfce5746,0x8a9b0213cedf4657,0x7564fdec3120b9a8,0x6475ecfd2031a8b9,0x5746dfce13029b8a,0x4657cedf02138a9b,0x3120b9a87564fdec,0x2031a8b96475ecfd,0x13029b8a5746dfce,0x2138a9b4657cedf,0x5764dfec9ba81320,0x4675cefd8ab90231,0x7546fdceb98a3102,0x6457ecdfa89b2013,0x13209ba8dfec5764,0x2318ab9cefd4675,0x3102b98afdce7546,0x2013a89becdf6457,0xdfec576413209ba8,0xcefd467502318ab9,0xfdce75463102b98a,0xecdf64572013a89b,0x9ba813205764dfec,0x8ab902314675cefd,0xb98a31027546fdce,0xa89b20136457ecdf,0xa9b86574edfc2130,0xb8a97465fced3021,0x8b9a4756cfde0312,0x9a8b5647decf1203,0xedfc2130a9b86574,0xfced3021b8a97465,0xcfde03128b9a4756,0xdecf12039a8b5647,0x2130edfc6574a9b8,0x3021fced7465b8a9,0x312cfde47568b9a,0x1203decf56479a8b,0x6574a9b82130edfc,0x7465b8a93021fced,0x47568b9a0312cfde,0x56479a8b1203decf,0x56749ab8defc1230,0x47658ba9cfed0321,0x7456b89afcde3012,0x6547a98bedcf2103,0x1230defc9ab85674,0x321cfed8ba94765,0x3012fcdeb89a7456,0x2103edcfa98b6547,0xdefc123056749ab8,0xcfed032147658ba9,0xfcde30127456b89a,0xedcf21036547a98b,0x9ab856741230defc,0x8ba947650321cfed,0xb89a74563012fcde,0xa98b65472103edcf]
private def xx (a b : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val)%16,Nat.mod_lt _ (by decide)⟩
private theorem xxself : ∀ a : Fin 16, xx a a=0 := by decide +kernel
private def action (w : Nat) (i : Fin 16) : Nat := (w >>> (4*i.val))%16
private def shape (w : Nat) (a b c d : Fin 16) : Nat :=
  16^action w a + 16^action w b + 16^action w c + 16^action w d
private def chosen (b c d : Fin 16) : Nat := word (pick (b.val+16*c.val+256*d.val))
private def ok (b c d : Fin 16) : Prop :=
  chosen b c d ∈ words ∧ shape (chosen b c d) 0 b c d ∈ patterns
private instance (b c d : Fin 16) : Decidable (ok b c d) := by unfold ok; infer_instance
private theorem checked0 : ∀ c d : Fin 16, ok 0 c d := by decide +kernel
private theorem checked1 : ∀ c d : Fin 16, ok 1 c d := by decide +kernel
private theorem checked2 : ∀ c d : Fin 16, ok 2 c d := by decide +kernel
private theorem checked3 : ∀ c d : Fin 16, ok 3 c d := by decide +kernel
private theorem checked4 : ∀ c d : Fin 16, ok 4 c d := by decide +kernel
private theorem checked5 : ∀ c d : Fin 16, ok 5 c d := by decide +kernel
private theorem checked6 : ∀ c d : Fin 16, ok 6 c d := by decide +kernel
private theorem checked7 : ∀ c d : Fin 16, ok 7 c d := by decide +kernel
private theorem checked8 : ∀ c d : Fin 16, ok 8 c d := by decide +kernel
private theorem checked9 : ∀ c d : Fin 16, ok 9 c d := by decide +kernel
private theorem checked10 : ∀ c d : Fin 16, ok 10 c d := by decide +kernel
private theorem checked11 : ∀ c d : Fin 16, ok 11 c d := by decide +kernel
private theorem checked12 : ∀ c d : Fin 16, ok 12 c d := by decide +kernel
private theorem checked13 : ∀ c d : Fin 16, ok 13 c d := by decide +kernel
private theorem checked14 : ∀ c d : Fin 16, ok 14 c d := by decide +kernel
private theorem checked15 : ∀ c d : Fin 16, ok 15 c d := by decide +kernel
private theorem checked (b c d : Fin 16) : ok b c d := by
  fin_cases b
  exact checked0 c d
  exact checked1 c d
  exact checked2 c d
  exact checked3 c d
  exact checked4 c d
  exact checked5 c d
  exact checked6 c d
  exact checked7 c d
  exact checked8 c d
  exact checked9 c d
  exact checked10 c d
  exact checked11 c d
  exact checked12 c d
  exact checked13 c d
  exact checked14 c d
  exact checked15 c d
theorem classified (w : Fin 16 → Nat) (lo : ∀ i, 5 ≤ w i) (tot : ∑ i, w i = 84) :
    ∃ a b c d : Fin 16, (∀ i, w i = 5 + ([a,b,c,d].count i)) ∧
      ∃ perm ∈ ([0xfedcba9876543210,0xefcdab8967452301,0xdcfe98ba54761032,0xcdef89ab45670123,0xba98fedc32107654,0xab89efcd23016745,0x98badcfe10325476,0x89abcdef01234567,0x76543210fedcba98,0x67452301efcdab89,0x54761032dcfe98ba,0x45670123cdef89ab,0x32107654ba98fedc,0x23016745ab89efcd,0x1032547698badcfe,0x123456789abcdef,0xab98efdc67542310,0xba89fecd76453201,0x89bacdfe45760132,0x98abdcef54671023,0xefdcab9823106754,0xfecdba8932017645,0xcdfe89ba01324576,0xdcef98ab10235467,0x23106754efdcab98,0x32017645fecdba89,0x1324576cdfe89ba,0x10235467dcef98ab,0x67542310ab98efdc,0x76453201ba89fecd,0x4576013289bacdfe,0x5467102398abdcef,0xfdec7564b9a83120,0xecfd6475a8b92031,0xdfce57469b8a1302,0xcedf46578a9b0213,0xb9a83120fdec7564,0xa8b92031ecfd6475,0x9b8a1302dfce5746,0x8a9b0213cedf4657,0x7564fdec3120b9a8,0x6475ecfd2031a8b9,0x5746dfce13029b8a,0x4657cedf02138a9b,0x3120b9a87564fdec,0x2031a8b96475ecfd,0x13029b8a5746dfce,0x2138a9b4657cedf,0x5764dfec9ba81320,0x4675cefd8ab90231,0x7546fdceb98a3102,0x6457ecdfa89b2013,0x13209ba8dfec5764,0x2318ab9cefd4675,0x3102b98afdce7546,0x2013a89becdf6457,0xdfec576413209ba8,0xcefd467502318ab9,0xfdce75463102b98a,0xecdf64572013a89b,0x9ba813205764dfec,0x8ab902314675cefd,0xb98a31027546fdce,0xa89b20136457ecdf,0xa9b86574edfc2130,0xb8a97465fced3021,0x8b9a4756cfde0312,0x9a8b5647decf1203,0xedfc2130a9b86574,0xfced3021b8a97465,0xcfde03128b9a4756,0xdecf12039a8b5647,0x2130edfc6574a9b8,0x3021fced7465b8a9,0x312cfde47568b9a,0x1203decf56479a8b,0x6574a9b82130edfc,0x7465b8a93021fced,0x47568b9a0312cfde,0x56479a8b1203decf,0x56749ab8defc1230,0x47658ba9cfed0321,0x7456b89afcde3012,0x6547a98bedcf2103,0x1230defc9ab85674,0x321cfed8ba94765,0x3012fcdeb89a7456,0x2103edcfa98b6547,0xdefc123056749ab8,0xcfed032147658ba9,0xfcde30127456b89a,0xedcf21036547a98b,0x9ab856741230defc,0x8ba947650321cfed,0xb89a74563012fcde,0xa98b65472103edcf] : List Nat),
        (16^((perm >>> (4*((a.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((b.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((c.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((d.val ^^^ a.val)%16)))%16)) ∈ ([0x4,0x1111,0x10111,0x1000111,0x10000111,0x211,0x110011,0x1010011,0x100010011,0x1000010011,0x10000010011,0x100000010011,0x20011,0x11000011,0x101000011,0x1001000011,0x10001000011,0x100001000011,0x2000011,0x1100000011,0x100100000011,0x1000100000011,0x10000100000011,0x100000100000011,0x1000000100000011,0x200000011,0x110000000011,0x100010000000011,0x1000010000000011,0x20000000011,0x10021,0x100021,0x1000021,0x100000021,0x1000000021,0x10000000021,0x100000000021,0x31,0x1000100010001,0x10000100010001,0x200010001,0x10001000010001,0x100001000010001,0x2000010001,0x100010000010001,0x1000010000010001,0x20000010001,0x1000020001,0x10000020001,0x100000020001,0x30001,0x1000010000100001,0x20000100001,0x100100000100001,0x200000100001,0x100000200001,0x300001,0x10100001000001,0x200001000001,0x3000001,0x22,0x20002,0x200002,0x2000002] : List Nat) := by
  obtain ⟨a,b,c,d,h⟩ := fourSurplus w lo tot
  let b' := xx b a
  let c' := xx c a
  let d' := xx d a
  obtain ⟨hw,hs⟩ := checked b' c' d'
  refine ⟨a,b,c,d,h,chosen b' c' d',hw,?_⟩
  change shape (chosen b' c' d') (xx a a) b' c' d' ∈ patterns
  rw [xxself]; exact hs
end XorPanelClasses
namespace XorPanelClasses
open Sudoku81
private def keyOf (i : Fin 16) : Pair :=
  (⟨i.val/4,by have := i.isLt; omega⟩,⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
private def panelEquiv : Fin 16 ≃ Pair where
  toFun := keyOf
  invFun := fun p => ⟨4*p.1.val+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel
private def qfun (w : Nat) (i : Fin 16) := (w >>> (4*i.val))%16
private def rowPerm (w : Nat) (a : Q) : Q := ⟨((w >>> (16*a.val))%16)/4%4,Nat.mod_lt _ (by decide)⟩
private def colPerm (w : Nat) (b : Q) : Q := ⟨(w >>> (4*b.val))%4,Nat.mod_lt _ (by decide)⟩
private def digitPerm (w : Nat) (a : Q) := xor4 (rowPerm w a) (colPerm w 0)
private def good (w : Nat) : Prop :=
  Function.Bijective (rowPerm w) ∧ Function.Bijective (colPerm w) ∧ Function.Bijective (digitPerm w) ∧
  (∀ i : Fin 16, qfun w i=4*(rowPerm w (keyOf i).1).val+(colPerm w (keyOf i).2).val) ∧
  (∀ a b : Q, digitPerm w (xor4 a b) = xor4 (rowPerm w a) (colPerm w b))
private instance (w : Nat) : Decidable (good w) := by
  unfold good Function.Bijective Function.Injective Function.Surjective; infer_instance
private theorem allGood (w : Nat) (hw : w∈words) : good w := by
  have ver : words.all (fun z => decide (good z))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ver _ hw)

theorem board_classification (s : Finset Cell) (unique : Determines grid s)
    (size : s.card=84) (dir : Bool) :
    let w := fun i : Fin 16 => (selected s dir (keyOf i)).card
    ∃ a b c d : Fin 16, (∀ i, w i = 5 + ([a,b,c,d].count i)) ∧
      ∃ perm ∈ ([0xfedcba9876543210,0xefcdab8967452301,0xdcfe98ba54761032,0xcdef89ab45670123,0xba98fedc32107654,0xab89efcd23016745,0x98badcfe10325476,0x89abcdef01234567,0x76543210fedcba98,0x67452301efcdab89,0x54761032dcfe98ba,0x45670123cdef89ab,0x32107654ba98fedc,0x23016745ab89efcd,0x1032547698badcfe,0x123456789abcdef,0xab98efdc67542310,0xba89fecd76453201,0x89bacdfe45760132,0x98abdcef54671023,0xefdcab9823106754,0xfecdba8932017645,0xcdfe89ba01324576,0xdcef98ab10235467,0x23106754efdcab98,0x32017645fecdba89,0x1324576cdfe89ba,0x10235467dcef98ab,0x67542310ab98efdc,0x76453201ba89fecd,0x4576013289bacdfe,0x5467102398abdcef,0xfdec7564b9a83120,0xecfd6475a8b92031,0xdfce57469b8a1302,0xcedf46578a9b0213,0xb9a83120fdec7564,0xa8b92031ecfd6475,0x9b8a1302dfce5746,0x8a9b0213cedf4657,0x7564fdec3120b9a8,0x6475ecfd2031a8b9,0x5746dfce13029b8a,0x4657cedf02138a9b,0x3120b9a87564fdec,0x2031a8b96475ecfd,0x13029b8a5746dfce,0x2138a9b4657cedf,0x5764dfec9ba81320,0x4675cefd8ab90231,0x7546fdceb98a3102,0x6457ecdfa89b2013,0x13209ba8dfec5764,0x2318ab9cefd4675,0x3102b98afdce7546,0x2013a89becdf6457,0xdfec576413209ba8,0xcefd467502318ab9,0xfdce75463102b98a,0xecdf64572013a89b,0x9ba813205764dfec,0x8ab902314675cefd,0xb98a31027546fdce,0xa89b20136457ecdf,0xa9b86574edfc2130,0xb8a97465fced3021,0x8b9a4756cfde0312,0x9a8b5647decf1203,0xedfc2130a9b86574,0xfced3021b8a97465,0xcfde03128b9a4756,0xdecf12039a8b5647,0x2130edfc6574a9b8,0x3021fced7465b8a9,0x312cfde47568b9a,0x1203decf56479a8b,0x6574a9b82130edfc,0x7465b8a93021fced,0x47568b9a0312cfde,0x56479a8b1203decf,0x56749ab8defc1230,0x47658ba9cfed0321,0x7456b89afcde3012,0x6547a98bedcf2103,0x1230defc9ab85674,0x321cfed8ba94765,0x3012fcdeb89a7456,0x2103edcfa98b6547,0xdefc123056749ab8,0xcfed032147658ba9,0xfcde30127456b89a,0xedcf21036547a98b,0x9ab856741230defc,0x8ba947650321cfed,0xb89a74563012fcde,0xa98b65472103edcf] : List Nat),
        (16^((perm >>> (4*((a.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((b.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((c.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((d.val ^^^ a.val)%16)))%16)) ∈ ([0x4,0x1111,0x10111,0x1000111,0x10000111,0x211,0x110011,0x1010011,0x100010011,0x1000010011,0x10000010011,0x100000010011,0x20011,0x11000011,0x101000011,0x1001000011,0x10001000011,0x100001000011,0x2000011,0x1100000011,0x100100000011,0x1000100000011,0x10000100000011,0x100000100000011,0x1000000100000011,0x200000011,0x110000000011,0x100010000000011,0x1000010000000011,0x20000000011,0x10021,0x100021,0x1000021,0x100000021,0x1000000021,0x10000000021,0x100000000021,0x31,0x1000100010001,0x10000100010001,0x200010001,0x10001000010001,0x100001000010001,0x2000010001,0x100010000010001,0x1000010000010001,0x20000010001,0x1000020001,0x10000020001,0x100000020001,0x30001,0x1000010000100001,0x20000100001,0x100100000100001,0x200000100001,0x100000200001,0x300001,0x10100001000001,0x200001000001,0x3000001,0x22,0x20002,0x200002,0x2000002] : List Nat) := by
  let w := fun i : Fin 16 => (selected s dir (keyOf i)).card
  have total : ∑ i, w i = 84 := by
    change (∑ i : Fin 16, (selected s dir (panelEquiv i)).card)=84
    rw [Equiv.sum_comp panelEquiv (fun k => (selected s dir k).card),sum_selected,size]
  exact classified w (fun i => panel_lower unique dir _) total
theorem all_classification_words_preserve_xor (word : Nat) (hw : word ∈ words) :
    Function.Bijective (rowPerm word) ∧ Function.Bijective (colPerm word) ∧ Function.Bijective (digitPerm word) ∧
    (∀ i : Fin 16, qfun word i=4*(rowPerm word (keyOf i).1).val+(colPerm word (keyOf i).2).val) ∧
    (∀ a b : Q, digitPerm word (xor4 a b)=xor4 (rowPerm word a) (colPerm word b)) := allGood word hw
end XorPanelClasses
#print axioms XorPanelClasses.board_classification
#print axioms XorPanelClasses.all_classification_words_preserve_xor

theorem solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card=84 →
      (∀ g, valid g → (∀ p∈s, g p=grid p) → g=grid) →
      ∀ dir : Bool,
        let w := fun i : Fin 16 =>
          let a : Fin 4 := ⟨i.val/4,by have := i.isLt; omega⟩
          let d : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
          (Finset.univ.filter (fun t : Fin 4 × Fin 4 =>
            (if dir then (a,t.1,t.2,d) else (t.1,a,d,t.2)) ∈ s)).card
    ∃ a b c d : Fin 16, (∀ i, w i = 5 + ([a,b,c,d].count i)) ∧
      ∃ perm ∈ ([0xfedcba9876543210,0xefcdab8967452301,0xdcfe98ba54761032,0xcdef89ab45670123,0xba98fedc32107654,0xab89efcd23016745,0x98badcfe10325476,0x89abcdef01234567,0x76543210fedcba98,0x67452301efcdab89,0x54761032dcfe98ba,0x45670123cdef89ab,0x32107654ba98fedc,0x23016745ab89efcd,0x1032547698badcfe,0x123456789abcdef,0xab98efdc67542310,0xba89fecd76453201,0x89bacdfe45760132,0x98abdcef54671023,0xefdcab9823106754,0xfecdba8932017645,0xcdfe89ba01324576,0xdcef98ab10235467,0x23106754efdcab98,0x32017645fecdba89,0x1324576cdfe89ba,0x10235467dcef98ab,0x67542310ab98efdc,0x76453201ba89fecd,0x4576013289bacdfe,0x5467102398abdcef,0xfdec7564b9a83120,0xecfd6475a8b92031,0xdfce57469b8a1302,0xcedf46578a9b0213,0xb9a83120fdec7564,0xa8b92031ecfd6475,0x9b8a1302dfce5746,0x8a9b0213cedf4657,0x7564fdec3120b9a8,0x6475ecfd2031a8b9,0x5746dfce13029b8a,0x4657cedf02138a9b,0x3120b9a87564fdec,0x2031a8b96475ecfd,0x13029b8a5746dfce,0x2138a9b4657cedf,0x5764dfec9ba81320,0x4675cefd8ab90231,0x7546fdceb98a3102,0x6457ecdfa89b2013,0x13209ba8dfec5764,0x2318ab9cefd4675,0x3102b98afdce7546,0x2013a89becdf6457,0xdfec576413209ba8,0xcefd467502318ab9,0xfdce75463102b98a,0xecdf64572013a89b,0x9ba813205764dfec,0x8ab902314675cefd,0xb98a31027546fdce,0xa89b20136457ecdf,0xa9b86574edfc2130,0xb8a97465fced3021,0x8b9a4756cfde0312,0x9a8b5647decf1203,0xedfc2130a9b86574,0xfced3021b8a97465,0xcfde03128b9a4756,0xdecf12039a8b5647,0x2130edfc6574a9b8,0x3021fced7465b8a9,0x312cfde47568b9a,0x1203decf56479a8b,0x6574a9b82130edfc,0x7465b8a93021fced,0x47568b9a0312cfde,0x56479a8b1203decf,0x56749ab8defc1230,0x47658ba9cfed0321,0x7456b89afcde3012,0x6547a98bedcf2103,0x1230defc9ab85674,0x321cfed8ba94765,0x3012fcdeb89a7456,0x2103edcfa98b6547,0xdefc123056749ab8,0xcfed032147658ba9,0xfcde30127456b89a,0xedcf21036547a98b,0x9ab856741230defc,0x8ba947650321cfed,0xb89a74563012fcde,0xa98b65472103edcf] : List Nat),
        (16^((perm >>> (4*((a.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((b.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((c.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((d.val ^^^ a.val)%16)))%16)) ∈ ([0x4,0x1111,0x10111,0x1000111,0x10000111,0x211,0x110011,0x1010011,0x100010011,0x1000010011,0x10000010011,0x100000010011,0x20011,0x11000011,0x101000011,0x1001000011,0x10001000011,0x100001000011,0x2000011,0x1100000011,0x100100000011,0x1000100000011,0x10000100000011,0x100000100000011,0x1000000100000011,0x200000011,0x110000000011,0x100010000000011,0x1000010000000011,0x20000000011,0x10021,0x100021,0x1000021,0x100000021,0x1000000021,0x10000000021,0x100000000021,0x31,0x1000100010001,0x10000100010001,0x200010001,0x10001000010001,0x100001000010001,0x2000010001,0x100010000010001,0x1000010000010001,0x20000010001,0x1000020001,0x10000020001,0x100000020001,0x30001,0x1000010000100001,0x20000100001,0x100100000100001,0x200000100001,0x100000200001,0x300001,0x10100001000001,0x200001000001,0x3000001,0x22,0x20002,0x200002,0x2000002] : List Nat) := by
  dsimp only
  intro s size uniq dir
  exact XorPanelClasses.board_classification s uniq size dir
#print axioms solution
