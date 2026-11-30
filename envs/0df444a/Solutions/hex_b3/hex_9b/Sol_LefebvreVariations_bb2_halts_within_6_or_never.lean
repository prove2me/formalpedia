-- Prove2me | solution 1 for LefebvreVariations.bb2_halts_within_6_or_never
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:20:08.532719+00:00
-- url     : https://prove2.me/submissions/cce04e10-f35e-4694-90ee-7158291697c3

import Mathlib

namespace BB2

abbrev Ent := Bool × Bool × Option (Fin 2)

/-- Abstract configuration: state, head cell, cells h-1 and h+1 (none = unknown),
and whether every cell left of h-1 (resp. right of h+1) is blank. -/
structure AC where
  q : Fin 2
  b : Bool
  l : Option Bool
  r : Option Bool
  dl : Bool
  dr : Bool

def cellOk : Option Bool → Bool → Prop
  | none, _ => True
  | some v, x => x = v

def Gam (a : AC) (s : Option (Fin 2)) (tape : ℤ → Bool) (h : ℤ) : Prop :=
  s = some a.q ∧ tape h = a.b ∧ cellOk a.l (tape (h - 1)) ∧ cellOk a.r (tape (h + 1)) ∧
    (a.dl = true → ∀ z, z < h - 1 → tape z = false) ∧
    (a.dr = true → ∀ z, h + 1 < z → tape z = false)

def heads : Option Bool → List Bool
  | none => [false, true]
  | some v => [v]

def isF : Option Bool → Bool
  | some false => true
  | _ => false

def moveList (a : AC) (w m : Bool) (q' : Fin 2) : List AC :=
  if m then (heads a.r).map fun hb =>
      ⟨q', hb, some w, if a.dr then some false else none, a.dl && isF a.l, a.dr⟩
  else (heads a.l).map fun hb =>
      ⟨q', hb, if a.dl then some false else none, some w, a.dl, a.dr && isF a.r⟩

lemma mem_heads (o : Option Bool) (x : Bool) (h : cellOk o x) : x ∈ heads o := by
  cases o with
  | none => cases x <;> simp [heads]
  | some v => simp [cellOk] at h; simp [heads, h]

lemma move_sound (a : AC) (w m : Bool) (q' : Fin 2) (tape : ℤ → Bool) (h : ℤ)
    (hl : cellOk a.l (tape (h - 1))) (hr : cellOk a.r (tape (h + 1)))
    (hdl : a.dl = true → ∀ z, z < h - 1 → tape z = false)
    (hdr : a.dr = true → ∀ z, h + 1 < z → tape z = false) :
    ∃ a' ∈ moveList a w m q',
      Gam a' (some q') (Function.update tape h w) (if m then h + 1 else h - 1) := by
  cases m
  · refine ⟨⟨q', tape (h - 1), if a.dl then some false else none, some w, a.dl,
      a.dr && isF a.r⟩, ?_, ?_⟩
    · simp only [moveList, Bool.false_eq_true, if_false, List.mem_map]
      exact ⟨_, mem_heads _ _ hl, rfl⟩
    · simp only [Gam, Bool.false_eq_true, if_false]
      refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
      · cases hd : a.dl
        · trivial
        · simp only [if_true, cellOk]
          rw [Function.update_of_ne (by omega)]; exact hdl hd _ (by omega)
      · simp only [cellOk]; rw [show h - 1 + 1 = h by ring, Function.update_self]
      · intro hd z hz
        rw [Function.update_of_ne (by omega)]; exact hdl hd _ (by omega)
      · intro hd z hz
        simp only [Bool.and_eq_true] at hd
        rw [Function.update_of_ne (by omega)]
        rcases lt_or_eq_of_le (show h + 1 ≤ z by omega) with h1 | h1
        · exact hdr hd.1 _ h1
        · subst h1
          have := hd.2
          cases hr' : a.r with
          | none => simp [hr', isF] at this
          | some v =>
            cases v
            · rw [hr'] at hr; exact hr
            · simp [hr', isF] at this
  · refine ⟨⟨q', tape (h + 1), some w, if a.dr then some false else none,
      a.dl && isF a.l, a.dr⟩, ?_, ?_⟩
    · simp only [moveList, if_true, List.mem_map]
      exact ⟨_, mem_heads _ _ hr, rfl⟩
    · simp only [Gam, if_true]
      refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
      · simp only [cellOk]; rw [show h + 1 - 1 = h by ring, Function.update_self]
      · cases hd : a.dr
        · trivial
        · simp only [if_true, cellOk]
          rw [Function.update_of_ne (by omega)]; exact hdr hd _ (by omega)
      · intro hd z hz
        simp only [Bool.and_eq_true] at hd
        rw [Function.update_of_ne (by omega)]
        rcases lt_or_eq_of_le (show z ≤ h - 1 by omega) with h1 | h1
        · exact hdl hd.1 _ h1
        · subst h1
          have := hd.2
          cases hl' : a.l with
          | none => simp [hl', isF] at this
          | some v =>
            cases v
            · rw [hl'] at hl; exact hl
            · simp [hl', isF] at this
      · intro hd z hz
        rw [Function.update_of_ne (by omega)]; exact hdr hd _ (by omega)

def init : AC := ⟨0, false, some false, some false, true, true⟩

def oc : Option Bool → ℕ
  | some false => 0
  | some true => 1
  | none => 2

def od (n : ℕ) : Option Bool := if n = 0 then some false else if n = 1 then some true else none

def enc (a : AC) : ℕ :=
  a.q.val + 2 * (a.b.toNat + 2 * (oc a.l + 3 * (oc a.r + 3 * (a.dl.toNat + 2 * a.dr.toNat))))

def dec (c : ℕ) : AC :=
  ⟨⟨c % 2, Nat.mod_lt _ (by decide)⟩, c / 2 % 2 == 1, od (c / 4 % 3), od (c / 12 % 3),
    c / 36 % 2 == 1, c / 72 % 2 == 1⟩

def decE (c : ℕ) : Ent :=
  (c % 2 == 1, c / 2 % 2 == 1, if c / 4 = 0 then none else if c / 4 = 1 then some 0 else some 1)

def idx (q : Fin 2) (b : Bool) : ℕ := 2 * q.val + b.toNat

def encE (e : Ent) : ℕ :=
  e.1.toNat + 2 * e.2.1.toNat + 4 * (match e.2.2 with | none => 0 | some q => q.val + 1)

lemma encE_lt (e : Ent) : encE e < 12 := by
  obtain ⟨w, m, _ | q⟩ := e
  · cases w <;> cases m <;> decide
  · fin_cases q <;> cases w <;> cases m <;> decide

lemma decE_encE (e : Ent) : decE (encE e) = e := by
  obtain ⟨w, m, _ | q⟩ := e
  · cases w <;> cases m <;> rfl
  · fin_cases q <;> cases w <;> cases m <;> rfl

lemma idx_inj {q q' : Fin 2} {b b' : Bool} (h : idx q b = idx q' b') : q = q' ∧ b = b' := by
  revert h; revert q q' b b'; decide

inductive Res where
  | undef (i : ℕ)
  | halt
  | go (L : List AC)

def stepP (P : ℕ → Option ℕ) (a : AC) : Res :=
  match P (idx a.q a.b) with
  | none => .undef (idx a.q a.b)
  | some c =>
    match decE c with
    | (_, _, none) => .halt
    | (w, m, some q') => .go (moveList a w m q')

def expand (P : ℕ → Option ℕ) : List AC → Except ℕ (List AC)
  | [] => .ok []
  | a :: L =>
    match stepP P a with
    | .undef i => .error i
    | .halt => expand P L
    | .go S =>
      match expand P L with
      | .error i => .error i
      | .ok T => .ok (S ++ T)

def levP (P : ℕ → Option ℕ) : ℕ → Except ℕ (List AC)
  | 0 => .ok [init]
  | k + 1 =>
    match levP P k with
    | .error i => .error i
    | .ok L => expand P L

def bfsP (P : ℕ → Option ℕ) : ℕ → List AC → ℕ → Except ℕ (Option ℕ)
  | 0, _, _ => .ok none
  | _ + 1, [], m => .ok (some m)
  | k + 1, a :: rest, m =>
    match stepP P a with
    | .undef i => .error i
    | .halt => .ok none
    | .go L =>
      let new := L.filter fun x => !m.testBit (enc x)
      bfsP P k (new ++ rest) (new.foldl (fun m x => m ||| (1 <<< enc x)) m)

def okCode (P : ℕ → Option ℕ) (m c : ℕ) : Bool :=
  !m.testBit c ||
    match stepP P (dec c) with
    | .go L => L.all fun a' => m.testBit (enc a')
    | _ => false

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

inductive Out where
  | yes
  | no
  | need (i : ℕ)

def checkP (P : ℕ → Option ℕ) : Out :=
  match levP P 6 with
  | .ok [] => .yes
  | .error i => .need i
  | .ok _ =>
    match bfsP P 64 [init] (1 <<< enc init) with
    | .error i => .need i
    | .ok none => .no
    | .ok (some m) => if m.testBit (enc init) && allBelow (okCode P m) 144 then .yes else .no

def upd (P : ℕ → Option ℕ) (i c : ℕ) : ℕ → Option ℕ := fun j => if j = i then some c else P j

def tree : ℕ → (ℕ → Option ℕ) → Bool
  | 0, P => match checkP P with
    | .yes => true
    | _ => false
  | f + 1, P => match checkP P with
    | .yes => true
    | .no => false
    | .need i => allBelow (fun c => tree f (upd P i c)) 12

theorem tree_ok : tree 4 (fun _ => none) = true := by decide +kernel

lemma allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ k < n, f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact allBelow_spec f n h.2 k hk
    · subst hk; exact h.1

lemma dec_enc (a : AC) : dec (enc a) = a := by
  obtain ⟨q, b, l, r, dl, dr⟩ := a
  fin_cases q <;> cases b <;> rcases l with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    cases dl <;> cases dr <;> rfl

lemma enc_lt (a : AC) : enc a < 144 := by
  obtain ⟨q, b, l, r, dl, dr⟩ := a
  fin_cases q <;> cases b <;> rcases l with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    cases dl <;> cases dr <;> decide

def Ext (δ : Fin 2 → Bool → Ent) (P : ℕ → Option ℕ) : Prop :=
  ∀ q b c, P (idx q b) = some c → δ q b = decE c

lemma stepP_go {δ : Fin 2 → Bool → Ent} {P : ℕ → Option ℕ} (hE : Ext δ P) {a : AC} {S : List AC}
    (h : stepP P a = .go S) : ∃ w m q', δ a.q a.b = (w, m, some q') ∧ S = moveList a w m q' := by
  unfold stepP at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · cases h
    · rename_i w m q' he
      cases h
      exact ⟨w, m, q', by rw [hE _ _ _ hc, he], rfl⟩

lemma stepP_halt {δ : Fin 2 → Bool → Ent} {P : ℕ → Option ℕ} (hE : Ext δ P) {a : AC}
    (h : stepP P a = .halt) : (δ a.q a.b).2.2 = none := by
  unfold stepP at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i x y he
      rw [hE _ _ _ hc, he]
    · cases h

section Run

variable (δ : Fin 2 → Bool → Ent) (st : ℕ → Option (Fin 2)) (tp : ℕ → ℤ → Bool) (hd : ℕ → ℤ)
  (step : ∀ t q, st t = some q →
      st (t + 1) = (δ q (tp t (hd t))).2.2 ∧
      tp (t + 1) = Function.update (tp t) (hd t) (δ q (tp t (hd t))).1 ∧
      hd (t + 1) = if (δ q (tp t (hd t))).2.1 then hd t + 1 else hd t - 1)
include step

lemma one_go {P : ℕ → Option ℕ} (hE : Ext δ P) {a : AC} {S : List AC} (hs : stepP P a = .go S)
    {t : ℕ} (hg : Gam a (st t) (tp t) (hd t)) :
    ∃ a' ∈ S, Gam a' (st (t + 1)) (tp (t + 1)) (hd (t + 1)) := by
  obtain ⟨w, m, q', he, rfl⟩ := stepP_go hE hs
  obtain ⟨hq, hb, hl, hr, hdl, hdr⟩ := hg
  obtain ⟨h1, h2, h3⟩ := step t a.q hq
  rw [hb, he] at h1 h2 h3
  rw [h1, h2, h3]
  exact move_sound a w m q' (tp t) (hd t) hl hr hdl hdr

lemma one_halt {P : ℕ → Option ℕ} (hE : Ext δ P) {a : AC} (hs : stepP P a = .halt)
    {t : ℕ} (hg : Gam a (st t) (tp t) (hd t)) : st (t + 1) = none := by
  have := stepP_halt hE hs
  obtain ⟨hq, hb, -⟩ := hg
  rw [(step t a.q hq).1, hb, this]

lemma expand_sound {P : ℕ → Option ℕ} (hE : Ext δ P) (t : ℕ) :
    ∀ (L L' : List AC), expand P L = .ok L' → ∀ a ∈ L, Gam a (st t) (tp t) (hd t) →
      st (t + 1) = none ∨ ∃ a' ∈ L', Gam a' (st (t + 1)) (tp (t + 1)) (hd (t + 1))
  | [], _, _, a, ha, _ => absurd ha (List.not_mem_nil)
  | b :: L, L', h, a, ha, hg => by
    unfold expand at h
    split at h
    · cases h
    · rename_i hs
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl (one_halt δ st tp hd step hE hs hg)
      · exact expand_sound hE t L L' h a ha hg
    · rename_i S hs
      split at h
      · cases h
      · rename_i T hT
        cases h
        rcases List.mem_cons.mp ha with rfl | ha
        · obtain ⟨a', h1, h2⟩ := one_go δ st tp hd step hE hs hg
          exact Or.inr ⟨a', List.mem_append_left _ h1, h2⟩
        · rcases expand_sound hE t L T hT a ha hg with h | ⟨a', h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨a', List.mem_append_right _ h1, h2⟩

lemma levP_sound {P : ℕ → Option ℕ} (hE : Ext δ P) (st0 : st 0 = some 0)
    (tp0 : ∀ z, tp 0 z = false) (hd0 : hd 0 = 0) :
    ∀ k L, levP P k = .ok L → (∃ s ≤ k, st s = none) ∨ ∃ a ∈ L, Gam a (st k) (tp k) (hd k)
  | 0, L, h => by
    simp only [levP, Except.ok.injEq] at h
    subst h
    refine Or.inr ⟨init, List.mem_singleton_self _, ?_⟩
    simp [Gam, init, st0, hd0, tp0, cellOk]
  | k + 1, L, h => by
    unfold levP at h
    split at h
    · cases h
    · rename_i L0 h0
      rcases levP_sound hE st0 tp0 hd0 k L0 h0 with ⟨s, hs, h1⟩ | ⟨a, ha, hg⟩
      · exact Or.inl ⟨s, by omega, h1⟩
      · rcases expand_sound δ st tp hd step hE k L0 L h a ha hg with h1 | h1
        · exact Or.inl ⟨k + 1, le_rfl, h1⟩
        · exact Or.inr h1

lemma closed_sound {P : ℕ → Option ℕ} (hE : Ext δ P) (st0 : st 0 = some 0)
    (tp0 : ∀ z, tp 0 z = false) (hd0 : hd 0 = 0) (m : ℕ) (hi : m.testBit (enc init) = true)
    (hc : allBelow (okCode P m) 144 = true) :
    ∀ t, ∃ c < 144, m.testBit c = true ∧ Gam (dec c) (st t) (tp t) (hd t)
  | 0 => by
    refine ⟨enc init, enc_lt _, hi, ?_⟩
    rw [dec_enc]
    simp [Gam, init, st0, hd0, tp0, cellOk]
  | t + 1 => by
    obtain ⟨c, hc144, hm, hg⟩ := closed_sound hE st0 tp0 hd0 m hi hc t
    have hok := allBelow_spec _ _ hc c hc144
    unfold okCode at hok
    rw [hm] at hok
    simp only [Bool.not_true, Bool.false_or] at hok
    split at hok
    · rename_i S hs
      obtain ⟨a', h1, h2⟩ := one_go δ st tp hd step hE hs hg
      refine ⟨enc a', enc_lt _, ?_, by rw [dec_enc]; exact h2⟩
      exact List.all_eq_true.mp hok a' h1
    · cases hok

lemma check_sound {P : ℕ → Option ℕ} (hE : Ext δ P) (st0 : st 0 = some 0)
    (tp0 : ∀ z, tp 0 z = false) (hd0 : hd 0 = 0) (h : checkP P = .yes) :
    (∀ t, st t ≠ none) ∨ ∃ t, t ≤ 6 ∧ st t = none := by
  unfold checkP at h
  split at h
  · rename_i h6
    rcases levP_sound δ st tp hd step hE st0 tp0 hd0 6 [] h6 with ⟨s, hs, h1⟩ | ⟨a, ha, _⟩
    · exact Or.inr ⟨s, hs, h1⟩
    · cases ha
  · cases h
  · split at h
    · cases h
    · cases h
    · rename_i m _
      split at h
      · rename_i hh
        simp only [Bool.and_eq_true] at hh
        left
        intro t
        obtain ⟨c, -, -, hg, -⟩ := closed_sound δ st tp hd step hE st0 tp0 hd0 m hh.1 hh.2 t
        rw [hg]; simp
      · cases h

lemma tree_sound (st0 : st 0 = some 0) (tp0 : ∀ z, tp 0 z = false) (hd0 : hd 0 = 0) :
    ∀ f P, tree f P = true → Ext δ P → (∀ t, st t ≠ none) ∨ ∃ t, t ≤ 6 ∧ st t = none
  | 0, P, h, hE => by
    unfold tree at h
    split at h
    · rename_i hc; exact check_sound δ st tp hd step hE st0 tp0 hd0 hc
    · cases h
  | f + 1, P, h, hE => by
    unfold tree at h
    split at h
    · rename_i hc; exact check_sound δ st tp hd step hE st0 tp0 hd0 hc
    · cases h
    · rename_i i _
      by_cases hi : ∃ q b, idx q b = i
      · obtain ⟨q, b, rfl⟩ := hi
        refine tree_sound st0 tp0 hd0 f (upd P (idx q b) (encE (δ q b)))
          (allBelow_spec _ _ h _ (encE_lt _)) ?_
        intro q' b' c hc
        unfold upd at hc
        split at hc
        · rename_i hqb
          cases hc
          obtain ⟨rfl, rfl⟩ := idx_inj hqb
          exact (decE_encE _).symm
        · exact hE _ _ _ hc
      · refine tree_sound st0 tp0 hd0 f (upd P i 0) (allBelow_spec _ _ h _ (by norm_num)) ?_
        intro q' b' c hc
        unfold upd at hc
        split at hc
        · exact absurd ⟨q', b', ‹_›⟩ hi
        · exact hE _ _ _ hc

end Run

end BB2

theorem solution
    (δ : Fin 2 → Bool → Bool × Bool × Option (Fin 2))
    (st : ℕ → Option (Fin 2)) (tp : ℕ → ℤ → Bool) (hd : ℕ → ℤ)
    (st0 : st 0 = some 0) (tp0 : ∀ z, tp 0 z = false) (hd0 : hd 0 = 0)
    (step : ∀ t q, st t = some q →
      st (t + 1) = (δ q (tp t (hd t))).2.2 ∧
      tp (t + 1) = Function.update (tp t) (hd t) (δ q (tp t (hd t))).1 ∧
      hd (t + 1) = if (δ q (tp t (hd t))).2.1 then hd t + 1 else hd t - 1) :
    (∀ t, st t ≠ none) ∨ ∃ t, t ≤ 6 ∧ st t = none :=
  BB2.tree_sound δ st tp hd step st0 tp0 hd0 4 _ BB2.tree_ok (fun _ _ _ h => by cases h)
