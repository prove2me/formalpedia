-- Prove2me | solution 1 for P06ThresholdEightToFour
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T04:32:02.022677+00:00
-- url     : https://prove2.me/submissions/bce7005b-c5cd-4a9d-9d86-fbc18d3c606f

import Definitions.hex_e7.hex_93.Def_P06ThresholdEight

section
section LowerProofSupport
variable {n k q m : Nat} {α : Type}
/- source: MultilinearTail -/

namespace P06.Tail

inductive Bits : Nat → Type
  | nil : Bits 0
  | cons : {n : Nat} → Bool → Bits n → Bits (n+1)

def wt {n : Nat} : Bits n → Nat
  | .nil => 0
  | .cons b bs => wt bs + (if b then 1 else 0)

def flip {n : Nat} : Bits n → Bits n
  | .nil => .nil
  | .cons b bs => .cons (!b) (flip bs)

inductive ML : Nat → Type
  | bit : Bool → ML 0
  | node : {n : Nat} → ML n → ML n → ML (n+1)

def ev {n : Nat} : ML n → Bits n → Bool
  | .bit b, .nil => b
  | .node p q, .cons b s => if b then xor (ev p s) (ev q s) else ev p s

def coeff {n : Nat} : ML n → Bits n → Bool
  | .bit b, .nil => b
  | .node p q, .cons b s => if b then coeff q s else coeff p s

theorem low_vanishing_implies_low_coeff_zero (p : ML n) (k : Nat)
    (hp : ∀ s, wt s < k → ev p s = false) :
    ∀ s, wt s < k → coeff p s = false := by
  induction p generalizing k with
  | bit b =>
    intro s hs
    cases s
    exact hp .nil hs
  | node p q ip iq =>
    intro s hs
    cases s with
    | cons b s =>
      cases b with
      | false =>
        change coeff p s = false
        refine ip k ?_ s ?_
        · intro t ht
          exact hp (.cons false t) (by simpa [wt] using ht)
        · simpa [wt] using hs
      | true =>
        change coeff q s = false
        refine iq (k-1) ?_ s ?_
        · intro t ht
          have lo : wt t < k := by omega
          have hi : wt t + 1 < k := by omega
          have h0 : ev p t = false := hp (.cons false t) (by simpa [wt] using lo)
          have h1 : xor (ev p t) (ev q t) = false :=
            hp (.cons true t) (by simpa [wt] using hi)
          rw [h0] at h1
          cases hq : ev q t <;> simp_all
        · simp [wt] at hs
          omega

def add {n : Nat} : ML n → ML n → ML n
  | .bit a, .bit b => .bit (xor a b)
  | .node p q, .node r s => .node (add p r) (add q s)

theorem ev_add (p q : ML n) (s : Bits n) :
    ev (add p q) s = xor (ev p s) (ev q s) := by
  induction p with
  | bit a =>
    cases q with
    | bit b =>
      cases s
      rfl
  | node p r ip ir =>
    cases q with
    | node q t =>
      cases s with
      | cons b s =>
        cases b with
        | false =>
          exact ip q s
        | true =>
          simp only [ev, add, if_true]
          rw [ip q s, ir t s]
          cases ev p s <;> cases ev r s <;> cases ev q s <;> cases ev t s <;> rfl

def refl {n : Nat} : ML n → ML n
  | .bit a => .bit a
  | .node p q =>
    let a := refl p
    let b := refl q
    .node (add a b) b

theorem ev_refl (p : ML n) (s : Bits n) : ev (refl p) s = ev p (flip s) := by
  induction p with
  | bit b =>
    cases s
    rfl
  | node p q ip iq =>
    cases s with
    | cons b s =>
      cases b with
      | false =>
        change ev (add (refl p) (refl q)) s = xor (ev p (flip s)) (ev q (flip s))
        rw [ev_add, ip, iq]
      | true =>
        change xor (ev (add (refl p) (refl q)) s) (ev (refl q) s) = ev p (flip s)
        rw [ev_add, ip, iq]
        cases ev p (flip s) <;> cases ev q (flip s) <;> rfl

theorem reflected_low_vanishing_implies_low_coeff_zero (p : ML n) (k : Nat)
    (hp : ∀ s, wt s < k → ev p (flip s) = false) :
    ∀ s, wt s < k → coeff (refl p) s = false := by
  apply low_vanishing_implies_low_coeff_zero (refl p) k
  intro s hs
  rw [ev_refl]
  exact hp s hs

end P06.Tail
/- source: TailObstruction -/
namespace P06.Tail

def up (f : Nat → Bool) (k : Nat) := f (k+1)
def gx (f g : Nat → Bool) (k : Nat) := xor (f k) (g k)
def grade {n : Nat} : ML n → (Nat → Bool) → Bool
  | .bit b, f => b && f 0
  | .node p q, f => xor (grade p f) (grade q (up f))

def sw : Nat → (Nat → Bool) → Bool
  | 0, f => f 0
  | k+1, f => xor (sw k f) (sw k (up f))

theorem grade_add (p q : ML n) (f : Nat → Bool) :
    grade (add p q) f = xor (grade p f) (grade q f) := by
  induction p generalizing f with
  | bit a =>
    cases q with
    | bit b => cases a <;> cases b <;> cases h : f 0 <;> simp [add, grade, h]
  | node p r ip ir =>
    cases q with
    | node q t =>
      simp only [add, grade]
      rw [ip q f, ir t (up f)]
      cases grade p f <;> cases grade r (up f) <;> cases grade q f <;> cases grade t (up f) <;> rfl

theorem grade_gx (p : ML n) (f g : Nat → Bool) :
    grade p (gx f g) = xor (grade p f) (grade p g) := by
  induction p generalizing f g with
  | bit a => cases a <;> cases f 0 <;> cases g 0 <;> rfl
  | node p q ip iq =>
    simp only [grade]
    change xor (grade p (gx f g)) (grade q (gx (up f) (up g))) = _
    rw [ip f g, iq (up f) (up g)]
    cases grade p f <;> cases grade q (up f) <;> cases grade p g <;> cases grade q (up g) <;> rfl

theorem grade_refl (p : ML n) (f : Nat → Bool) :
    grade (refl p) f = grade p (fun k => sw k f) := by
  induction p generalizing f with
  | bit a => rfl
  | node p q ip iq =>
    simp only [refl, grade, grade_add]
    rw [ip f, iq f, iq (up f)]
    have hf : up (fun k => sw k f) = gx (fun k => sw k f) (fun k => sw k (up f)) := rfl
    rw [hf, grade_gx]
    cases grade p (fun k => sw k f) <;> cases grade q (fun k => sw k f) <;>
      cases grade q (fun k => sw k (up f)) <;> rfl

theorem grade_ext (p : ML n) (f g : Nat → Bool)
    (hh : ∀ s, coeff p s = true → f (wt s) = g (wt s)) :
    grade p f = grade p g := by
  induction p generalizing f g with
  | bit a =>
    cases ha : a with
    | false => rfl
    | true =>
      have h : f 0 = g 0 := hh .nil (by simpa [coeff] using ha)
      simp [grade, h]
  | node p q ip iq =>
    simp only [grade]
    have hp : grade p f = grade p g := ip f g (by
      intro s hs
      exact hh (.cons false s) (by simpa [coeff] using hs))
    have hq : grade q (up f) = grade q (up g) := iq (up f) (up g) (by
      intro s hs
      exact hh (.cons true s) (by simpa [coeff] using hs))
    rw [hp,hq]

theorem coeff_add (p q : ML n) (s : Bits n) :
    coeff (add p q) s = xor (coeff p s) (coeff q s) := by
  induction p with
  | bit a =>
    cases q with
    | bit b => cases s; rfl
  | node p r ip ir =>
    cases q with
    | node q t =>
      cases s with
      | cons b s =>
        cases b
        · exact ip q s
        · exact ir t s

def const : (n : Nat) → Bool → ML n
  | 0, b => .bit b
  | n+1, b => .node (const n b) (const n false)

def zeros : (n : Nat) → Bits n
  | 0 => .nil
  | n+1 => .cons false (zeros n)

theorem wt_zeros (n : Nat) : wt (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [zeros, wt] using ih

theorem ev_const (s : Bits n) (b : Bool) : ev (const n b) s = b := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih =>
    cases a
    · exact ih b
    · simp [const, ev, ih]

theorem coeff_const_of_positive (s : Bits n) (b : Bool) (h : 0 < wt s) :
    coeff (const n b) s = false := by
  induction s generalizing b with
  | nil => simp [wt] at h
  | cons a s ih =>
    cases a with
    | false => exact ih b (by simpa [wt] using h)
    | true =>
      change coeff (const _ false) s = false
      clear h ih
      induction s with
      | nil => rfl
      | cons a s ih => cases a <;> exact ih

theorem grade_zero (p : ML n) : grade p (fun _ => false) = false := by
  induction p with
  | bit a => cases a <;> rfl
  | node p q ip iq =>
    change xor (grade p (fun _ => false)) (grade q (fun _ => false)) = false
    rw [ip, iq]
    rfl

theorem grade_ones (p : ML n) :
    grade p (fun _ => true) = ev p (flip (zeros n)) := by
  induction p with
  | bit a => cases a <;> rfl
  | node p q ip iq =>
    change xor (grade p (fun _ => true)) (grade q (fun _ => true)) =
      xor (ev p (flip (zeros _))) (ev q (flip (zeros _)))
    rw [ip, iq]

def at4 (j : Nat) : Bool := j == 4

theorem sw_at4_range (k : Nat) (lo : 4 ≤ k) (hi : k ≤ 7) : sw k at4 = true := by
  have h : k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem no_degree_seven_between_tails (p : ML n)
    (lo : ∀ s, wt s < 4 → ev p s = false)
    (hi : ∀ s, wt s < 5 → ev p (flip s) = true)
    (degree : ∀ s, 7 < wt s → coeff p s = false) : False := by
  have cl := low_vanishing_implies_low_coeff_zero p 4 lo
  have cn : ∀ s, wt s < 5 → coeff (add (refl p) (const n true)) s = false := by
    apply low_vanishing_implies_low_coeff_zero (add (refl p) (const n true)) 5
    intro s hs
    rw [ev_add, ev_refl, ev_const, hi s hs]
    rfl
  have cr : ∀ s, wt s = 4 → coeff (refl p) s = false := by
    intro s hs
    have a := cn s (by omega)
    rw [coeff_add, coeff_const_of_positive s true (by omega)] at a
    cases h : coeff (refl p) s <;> simp_all
  have a0 : grade (refl p) at4 = false := by
    rw [grade_ext (refl p) at4 (fun _ => false) (by
      intro s hs
      by_cases h : wt s = 4
      · rw [cr s h] at hs
        contradiction
      · simp [at4, h])]
    exact grade_zero _
  have a1 : grade p (fun k => sw k at4) = true := by
    rw [grade_ext p (fun k => sw k at4) (fun _ => true) (by
      intro s hs
      have hl : 4 ≤ wt s := by
        by_cases h : wt s < 4
        · rw [cl s h] at hs
          contradiction
        · omega
      have hu : wt s ≤ 7 := by
        by_cases h : 7 < wt s
        · rw [degree s h] at hs
          contradiction
        · omega
      exact sw_at4_range (wt s) hl hu)]
    rw [grade_ones]
    exact hi (zeros n) (by rw [wt_zeros]; decide)
  rw [grade_refl, a1] at a0
  contradiction

end P06.Tail
/- source: TriSupport -/

namespace P06.Tail
inductive Tri : Nat → Type
  | nil : Tri 0
  | cons : {n : Nat} → Option Bool → Tri n → Tri (n+1)

def td {n : Nat} : Tri n → Nat
  | .nil => 0
  | .cons o t => td t + if o.isSome then 1 else 0

def tl {n : Nat} : Tri n → Nat
  | .nil => 0
  | .cons o t => tl t + if o == some true then 1 else 0

def tr {n : Nat} : Tri n → Nat
  | .nil => 0
  | .cons o t => tr t + if o == some false then 1 else 0

def tval {n : Nat} : Tri n → Bits n → Bool
  | .nil, .nil => true
  | .cons o t, .cons b s => (match o with
    | none => true
    | some q => q == b) && tval t s

def embed {n : Nat} : Tri n → ML n
  | .nil => .bit true
  | @Tri.cons n o t =>
    let p := embed t
    match o with
    | none => .node p (const n false)
    | some true => .node (const n false) p
    | some false => .node p p

theorem coeff_const_false (s : Bits n) : coeff (const n false) s = false := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> exact ih

theorem ev_embed (t : Tri n) (s : Bits n) : ev (embed t) s = tval t s := by
  induction t with
  | nil => cases s; rfl
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none => cases b <;> simp [embed, ev, tval, ev_const, ih]
      | some o => cases o <;> cases b <;> simp [embed, ev, tval, ev_const, ih]

theorem embed_bound (t : Tri n) (s : Bits n) (h : td t < wt s) :
    coeff (embed t) s = false := by
  induction t with
  | nil => cases s; simp [td, wt] at h
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b with
        | false => exact ih s (by simpa [td, wt] using h)
        | true => exact coeff_const_false s
      | some o =>
        cases o <;> cases b
        · apply ih s
          simp [td, wt] at h
          omega
        · exact ih s (by simpa [td, wt] using h)
        · exact coeff_const_false s
        · exact ih s (by simpa [td, wt] using h)

theorem support_left (t : Tri n) (s : Bits n) (h : tval t s = true) :
    tl t ≤ wt s := by
  induction t with
  | nil => cases s; simp [tl, wt]
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b <;> simp [tl, wt, tval] at h ⊢
        · exact ih s h
        · have := ih s h; omega
      | some o =>
        cases o <;> cases b <;> simp [tl, wt, tval] at h ⊢
        · exact ih s h
        · exact ih s h

theorem support_right (t : Tri n) (s : Bits n) (h : tval t (flip s) = true) :
    tr t ≤ wt s := by
  induction t with
  | nil => cases s; simp [tr, wt]
  | cons o t ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b <;> simp [tr, wt, tval, flip] at h ⊢
        · exact ih s h
        · have := ih s h; omega
      | some o =>
        cases o <;> cases b <;> simp [tr, wt, tval, flip] at h ⊢
        · exact ih s h
        · exact ih s h

def tsum : List (Tri n) → ML n
  | [] => const n false
  | t::ts => add (embed t) (tsum ts)

theorem tsum_degree (l : List (Tri n)) (d : Nat)
    (h : ∀ t ∈ l, td t ≤ d) :
    ∀ s, d < wt s → coeff (tsum l) s = false := by
  induction l with
  | nil =>
    intro s _
    exact coeff_const_false s
  | cons t l ih =>
    intro s hs
    have ht := h t (by simp)
    have hl : ∀ u ∈ l, td u ≤ d := fun u hu => h u (by simp [hu])
    simp [tsum, coeff_add, embed_bound t s (by omega : td t < wt s), ih hl s hs]

theorem tsum_low_left (l : List (Tri n)) (h : ∀ t ∈ l, 4 ≤ tl t) :
    ∀ s, wt s < 4 → ev (tsum l) s = false := by
  induction l with
  | nil => intro s _; exact ev_const s false
  | cons t l ih =>
    intro s hs
    have ht := h t (by simp)
    have hl : ∀ u ∈ l, 4 ≤ tl u := fun u hu => h u (by simp [hu])
    have hz : tval t s = false := by
      cases he : tval t s
      · rfl
      · have := support_left t s he
        omega
    simp [tsum, ev_add, ev_embed, hz, ih hl s hs]

theorem tsum_low_right (l : List (Tri n)) (h : ∀ t ∈ l, 5 ≤ tr t) :
    ∀ s, wt s < 5 → ev (tsum l) (flip s) = false := by
  induction l with
  | nil => intro s _; exact ev_const (flip s) false
  | cons t l ih =>
    intro s hs
    have ht := h t (by simp)
    have hl : ∀ u ∈ l, 5 ≤ tr u := fun u hu => h u (by simp [hu])
    have hz : tval t (flip s) = false := by
      cases he : tval t (flip s)
      · rfl
      · have := support_right t s he
        omega
    simp [tsum, ev_add, ev_embed, hz, ih hl s hs]

theorem degree_eight_from_quotient_partition (l r : List (Tri n)) (d : Nat)
    (lh : ∀ t ∈ l, 4 ≤ tl t) (rh : ∀ t ∈ r, 5 ≤ tr t)
    (ld : ∀ t ∈ l, td t ≤ d)
    (h : ∀ s, xor (ev (tsum l) s) (ev (tsum r) s) = true) : 8 ≤ d := by
  by_cases dd : 8 ≤ d
  · exact dd
  exfalso
  apply no_degree_seven_between_tails (tsum l)
  · exact tsum_low_left l lh
  · intro s hs
    have hh := h (flip s)
    rw [tsum_low_right r rh s hs] at hh
    cases he : ev (tsum l) (flip s) <;> simp_all
  · intro s hs
    exact tsum_degree l d ld s (by omega)

end P06.Tail
/- source: TriInterpolation -/
namespace P06.Tail

inductive TP : Nat → Type
  | bit : Bool → TP 0
  | node : {n : Nat} → TP n → TP n → TP n → TP (n+1)

def tev {n : Nat} : TP n → Tri n → Bool
  | .bit b, .nil => b
  | .node p l r, .cons side s =>
    match side with
    | none => tev p s
    | some true => xor (tev p s) (tev l s)
    | some false => xor (tev p s) (tev r s)

def tcoeff {n : Nat} : TP n → Tri n → Bool
  | .bit b, .nil => b
  | .node p l r, .cons side s =>
    match side with
    | none => tcoeff p s
    | some true => tcoeff l s
    | some false => tcoeff r s

theorem low_rectangle_coefficients (p : TP n) (a b : Nat)
    (h : ∀ s, tl s < a → tr s < b → tev p s = false) :
    ∀ s, tl s < a → tr s < b → tcoeff p s = false := by
  induction p generalizing a b with
  | bit c =>
    intro s ha hb
    cases s
    exact h .nil ha hb
  | node p l r ihp ihl ihr =>
    intro s ha hb
    cases s with
    | cons o s =>
      cases o with
      | none =>
        change tcoeff p s = false
        refine ihp a b ?_ s ?_ ?_
        · intro u hl hr
          exact h (.cons none u) (by simpa [tl] using hl) (by simpa [tr] using hr)
        · simpa [tl] using ha
        · simpa [tr] using hb
      | some o =>
        cases o with
        | false =>
          change tcoeff r s = false
          refine ihr a (b-1) ?_ s ?_ ?_
          · intro u hl hr
            have hr0 : tr u < b := by omega
            have hr1 : tr u + 1 < b := by omega
            have h0 : tev p u = false :=
              h (.cons none u) (by simpa [tl] using hl) (by simpa [tr] using hr0)
            have h1 : xor (tev p u) (tev r u) = false :=
              h (.cons (some false) u) (by simpa [tl] using hl) (by simpa [tr] using hr1)
            rw [h0] at h1
            cases hR : tev r u <;> simp_all
          · simpa [tl] using ha
          · simp [tr] at hb
            omega
        | true =>
          change tcoeff l s = false
          refine ihl (a-1) b ?_ s ?_ ?_
          · intro u hl hr
            have hl0 : tl u < a := by omega
            have hl1 : tl u + 1 < a := by omega
            have h0 : tev p u = false :=
              h (.cons none u) (by simpa [tl] using hl0) (by simpa [tr] using hr)
            have h1 : xor (tev p u) (tev l u) = false :=
              h (.cons (some true) u) (by simpa [tl] using hl1) (by simpa [tr] using hr)
            rw [h0] at h1
            cases hL : tev l u <;> simp_all
          · simp [tl] at ha
            omega
          · simpa [tr] using hb

def terms {n : Nat} : TP n → List (Tri n)
  | .bit b => if b then [.nil] else []
  | .node p l r => (terms p).map (Tri.cons none) ++
      ((terms l).map (Tri.cons (some true)) ++ (terms r).map (Tri.cons (some false)))

theorem terms_mem_iff_coeff (p : TP n) (s : Tri n) :
    s ∈ terms p ↔ tcoeff p s = true := by
  induction p with
  | bit b =>
    cases s
    cases b <;> simp [terms,tcoeff]
  | node p l r ihp ihl ihr =>
    cases s with
    | cons o s =>
      cases o with
      | none => simp [terms,tcoeff,ihp]
      | some b =>
        cases b <;> simp [terms,tcoeff,ihl,ihr]

def cross {n : Nat} : Bits n → Tri n
  | .nil => .nil
  | .cons b s => .cons (some b) (cross s)

def tlist : List (Tri n) → Bits n → Bool
  | [], _ => false
  | t::ts, s => xor (tval t s) (tlist ts s)

theorem tlist_tsum (l : List (Tri n)) (s : Bits n) :
    tlist l s = ev (tsum l) s := by
  induction l with
  | nil => exact (ev_const s false).symm
  | cons t l ih => simp [tsum,tlist,ev_add,ev_embed,ih]

theorem tlist_append (l r : List (Tri n)) (s : Bits n) :
    tlist (l++r) s = xor (tlist l s) (tlist r s) := by
  induction l with
  | nil => cases h : tlist r s <;> simp [tlist,h]
  | cons t l ih =>
    simp only [List.cons_append,tlist]
    rw [ih]
    cases tval t s <;> cases tlist l s <;> cases tlist r s <;> rfl

theorem tlist_map (l : List (Tri n)) (s : Bits n) (o : Option Bool) (b : Bool) :
    tlist (l.map (Tri.cons o)) (.cons b s) =
      ((match o with | none => true | some q => q == b) && tlist l s) := by
  induction l with
  | nil => cases o <;> simp [tlist]
  | cons t l ih =>
    simp only [List.map_cons,tlist]
    rw [ih]
    cases o with
    | none => simp [tval]
    | some q => cases q <;> cases b <;> simp [tval]

theorem tlist_terms (p : TP n) (s : Bits n) : tlist (terms p) s = tev p (cross s) := by
  induction p with
  | bit b => cases s; cases b <;> rfl
  | node p l r hp hl hr =>
    cases s with
    | cons b s =>
      cases b <;> simp [terms,tlist_append,tlist_map, hp,hl,hr,tev,cross]

def leftEnough (t : Tri n) : Bool := decide (4 ≤ tl t)

theorem tlist_partition (l : List (Tri n)) (s : Bits n) :
    tlist l s = xor (tlist (l.filter leftEnough) s)
      (tlist (l.filter (fun t => !leftEnough t)) s) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    cases ht : leftEnough t <;> simp only [List.filter_cons, ht, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, tlist] <;>
      rw [ih] <;> cases tval t s <;> cases tlist (l.filter leftEnough) s <;>
      cases tlist (l.filter (fun t => !leftEnough t)) s <;> rfl

theorem degree_from_clear_top (p : TP n) (d : Nat)
    (low : ∀ s, tl s < 4 → tr s < 5 → tev p s = false)
    (slice : ∀ s, tev p (cross s) = true)
    (bd : ∀ s, tcoeff p s = true → td s ≤ d) : 8 ≤ d := by
  apply degree_eight_from_quotient_partition (terms p |>.filter leftEnough)
    (terms p |>.filter (fun t => !leftEnough t)) d
  · intro t ht
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  · intro t ht
    have hm := List.mem_filter.mp ht
    have hco := (terms_mem_iff_coeff p t).mp hm.1
    have hl : tl t < 4 := by
      have hF : leftEnough t = false := by cases h : leftEnough t <;> simp_all
      exact Nat.lt_of_not_ge (of_decide_eq_false hF)
    by_cases hr : tr t < 5
    · rw [low_rectangle_coefficients p 4 5 low t hl hr] at hco
      contradiction
    · omega
  · intro t ht
    exact bd t ((terms_mem_iff_coeff p t).mp (List.mem_filter.mp ht).1)
  · intro s
    rw [← tlist_tsum, ← tlist_tsum, ← tlist_partition, tlist_terms]
    exact slice s

end P06.Tail
/- source: TriSubstitution -/
namespace P06.Tail

def compat (a b : Option Bool) : Option (Option Bool) :=
  match a, b with
  | none, b => some b
  | a, none => some a
  | some a, some b => if a == b then some (some a) else none

def join {n : Nat} : Tri n → Tri n → Option (Tri n)
  | .nil, .nil => some .nil
  | .cons a x, .cons b y =>
    match compat a b, join x y with
    | some c, some z => some (.cons c z)
    | _, _ => none

theorem compat_degree (a b c : Option Bool) (h : compat a b = some c) :
    (if c.isSome then 1 else 0 : Nat) ≤
    (if a.isSome then 1 else 0) + (if b.isSome then 1 else 0) := by
  cases a with
  | none => cases b <;> cases h <;> simp
  | some a =>
    cases b with
    | none => cases h; simp
    | some b => cases a <;> cases b <;> simp [compat] at h <;> simp_all

theorem join_bound (a b c : Tri n) (h : join a b = some c) :
    td c ≤ td a + td b := by
  induction a with
  | nil =>
    cases b
    cases c
    decide
  | cons a x ih =>
    cases b with
    | cons b y =>
      simp only [join] at h
      cases hc : compat a b with
      | none => simp [hc] at h
      | some q =>
        cases hz : join x y with
        | none => simp [hc,hz] at h
        | some z =>
          simp [hc,hz] at h
          subst c
          have h1 := compat_degree a b q hc
          have h2 := ih y z hz
          simp only [td]
          omega

def mulTri (p q : List (Tri n)) : List (Tri n) :=
  p.flatMap (fun a => q.filterMap (join a))

theorem mulTri_bound (p q : List (Tri n)) (a b : Nat)
    (hp : ∀ t ∈ p, td t ≤ a) (hq : ∀ t ∈ q, td t ≤ b) :
    ∀ t ∈ mulTri p q, td t ≤ a+b := by
  intro t ht
  simp only [mulTri,List.mem_flatMap,List.mem_filterMap] at ht
  obtain ⟨x,hx,y,hy,he⟩ := ht
  have w := join_bound x y t he
  exact Nat.le_trans w (Nat.add_le_add (hp x hx) (hq y hy))

def oneTri : (n : Nat) → Tri n
  | 0 => .nil
  | n+1 => .cons none (oneTri n)

theorem td_oneTri (n : Nat) : td (oneTri n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [oneTri,td] using ih

def prodTri (p : List (List (Tri n))) : List (Tri n) :=
  p.foldr mulTri [oneTri n]

theorem prodTri_bound (p : List (List (Tri n))) (k : Nat)
    (h : ∀ q ∈ p, ∀ t ∈ q, td t ≤ k) :
    ∀ t ∈ prodTri p, td t ≤ k*p.length := by
  induction p with
  | nil =>
    intro t ht
    have he : t = oneTri n := by simpa [prodTri] using ht
    subst t
    simp [td_oneTri]
  | cons q p ih =>
    intro t ht
    have hq : ∀ u ∈ q, td u ≤ k := fun u hu => h q (by simp) u hu
    have hr : ∀ u ∈ prodTri p, td u ≤ k*p.length := ih (fun w hw => h w (by simp [hw]))
    have ht2 : t ∈ mulTri q (prodTri p) := by simpa [prodTri] using ht
    have hd := mulTri_bound q (prodTri p) k (k*p.length) hq hr t ht2
    simpa [Nat.mul_succ,Nat.mul_add,Nat.add_comm] using hd

def substTri (p : List (List (List (Tri n)))) : List (Tri n) :=
  p.flatMap prodTri

theorem substTri_bound (p : List (List (List (Tri n)))) (d k : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hk : ∀ q ∈ p, ∀ r ∈ q, ∀ t ∈ r, td t ≤ k) :
    ∀ t ∈ substTri p, td t ≤ k*d := by
  intro t ht
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp ht
  exact Nat.le_trans (prodTri_bound q k (hk q hq) t h) (Nat.mul_le_mul_left k (hd q hq))

end P06.Tail
/- source: TriBridge -/
namespace P06.Tail

def tz : (n : Nat) → TP n
  | 0 => .bit false
  | n+1 => .node (tz n) (tz n) (tz n)

def tadd {n : Nat} : TP n → TP n → TP n
  | .bit x, .bit y => .bit (xor x y)
  | .node p l r, .node q a b => .node (tadd p q) (tadd l a) (tadd r b)

def pureTri {n : Nat} : Tri n → TP n
  | .nil => .bit true
  | @Tri.cons n o t =>
    let p := pureTri t
    match o with
    | none => .node p (tz n) (tz n)
    | some true => .node (tz n) p (tz n)
    | some false => .node (tz n) (tz n) p

def fromTerms (l : List (Tri n)) : TP n := l.foldr (fun t r => tadd (pureTri t) r) (tz n)

theorem coeff_tz (s : Tri n) : tcoeff (tz n) s = false := by
  induction s with
  | nil => rfl
  | cons o s ih => cases o with
    | none => exact ih
    | some o => cases o <;> exact ih

theorem coeff_tadd (p q : TP n) (s : Tri n) :
    tcoeff (tadd p q) s = xor (tcoeff p s) (tcoeff q s) := by
  induction p with
  | bit a => cases q; cases s; rfl
  | node p l r ip il ir =>
    cases q with
    | node q u v =>
      cases s with
      | cons o s =>
        cases o with
        | none => exact ip q s
        | some o =>
          cases o with
          | false => exact ir v s
          | true => exact il u s

theorem coeff_pure (p q : Tri n) : tcoeff (pureTri p) q = true ↔ p = q := by
  induction p with
  | nil => cases q; simp [pureTri,tcoeff]
  | cons b p ih =>
    cases q with
    | cons c q =>
      cases b with
      | none =>
        cases c with
        | none => simpa [pureTri,tcoeff] using ih q
        | some c => cases c <;> simp [pureTri,tcoeff,coeff_tz]
      | some b =>
        cases c with
        | none => cases b <;> simp [pureTri,tcoeff,coeff_tz]
        | some c =>
          cases b <;> cases c <;> simp [pureTri,tcoeff,coeff_tz,ih]

theorem coeff_true_mem (l : List (Tri n)) (q : Tri n)
    (h : tcoeff (fromTerms l) q = true) : q ∈ l := by
  induction l with
  | nil => simp [fromTerms,coeff_tz] at h
  | cons p l ih =>
    change tcoeff (tadd (pureTri p) (fromTerms l)) q = true at h
    rw [coeff_tadd] at h
    by_cases hp : tcoeff (pureTri p) q = true
    · rw [← (coeff_pure p q).mp hp]
      simp
    · have h0 : tcoeff (pureTri p) q = false := by cases g : tcoeff (pureTri p) q <;> simp_all
      have hq : tcoeff (fromTerms l) q = true := by simpa [h0] using h
      simp [ih hq]

theorem bounded_source_clear_top (p : List (List (List (Tri n)))) (d k : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hk : ∀ q ∈ p, ∀ r ∈ q, ∀ t ∈ r, td t ≤ k)
    (low : ∀ s, tl s < 4 → tr s < 5 → tev (fromTerms (oneTri n :: substTri p)) s = false)
    (slice : ∀ s, tev (fromTerms (oneTri n :: substTri p)) (cross s) = true) : 8 ≤ k*d := by
  apply degree_from_clear_top (fromTerms (oneTri n :: substTri p)) (k*d) low slice
  intro s hs
  have hm := coeff_true_mem (oneTri n :: substTri p) s hs
  rcases List.mem_cons.mp hm with h0 | h1
  · subst s
    simp [td_oneTri]
  · exact substTri_bound p d k hd hk s h1

end P06.Tail
/- source: TriEval -/
namespace P06.Tail

def selectAt (a b : Option Bool) : Bool :=
  match a with
  | none => true
  | some q => b == some q

def mv {n : Nat} : Tri n → Tri n → Bool
  | .nil, .nil => true
  | .cons a m, .cons b s => selectAt a b && mv m s

def jv (m : Option (Tri n)) (s : Tri n) : Bool :=
  match m with | none => false | some t => mv t s

theorem tev_tz (s : Tri n) : tev (tz n) s = false := by
  induction s with
  | nil => rfl
  | cons o s ih =>
    cases o with
    | none => exact ih
    | some b => cases b <;> simp [tz,tev,ih]

theorem tev_tadd (p q : TP n) (s : Tri n) :
    tev (tadd p q) s = xor (tev p s) (tev q s) := by
  induction p with
  | bit a => cases q; cases s; rfl
  | node p l r ip il ir =>
    cases q with
    | node q u v =>
      cases s with
      | cons o s =>
        cases o with
        | none => exact ip q s
        | some b =>
          cases b
          · simp only [tadd,tev]
            rw [ip q s, ir v s]
            cases tev p s <;> cases tev r s <;> cases tev q s <;> cases tev v s <;> rfl
          · simp only [tadd,tev]
            rw [ip q s, il u s]
            cases tev p s <;> cases tev l s <;> cases tev q s <;> cases tev u s <;> rfl

theorem tev_pure (m s : Tri n) : tev (pureTri m) s = mv m s := by
  induction m with
  | nil => cases s; rfl
  | cons o m ih =>
    cases s with
    | cons b s =>
      cases o with
      | none =>
        cases b with
        | none => simpa [pureTri,tev,mv,selectAt] using ih s
        | some b => cases b <;> simp [pureTri,tev,mv,selectAt,ih,tev_tz]
      | some o =>
        cases b with
        | none => cases o <;> simp [pureTri,tev,mv,selectAt,tev_tz]
        | some b => cases o <;> cases b <;> simp [pureTri,tev,mv,selectAt,ih,tev_tz]

theorem compat_sem (a b c : Option Bool) :
    (match compat a b with | none => false | some x => selectAt x c) =
      (selectAt a c && selectAt b c) := by
  cases a with
  | none => simp [selectAt,compat]
  | some a =>
    cases b with
    | none => simp [selectAt,compat]
    | some b =>
      cases c with
      | none => cases a <;> cases b <;> rfl
      | some c => cases a <;> cases b <;> cases c <;> rfl

theorem join_sem (m n s : Tri k) :
    jv (join m n) s = (mv m s && mv n s) := by
  induction m with
  | nil => cases n; cases s; rfl
  | cons a m ih =>
    cases n with
    | cons b n =>
      cases s with
      | cons c s =>
        have he := compat_sem a b c
        have ht := ih n s
        cases h1 : compat a b with
        | none =>
          simp [h1] at he
          simp [join,h1,jv,mv]
          intro ha hm hb
          have z := he ha
          simp_all
        | some u =>
          cases h2 : join m n with
          | none =>
            simp [jv,h2] at ht
            simp [join,h1,h2,jv,mv]
            intro ha hm hb
            exact ht hm
          | some v =>
            simp [jv,h2] at ht
            simp [h1] at he
            simp [join,h1,h2,jv,mv,he,ht]
            cases selectAt a c <;> cases selectAt b c <;>
              cases mv m s <;> cases mv n s <;> rfl

def pv (l : List (Tri n)) (s : Tri n) : Bool :=
  l.foldr (fun t b => xor (mv t s) b) false

theorem pv_fromTerms (l : List (Tri n)) (s : Tri n) :
    pv l s = tev (fromTerms l) s := by
  induction l with
  | nil => exact (tev_tz s).symm
  | cons t l ih =>
    change xor (mv t s) (pv l s) = tev (tadd (pureTri t) (fromTerms l)) s
    rw [tev_tadd,tev_pure,ih]

theorem pv_append (l r : List (Tri n)) (s : Tri n) :
    pv (l++r) s = xor (pv l s) (pv r s) := by
  induction l with
  | nil => cases hh : pv r s <;> simp [pv] at * <;> simp_all
  | cons t l ih =>
    change xor (mv t s) (pv (l++r) s) = xor (xor (mv t s) (pv l s)) (pv r s)
    rw [ih]
    cases mv t s <;> cases pv l s <;> cases pv r s <;> rfl

theorem pv_filterMap_join (m : Tri n) (l : List (Tri n)) (s : Tri n) :
    pv (l.filterMap (join m)) s = (mv m s && pv l s) := by
  induction l with
  | nil => cases h : mv m s <;> rfl
  | cons t l ih =>
    have hs := join_sem m t s
    cases h : join m t with
    | none =>
      have hz : (mv m s && mv t s) = false := by simpa [h,jv] using hs.symm
      simp [h,ih]
      change _ = (mv m s && xor (mv t s) (pv l s))
      cases h1 : mv m s <;> cases h2 : mv t s <;> simp_all
    | some u =>
      have hu : mv u s = (mv m s && mv t s) := by simpa [h,jv] using hs
      simp only [List.filterMap_cons,h]
      change xor (mv u s) (pv (List.filterMap (join m) l) s) = (mv m s && xor (mv t s) (pv l s))
      rw [ih,hu]
      cases mv m s <;> cases mv t s <;> cases pv l s <;> rfl

theorem pv_mulTri (p q : List (Tri n)) (s : Tri n) :
    pv (mulTri p q) s = (pv p s && pv q s) := by
  induction p with
  | nil => cases h : pv q s <;> rfl
  | cons t p ih =>
    simp only [mulTri,List.flatMap_cons]
    rw [pv_append,pv_filterMap_join]
    change xor (mv t s && pv q s) (pv (mulTri p q) s) = (xor (mv t s) (pv p s) && pv q s)
    rw [ih]
    cases mv t s <;> cases pv p s <;> cases pv q s <;> rfl

end P06.Tail
/- source: SourceLower -/
namespace P06.Tail

theorem mv_one (s : Tri n) : mv (oneTri n) s = true := by
  induction s with
  | nil => rfl
  | cons o s ih => simp [mv,oneTri,selectAt,ih]

def boolProd (l : List Bool) := l.foldr (· && ·) true
def boolSum (l : List Bool) := l.foldr xor false

theorem pv_prodTri (p : List (List (Tri n))) (s : Tri n) :
    pv (prodTri p) s = boolProd (p.map (fun q => pv q s)) := by
  induction p with
  | nil => simp [pv,prodTri,boolProd,mv_one]
  | cons q p ih =>
    change pv (mulTri q (prodTri p)) s = (pv q s && boolProd (List.map (fun q => pv q s) p))
    rw [pv_mulTri,ih]

theorem pv_substTri (p : List (List (List (Tri n)))) (s : Tri n) :
    pv (substTri p) s = boolSum (p.map (fun l => boolProd (l.map (fun q => pv q s)))) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change pv (prodTri q ++ substTri p) s = xor (boolProd (List.map (fun q => pv q s) q)) _
    rw [pv_append,pv_prodTri,ih]
    rfl

def evalSrc (p : List (List α)) (e : α → Bool) : Bool :=
  boolSum (p.map (fun q => boolProd (q.map e)))

theorem interpreted_clear_source (p : List (List α)) (im : α → List (Tri n)) (s : Tri n) :
    tev (fromTerms (oneTri n :: substTri (p.map fun q => q.map im))) s =
    xor true (evalSrc p (fun j => pv (im j) s)) := by
  rw [← pv_fromTerms]
  change xor (mv (oneTri n) s) (pv (substTri (p.map fun q => q.map im)) s) = _
  rw [mv_one,pv_substTri]
  simp [evalSrc,List.map_map,Function.comp_def]

theorem abstract_ordinary_source_lower
    (p : List (List α)) (im : α → List (Tri n))
    (strong : Tri n → α → Bool) (weak : Bits n → α → Bool) (d k : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hk : ∀ j, ∀ t ∈ im j, td t ≤ k)
    (strong_identity : ∀ s, evalSrc p (strong s) = true)
    (weak_identity : ∀ s, evalSrc p (weak s) = false)
    (agrees_low : ∀ s, tl s < 4 → tr s < 5 → ∀ j, pv (im j) s = strong s j)
    (agrees_cross : ∀ s j, pv (im j) (cross s) = weak s j) : 8 ≤ k*d := by
  apply bounded_source_clear_top (p.map fun q => q.map im) d k
  · intro q hq
    rcases List.mem_map.mp hq with ⟨r,hr,he⟩
    subst q
    simpa using hd r hr
  · intro q hq r hr t ht
    rcases List.mem_map.mp hq with ⟨u,hu,he⟩
    subst q
    rcases List.mem_map.mp hr with ⟨j,hj,hi⟩
    subst r
    exact hk j t ht
  · intro s hl hr
    rw [interpreted_clear_source,funext (agrees_low s hl hr),strong_identity]
    rfl
  · intro s
    rw [interpreted_clear_source,funext (agrees_cross s),weak_identity]
    rfl

end P06.Tail
/- source: RealLower -/
namespace P06.Tail

def litAt {n : Nat} : Fin n → Bool → Tri n
  | ⟨i,h⟩, b =>
    match n with
    | 0 => False.elim (Nat.not_lt_zero _ h)
    | k+1 => if hi : i = 0 then .cons (some b) (oneTri k)
      else .cons none (litAt ⟨i-1, by omega⟩ b)

def readAt (i : Fin n) (b : Bool) (s : Tri n) : Bool := mv (litAt i b) s

theorem litAt_td (i : Fin n) (b : Bool) : td (litAt i b) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i,hi⟩
    by_cases h : i = 0
    · simp [litAt,h,td,td_oneTri]
    · simp [litAt,h,td,ih]

theorem readAt_exclusive (i : Fin n) (s : Tri n) :
    (readAt i true s && readAt i false s) = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i,hi⟩
    cases s with
    | cons a t =>
      by_cases h : i = 0
      · cases a with
        | none => simp [readAt,litAt,h,mv,selectAt]
        | some b => cases b <;> simp [readAt,litAt,h,mv,selectAt]
      · simpa [readAt,litAt,h,mv,selectAt] using ih ⟨i-1,by omega⟩ t

theorem readAt_cross (i : Fin n) (s : Bits n) :
    readAt i true (cross s) = !readAt i false (cross s) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i,hi⟩
    cases s with
    | cons a t =>
      by_cases h : i = 0
      · cases a <;> simp [readAt,litAt,h,cross,mv,selectAt,mv_one]
      · simpa [readAt,litAt,h,cross,mv,selectAt] using ih ⟨i-1,by omega⟩ t

theorem mv_weights (m s : Tri n) (h : mv m s = true) :
    tl m ≤ tl s ∧ tr m ≤ tr s := by
  induction n with
  | zero => cases m; cases s; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    cases m with
    | cons a m =>
      cases s with
      | cons b s =>
        simp only [mv,Bool.and_eq_true] at h
        have hh := ih m s h.2
        cases a with
        | none => simp [tl,tr]; omega
        | some q =>
          have hb : b = some q := by simpa [selectAt] using h.1
          subst b
          exact ⟨Nat.add_le_add_right hh.1 _,Nat.add_le_add_right hh.2 _⟩

inductive Factor (n : Nat) where
  | var (i : Fin n) (side neg : Bool)
  | const (v : Bool)
def Factor.run : Factor n → Tri n → Bool
  | .var i b neg, s => xor neg (readAt i b s)
  | .const v, _ => v
def Factor.rep : Factor n → List (Tri n)
  | .var i b false => [litAt i b]
  | .var i b true => [oneTri n,litAt i b]
  | .const false => []
  | .const true => [oneTri n]
theorem Factor.sound (f : Factor n) (s : Tri n) : pv f.rep s = f.run s := by
  cases f with
  | const b => cases b <;> simp [Factor.rep,Factor.run,pv,mv_one]
  | var i b neg => cases neg <;> simp [Factor.rep,Factor.run,pv,mv_one,readAt]
theorem Factor.bound (f : Factor n) : ∀ t ∈ f.rep, td t ≤ 1 := by
  intro t h
  cases f with
  | const b =>
    cases b <;> simp [Factor.rep] at h
    subst t; simp [td_oneTri]
  | var i b neg =>
    cases neg <;> simp [Factor.rep] at h
    · subst t; simp only [litAt_td, Nat.le_refl]
    · rcases h with h|h <;> subst t <;> simp [td_oneTri,litAt_td]

/-- The positive-coordinate section of the encoding. A disabled constraint is
    identically zero on the section; a top slot is cleared in the weak map. -/
inductive RealGen (n : Nat) where
  | linear (f : Factor n)
  | pair (f g : Factor n)
  | xor00 (i : Fin n)
  | xor11 (i : Fin n)
  | conditional00 (i : Fin n) (f : Factor n)
  | conditional11 (i : Fin n) (f : Factor n)
  | topL (m : Tri n) (h : 4 ≤ tl m)
  | topR (m : Tri n) (h : 5 ≤ tr m)
  | zero

def xor00Value (i : Fin n) (s : Tri n) : Bool :=
  !readAt i true s && !readAt i false s

def xor11Value (i : Fin n) (s : Tri n) : Bool :=
  readAt i true s && readAt i false s

def noneRep (i : Fin n) : List (Tri n) := [oneTri n,litAt i true,litAt i false]

theorem noneRep_sound (i : Fin n) (s : Tri n) : pv (noneRep i) s = xor00Value i s := by
  have hh := readAt_exclusive i s
  simp only [noneRep,pv,List.foldr_cons,List.foldr_nil,mv_one, xor00Value,readAt] at *
  revert hh
  cases mv (litAt i true) s <;> cases mv (litAt i false) s <;> decide

theorem noneRep_bound (i : Fin n) : ∀ t ∈ noneRep i, td t ≤ 1 := by
  intro t h
  simp [noneRep] at h
  rcases h with h|h|h <;> subst t <;> simp [td_oneTri,litAt_td]

def RealGen.rep : RealGen n → List (Tri n)
  | .linear f => f.rep
  | .pair f g => mulTri f.rep g.rep
  | .xor00 i => noneRep i
  | .conditional00 i f => mulTri (noneRep i) f.rep
  | _ => []

def RealGen.strong (j : RealGen n) (s : Tri n) : Bool :=
  match j with
  | .linear f => f.run s
  | .pair f g => f.run s && g.run s
  | .xor00 i => xor00Value i s
  | .xor11 i => xor11Value i s
  | .conditional00 i f => xor00Value i s && f.run s
  | .conditional11 i f => xor11Value i s && f.run s
  | .topL m _ | .topR m _ => mv m s
  | .zero => false

def RealGen.weak (j : RealGen n) (s : Bits n) : Bool :=
  match j with
  | .linear f => f.run (cross s)
  | .pair f g => f.run (cross s) && g.run (cross s)
  | _ => false

theorem RealGen.agrees_low (j : RealGen n) (s : Tri n) (l : tl s < 4) (r : tr s < 5) :
    pv j.rep s = j.strong s := by
  cases j with
  | linear f => exact f.sound s
  | pair f g => simp [RealGen.rep,RealGen.strong,pv_mulTri,Factor.sound]
  | xor00 i => exact noneRep_sound i s
  | xor11 i => simp [RealGen.rep,RealGen.strong,pv,xor11Value,readAt_exclusive]
  | conditional00 i f => simp [RealGen.rep,RealGen.strong,pv_mulTri,noneRep_sound,Factor.sound]
  | conditional11 i f => simp [RealGen.rep,RealGen.strong,pv,xor11Value,readAt_exclusive]
  | topL m h =>
    change false = mv m s
    cases he : mv m s
    · rfl
    · have := (mv_weights m s he).1
      omega
  | topR m h =>
    change false = mv m s
    cases he : mv m s
    · rfl
    · have := (mv_weights m s he).2
      omega
  | zero => rfl

theorem RealGen.agrees_cross (j : RealGen n) (s : Bits n) :
    pv j.rep (cross s) = j.weak s := by
  cases j <;> simp [RealGen.rep,RealGen.weak,pv_mulTri,Factor.sound,noneRep_sound,xor00Value,readAt_cross] <;> rfl

def RealGen.original : RealGen n → Prop
  | .pair .. | .conditional00 .. | .conditional11 .. => False
  | _ => True

theorem RealGen.bound_two (j : RealGen n) : ∀ t ∈ j.rep, td t ≤ 2 := by
  intro t h
  cases j <;> simp only [RealGen.rep,List.not_mem_nil] at h
  case linear f => exact Nat.le_trans (f.bound t h) (by decide)
  case pair f g => exact mulTri_bound _ _ 1 1 (f.bound) (g.bound) t h
  case xor00 i => exact Nat.le_trans (noneRep_bound i t h) (by decide)
  case conditional00 i f => exact mulTri_bound _ _ 1 1 (noneRep_bound i) f.bound t h

theorem RealGen.bound_one (j : RealGen n) (ho : j.original) : ∀ t ∈ j.rep, td t ≤ 1 := by
  intro t h
  cases j <;> simp [RealGen.original] at ho
  all_goals simp only [RealGen.rep,List.not_mem_nil] at h
  case linear f => exact f.bound t h
  case xor00 i => exact noneRep_bound i t h

theorem encoded_section_lower_four (p : List (List (RealGen n))) (d : Nat)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hs : ∀ s, evalSrc p (fun j => j.strong s) = true)
    (hw : ∀ s, evalSrc p (fun j => j.weak s) = false) : 4 ≤ d := by
  have h := abstract_ordinary_source_lower p RealGen.rep (fun s j => j.strong s)
    (fun s j => j.weak s) d 2 hd RealGen.bound_two hs hw
    (fun s l r j => j.agrees_low s l r) (fun s j => j.agrees_cross s)
  omega

theorem encoded_section_lower_eight (p : List (List α)) (g : α → RealGen n) (d : Nat)
    (ho : ∀ x, (g x).original)
    (hd : ∀ q ∈ p, q.length ≤ d)
    (hs : ∀ s, evalSrc p (fun j => (g j).strong s) = true)
    (hw : ∀ s, evalSrc p (fun j => (g j).weak s) = false) : 8 ≤ d := by
  have h := abstract_ordinary_source_lower p (fun j => (g j).rep) (fun s j => (g j).strong s)
    (fun s j => (g j).weak s) d 1 hd (fun j => (g j).bound_one (ho j)) hs hw
    (fun s l r j => (g j).agrees_low s l r) (fun s j => (g j).agrees_cross s)
  simpa using h
end P06.Tail
/- source: ClauseRealization -/
namespace P06.Tail

/-- All three literals below are false factors. These are the actual
    definition-clause violation products, not Boolean equations used as slots. -/
inductive GuardCase where | needFirst | needSecond | sufficient
def guardViolation (k : GuardCase) (a b w : Bool) : Bool :=
  match k with
  | .needFirst => w && !a
  | .needSecond => w && a && !b
  | .sufficient => !w && a && b

theorem pair_guard_section (k : GuardCase) (a b : Bool) :
    guardViolation k a b (a && b) = false := by
  cases k <;> cases a <;> cases b <;> rfl

def DerivedWire (n : Nat) := Factor n × Factor n
def DerivedWire.run (w : DerivedWire n) (s : Tri n) := w.1.run s && w.2.run s

theorem encoded_guard_realization (a b : Factor n) (k : GuardCase) (s : Tri n) :
    guardViolation k (a.run s) (b.run s) (DerivedWire.run (a,b) s) =
      (RealGen.zero : RealGen n).strong s :=
  pair_guard_section k (a.run s) (b.run s)

theorem encoded_boolean_realization (b : Bool) : (b && !b) = false := by
  cases b <;> rfl

/-- The exact guarded width-four and width-five products have their original
    point values after assigning each gate its defining gate value. -/
theorem encoded_top_four (a b c d : Bool) :
    ((a && b) && (c && d)) = (a && b && c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem encoded_top_five (a b c d e : Bool) :
    ((a && b) && (c && d) && e) = (a && b && c && d && e) := by
  rw [encoded_top_four]

theorem encoded_condition_realization (i : Fin n) (f : Factor n) (s : Tri n) :
    (!readAt i true s && !readAt i false s && f.run s) =
      (RealGen.conditional00 i f).strong s ∧
    (readAt i true s && readAt i false s && f.run s) =
      (RealGen.conditional11 i f).strong s := ⟨rfl,rfl⟩

/-- Formal clause products evaluated on the weak section all clear; this lemma
    separates slot evaluation from variable evaluation, including pair variables. -/
theorem lower_four_via_slot_matching (p : List (List α)) (code : α → RealGen n)
    (actualStrong : Tri n → α → Bool) (actualWeak : Bits n → α → Bool) (d : Nat)
    (degree : ∀ q ∈ p, q.length ≤ d)
    (strongEq : ∀ s, evalSrc p (actualStrong s) = true)
    (weakEq : ∀ s, evalSrc p (actualWeak s) = false)
    (strongMatch : ∀ s x, actualStrong s x = (code x).strong s)
    (weakMatch : ∀ s x, actualWeak s x = (code x).weak s) : 4 ≤ d := by
  have h := abstract_ordinary_source_lower p (fun j => (code j).rep)
    (fun s j => (code j).strong s) (fun s j => (code j).weak s) d 2 degree
    (fun j => (code j).bound_two)
    (fun s => by change evalSrc p (fun j => (code j).strong s) = true; rw [← funext (strongMatch s)]; exact strongEq s)
    (fun s => by change evalSrc p (fun j => (code j).weak s) = false; rw [← funext (weakMatch s)]; exact weakEq s)
    (fun s l r j => (code j).agrees_low s l r) (fun s j => (code j).agrees_cross s)
  omega

/-- Typed generator inventory for the 3-CNF section. Top masks retain the
    distinct positive input support; omitted zero-target clauses are zero. -/
inductive ClauseSlot (n : Nat) where
  | plain (f : Factor n)
  | wire (a b : Factor n)
  | guard (a b : Factor n) (k : GuardCase)
  | boolPlain (f : Factor n)
  | boolWire (a b : Factor n)
  | xorPair (i : Fin n) (bothTrue : Bool)
  | weakenedXor (i : Fin n) (bothTrue : Bool) (f : Factor n)
  | leftTop (m : Tri n) (h : 4 ≤ tl m)
  | rightTop (m : Tri n) (h : 5 ≤ tr m)
  | omittedZeroTarget

def ClauseSlot.code : ClauseSlot n → RealGen n
  | .plain f => .linear f
  | .wire a b => .pair a b
  | .xorPair i false => .xor00 i
  | .xorPair i true => .xor11 i
  | .weakenedXor i false f => .conditional00 i f
  | .weakenedXor i true f => .conditional11 i f
  | .leftTop m h => .topL m h
  | .rightTop m h => .topR m h
  | _ => .zero

def ClauseSlot.strong (j : ClauseSlot n) (s : Tri n) : Bool :=
  match j with
  | .plain f => f.run s
  | .wire a b => DerivedWire.run (a,b) s
  | .guard a b k => guardViolation k (a.run s) (b.run s) (DerivedWire.run (a,b) s)
  | .boolPlain f => f.run s && !f.run s
  | .boolWire a b => DerivedWire.run (a,b) s && !DerivedWire.run (a,b) s
  | .xorPair i false => !readAt i true s && !readAt i false s
  | .xorPair i true => readAt i true s && readAt i false s
  | .weakenedXor i false f => !readAt i true s && !readAt i false s && f.run s
  | .weakenedXor i true f => readAt i true s && readAt i false s && f.run s
  | .leftTop m _ | .rightTop m _ => mv m s
  | .omittedZeroTarget => false

def ClauseSlot.weak (j : ClauseSlot n) (s : Bits n) : Bool :=
  match j with
  | .plain f => f.run (cross s)
  | .wire a b => DerivedWire.run (a,b) (cross s)
  | _ => false

theorem ClauseSlot.strong_match (j : ClauseSlot n) (s : Tri n) :
    j.strong s = j.code.strong s := by
  cases j <;> try rfl
  case guard a b k => exact encoded_guard_realization a b k s
  case boolPlain f => exact encoded_boolean_realization _
  case boolWire a b => exact encoded_boolean_realization _
  case xorPair i b => cases b <;> rfl
  case weakenedXor i b f => cases b <;> rfl

theorem ClauseSlot.weak_match (j : ClauseSlot n) (s : Bits n) :
    j.weak s = j.code.weak s := by
  cases j <;> try rfl
  case xorPair i b => cases b <;> rfl
  case weakenedXor i b f => cases b <;> rfl

theorem clause_section_lower_four (p : List (List (ClauseSlot n))) (d : Nat)
    (degree : ∀ q ∈ p, q.length ≤ d)
    (strongEq : ∀ s, evalSrc p (fun j => j.strong s) = true)
    (weakEq : ∀ s, evalSrc p (fun j => j.weak s) = false) : 4 ≤ d :=
  lower_four_via_slot_matching p ClauseSlot.code (fun s j => j.strong s)
    (fun s j => j.weak s) d degree strongEq weakEq
    (fun s j => j.strong_match s) (fun s j => j.weak_match s)

end P06.Tail

/- source: SlotInputs -/
namespace P06.Tail
open P06.Gates

def inputs {n : Nat} : Tri n → List (Fin n × Bool)
  | .nil => []
  | .cons o m =>
    let t := (inputs m).map (fun (i,b) => (i.succ,b))
    match o with
    | none => t
    | some b => (0,b)::t

theorem readAt_fin_zero (b : Bool) (a : Option Bool) (t : Tri n) :
    readAt (0 : Fin (n+1)) b (.cons a t) = (a == some b) := by
  simp [readAt,litAt,mv,selectAt,mv_one]

theorem readAt_fin_succ (i : Fin n) (b : Bool) (a : Option Bool) (t : Tri n) :
    readAt i.succ b (.cons a t) = readAt i b t := by
  rcases i with ⟨i,h⟩
  simp [readAt,litAt,Fin.succ,mv,selectAt]

theorem mv_inputs (m s : Tri n) :
    mv m s = boolProd ((inputs m).map (fun (i,b) => readAt i b s)) := by
  induction m with
  | nil => cases s; rfl
  | cons a m ih =>
    cases s with
    | cons b s =>
      have hl :
        ((inputs m).map (fun (i,b) => (i.succ,b))).map (fun (i,k) => readAt i k (.cons b s)) =
        (inputs m).map (fun (i,k) => readAt i k s) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x _
        obtain ⟨i,k⟩ := x
        exact readAt_fin_succ i k b s
      cases a with
      | none =>
        simp only [mv,selectAt,Bool.true_and,inputs]
        rw [hl,← ih]
      | some x =>
        simp only [mv,selectAt,inputs,List.map_cons,readAt_fin_zero]
        unfold boolProd
        simp only [List.foldr_cons]
        rw [hl]
        exact congrArg (fun t => (b == some x) && t) (ih s)

def booleanF2 : F2Ops Bool where
  z := false
  u := true
  a := xor
  m := (· && ·)
  az := by decide
  aa := by decide
  ac := by decide
  self := by decide
  mu := by decide
  mz := by decide
  ma := by decide
  mc := by decide
  dist := by decide

theorem encoded_top4_inputs (m s : Tri n) (a b c d : Fin n × Bool)
    (h : inputs m = [a,b,c,d]) :
    mv m s = ((readAt a.1 a.2 s && readAt b.1 b.2 s) &&
      (readAt c.1 c.2 s && readAt d.1 d.2 s)) := by
  rcases a with ⟨ia,ba⟩
  rcases b with ⟨ib,bb⟩
  rcases c with ⟨ic,bc⟩
  rcases d with ⟨id,bd⟩
  rw [mv_inputs,h,encoded_top_four]
  simp [boolProd, Bool.and_assoc]

theorem encoded_top5_inputs (m s : Tri n) (a b c d e : Fin n × Bool)
    (h : inputs m = [a,b,c,d,e]) :
    mv m s = ((readAt a.1 a.2 s && readAt b.1 b.2 s) &&
      (readAt c.1 c.2 s && readAt d.1 d.2 s) && readAt e.1 e.2 s) := by
  rcases a with ⟨ia,ba⟩
  rcases b with ⟨ib,bb⟩
  rcases c with ⟨ic,bc⟩
  rcases d with ⟨id,bd⟩
  rcases e with ⟨ie,be⟩
  rw [mv_inputs,h,encoded_top_five]
  simp [boolProd, Bool.and_assoc]

end P06.Tail
/- source: ClauseSyntaxBridge -/
namespace P06.Tail

/-! Actual violation-literal products, before taking ternary sections.
The equations in TopFour/TopFive tie gate pairs to the distinct source mask. -/
inductive WireLit (n : Nat)
  | plain (f : Factor n)
  | product (a b : Factor n) (neg : Bool)
def WireLit.on (w : WireLit n) (s : Tri n) : Bool :=
  match w with
  | .plain f => f.run s
  | .product a b neg => xor neg (a.run s && b.run s)
def direct (a : Fin n × Bool) : Factor n := .var a.1 a.2 false
def anti (a : Fin n × Bool) : Factor n := .var a.1 a.2 true
def pairLit (a b : Fin n × Bool) : WireLit n := .product (direct a) (direct b) false

inductive SyntaxSlot (n : Nat) where
  | plain (f : Factor n)
  | wire (a b : Factor n)
  | guard (a b : Factor n) (k : GuardCase)
  | boolPlain (f : Factor n)
  | boolWire (a b : Factor n)
  | xorPair (i : Fin n) (bothTrue : Bool)
  | weakenedXor (i : Fin n) (bothTrue : Bool) (f : Factor n)
  | leftTop (m : Tri n) (h : 4 ≤ tl m) (a b c d : Fin n × Bool)
      (enc : inputs m = [a,b,c,d])
  | rightTop (m : Tri n) (h : 5 ≤ tr m) (a b c d e : Fin n × Bool)
      (enc : inputs m = [a,b,c,d,e])
  | zeroConstraint

def flipFactor (f : Factor n) : Factor n :=
  match f with
  | .const b => .const (!b)
  | .var i side neg => .var i side (!neg)
theorem flipFactor_on (f : Factor n) (s : Tri n) :
    (flipFactor f).run s = !(f.run s) := by
  cases f with
  | const b => rfl
  | var i side neg =>
    simp only [flipFactor, Factor.run]
    cases neg <;> cases readAt i side s <;> rfl
def xorLits (i : Fin n) (b : Bool) : List (WireLit n) :=
  [.plain (.var i true (!b)), .plain (.var i false (!b))]
def SyntaxSlot.raw : SyntaxSlot n → List (WireLit n)
  | .plain f => [.plain f]
  | .wire a b => [.product a b false]
  | .guard a b .needFirst => [.product a b false,.plain (flipFactor a)]
  | .guard a b .needSecond => [.product a b false,.plain a,.plain (flipFactor b)]
  | .guard a b .sufficient => [.product a b true,.plain a,.plain b]
  | .boolPlain f => [.plain f,.plain (flipFactor f)]
  | .boolWire a b => [.product a b false,.product a b true]
  | .xorPair i t => xorLits i t
  | .weakenedXor i t f => xorLits i t ++ [.plain f]
  | .leftTop _ _ a b c d _ => [pairLit a b, pairLit c d]
  | .rightTop _ _ a b c d e _ => [pairLit a b, pairLit c d,.plain (direct e)]
  | .zeroConstraint => [.plain (.const false)]

def SyntaxSlot.inventory : SyntaxSlot n → ClauseSlot n
  | .plain f => .plain f
  | .wire a b => .wire a b
  | .guard a b k => .guard a b k
  | .boolPlain f => .boolPlain f
  | .boolWire a b => .boolWire a b
  | .xorPair i t => .xorPair i t
  | .weakenedXor i t f => .weakenedXor i t f
  | .leftTop m h _ _ _ _ _ => .leftTop m h
  | .rightTop m h _ _ _ _ _ _ => .rightTop m h
  | .zeroConstraint => .omittedZeroTarget
def SyntaxSlot.isVariable : SyntaxSlot n → Bool
  | .plain _ | .wire .. => true
  | _ => false
def SyntaxSlot.actualStrong (j : SyntaxSlot n) (s : Tri n) : Bool :=
  boolProd (j.raw.map fun l => l.on s)
def SyntaxSlot.actualWeak (j : SyntaxSlot n) (s : Bits n) : Bool :=
  j.isVariable && j.actualStrong (cross s)

private theorem direct_on (i : Fin n × Bool) (s : Tri n) :
    (direct i).run s = readAt i.1 i.2 s := by
  simp [direct,Factor.run]
private theorem directLit_on (i : Fin n × Bool) (s : Tri n) :
    (WireLit.plain (direct i)).on s = readAt i.1 i.2 s := direct_on i s
private theorem pairLit_on (i j : Fin n × Bool) (s : Tri n) :
    (pairLit i j).on s = (readAt i.1 i.2 s && readAt j.1 j.2 s) := by
  simp [pairLit,WireLit.on,direct_on]

theorem SyntaxSlot.strong_match (j : SyntaxSlot n) (s : Tri n) :
    j.actualStrong s = j.inventory.strong s := by
  cases j with
  | leftTop m h a b c d enc =>
    simpa [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,
      ClauseSlot.strong,boolProd,pairLit_on] using (encoded_top4_inputs m s a b c d enc).symm
  | rightTop m h a b c d e enc =>
    simpa [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,
      ClauseSlot.strong,boolProd,pairLit_on,directLit_on,Bool.and_assoc] using (encoded_top5_inputs m s a b c d e enc).symm
  | guard a b k =>
    cases k <;> simp [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,
      ClauseSlot.strong,boolProd,WireLit.on,flipFactor_on,guardViolation,DerivedWire.run,Bool.and_assoc]
  | xorPair i b =>
    cases b <;> simp [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,
      ClauseSlot.strong,xorLits,boolProd,WireLit.on,Factor.run]
  | weakenedXor i b f =>
    cases b <;> simp [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,
      ClauseSlot.strong,xorLits,boolProd,WireLit.on,Factor.run,Bool.and_assoc]
  | boolPlain f =>
    simp only [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,List.map_cons,
      List.map_nil,ClauseSlot.strong,boolProd,List.foldr_cons,List.foldr_nil,WireLit.on,
      Bool.and_true,flipFactor_on]
  | _ =>
    simp [SyntaxSlot.actualStrong,SyntaxSlot.raw,SyntaxSlot.inventory,
      ClauseSlot.strong,boolProd,WireLit.on,Factor.run,DerivedWire.run]
theorem SyntaxSlot.weak_match (j : SyntaxSlot n) (s : Bits n) :
    j.actualWeak s = j.inventory.weak s := by
  cases j <;> simp only [SyntaxSlot.actualWeak,SyntaxSlot.strong_match,SyntaxSlot.isVariable,
    SyntaxSlot.inventory,ClauseSlot.strong,ClauseSlot.weak,Bool.true_and,Bool.false_and]

theorem lower_four_actual_syntax (p : List (List α)) (reg : α → SyntaxSlot n)
    (d : Nat) (degree : ∀ q ∈ p,q.length ≤ d)
    (strongEq : ∀ s, evalSrc p (fun x => (reg x).actualStrong s) = true)
    (weakEq : ∀ s, evalSrc p (fun x => (reg x).actualWeak s) = false) : 4 ≤ d := by
  apply lower_four_via_slot_matching p (fun x => (reg x).inventory.code)
    (fun s x => (reg x).actualStrong s) (fun s x => (reg x).actualWeak s) d degree strongEq weakEq
  · intro s x
    rw [SyntaxSlot.strong_match,ClauseSlot.strong_match]
  · intro s x
    rw [SyntaxSlot.weak_match,ClauseSlot.weak_match]

end P06.Tail
/- source: RegistryNumeric -/
namespace P06.Tail

/-! A numeric registry uses arbitrary variable names for inputs/gates, and signed
literals for actual violations. Check local syntax equality once, not 3^n traces. -/
def tagged (name : Fin q → WireLit n) (lit : Fin q × Bool) : WireLit n :=
  match name lit.1 with
  | .plain f => .plain (if lit.2 then flipFactor f else f)
  | .product a b b₀ => .product a b (xor lit.2 b₀)
theorem tagged_on (name : Fin q → WireLit n) (lit : Fin q × Bool) (s : Tri n) :
    (tagged name lit).on s = xor lit.2 ((name lit.1).on s) := by
  rcases lit with ⟨i,b⟩
  cases hb : b <;> cases h : name i with
  | plain f => simp [tagged,h,WireLit.on,flipFactor_on]
  | product a c neg =>
      simp only [tagged,h,WireLit.on]
      cases neg <;> cases a.run s <;> cases c.run s <;> rfl

def rawNumeric (name : Fin q → WireLit n) (s : Tri n) (clause : List (Fin q × Bool)) : Bool :=
  boolProd (clause.map fun i => xor i.2 ((name i.1).on s))
theorem rawNumeric_eq (name : Fin q → WireLit n) (s : Tri n) (clause : List (Fin q × Bool)) :
    rawNumeric name s clause = boolProd ((clause.map (tagged name)).map fun l => l.on s) := by
  simp only [rawNumeric,List.map_map,Function.comp_def,tagged_on]

def varSyntax (w : WireLit n) : SyntaxSlot n :=
  match w with
  | .plain f => .plain f
  | .product a b false => .wire a b
  | .product _ _ true => .zeroConstraint
def boolSyntax (w : WireLit n) : SyntaxSlot n :=
  match w with
  | .plain f => .boolPlain f
  | .product a b _ => .boolWire a b
def validName (w : WireLit n) : Prop :=
  match w with
  | .plain _ | .product _ _ false => True
  | .product _ _ true => False
theorem varSyntax_strong (w : WireLit n) (h : validName w) (s : Tri n) :
    (varSyntax w).actualStrong s = w.on s := by
  cases w with
  | plain f => simp [varSyntax,SyntaxSlot.actualStrong,SyntaxSlot.raw,boolProd,WireLit.on]
  | product a b t =>
    cases t
    · simp [varSyntax,SyntaxSlot.actualStrong,SyntaxSlot.raw,boolProd,WireLit.on]
    · contradiction

theorem varSyntax_weak (w : WireLit n) (h : validName w) (s : Bits n) :
    (varSyntax w).actualWeak s = w.on (cross s) := by
  simp only [SyntaxSlot.actualWeak,varSyntax_strong w h]
  cases w with
  | plain f => rfl
  | product a b t =>
    cases t
    · rfl
    · contradiction

theorem boolSyntax_strong (w : WireLit n) (s : Tri n) :
    (boolSyntax w).actualStrong s = (w.on s && !w.on s) := by
  rw [encoded_boolean_realization]
  cases w <;> simp [boolSyntax,SyntaxSlot.strong_match,SyntaxSlot.inventory,ClauseSlot.strong]
theorem boolSyntax_weak (w : WireLit n) (s : Bits n) :
    (boolSyntax w).actualWeak s = false := by
  cases w <;> rfl

def regSyntax (names : Fin q → WireLit n) (classes : Fin m → SyntaxSlot n) (i : RegistryId q m) :
    SyntaxSlot n :=
  match i with
  | .var j => varSyntax (names j)
  | .bool j => boolSyntax (names j)
  | .slot j => classes j

def regStrong (names : Fin q → WireLit n) (clauses : Fin m → List (Fin q × Bool))
    (s : Tri n) (i : RegistryId q m) : Bool :=
  match i with
  | .var j => (names j).on s
  | .bool j => ((names j).on s && !(names j).on s)
  | .slot j => rawNumeric names s (clauses j)

def regWeak (names : Fin q → WireLit n)
    (s : Bits n) (i : RegistryId q m) : Bool :=
  match i with
  | .var j => (names j).on (cross s)
  | _ => false

theorem lower_four_numeric_registry
    (names : Fin q → WireLit n) (clauses : Fin m → List (Fin q × Bool))
    (classes : Fin m → SyntaxSlot n)
    (namesGood : ∀ i, validName (names i))
    (slotsGood : ∀ j, (classes j).isVariable = false
       ∧ (clauses j).map (tagged names) = (classes j).raw)
    (p : List (List (RegistryId q m))) (d : Nat)
    (degree : ∀ w ∈ p, w.length ≤ d)
    (strong : ∀ s, evalSrc p (regStrong names clauses s) = true)
    (weak : ∀ s, evalSrc p (regWeak names s) = false) : 4 ≤ d := by
  have hs (s : Tri n) (i : RegistryId q m) :
      (regSyntax names classes i).actualStrong s = regStrong names clauses s i := by
    cases i with
    | var j => exact varSyntax_strong _ (namesGood j) s
    | bool j => exact boolSyntax_strong _ s
    | slot j =>
      simp only [regSyntax,regStrong,SyntaxSlot.actualStrong,rawNumeric_eq]
      rw [(slotsGood j).2]
  have hw (s : Bits n) (i : RegistryId q m) :
      (regSyntax names classes i).actualWeak s = regWeak names s i := by
    cases i with
    | var j => exact varSyntax_weak _ (namesGood j) s
    | bool j => exact boolSyntax_weak _ s
    | slot j =>
      simp only [regSyntax,regWeak,SyntaxSlot.actualWeak,(slotsGood j).1,Bool.false_and]
  refine lower_four_actual_syntax p (regSyntax names classes) d degree (fun s => ?_) (fun s => ?_)
  · rw [funext (hs s)]
    exact strong s
  · rw [funext (hw s)]
    exact weak s
end P06.Tail
/- source: RegistryOrdinary -/
namespace P06.Tail
open P06.Gates P06.Template

theorem strongOrd_section (names : Fin q → WireLit n)
    (clauses : Fin m → List (Fin q × Bool)) (s : Tri n) (i : RegistryId q m) :
    strongOrd booleanF2 clauses (fun j => (names j).on s) i = regStrong names clauses s i := by
  cases i with
  | var j => rfl
  | bool j => cases h : (names j).on s <;> simp [strongOrd,regStrong,booleanF2,h]
  | slot j =>
    simp only [strongOrd,regStrong,rawNumeric,boolProd]
    congr 1
    apply List.map_congr_left
    intro x _
    rcases x with ⟨k,t⟩
    cases t <;> simp [f2Lit,booleanF2]

theorem weakOrd_section (names : Fin q → WireLit n) (s : Bits n) (i : RegistryId q m) :
    weakOrd booleanF2 (fun j => (names j).on (cross s)) i = regWeak names s i := by
  cases i <;> rfl

theorem certificate_eval_section (g : RegistryId q m → Bool)
    (p : List (List (RegistryId q m))) : certEval booleanF2 g p = evalSrc p g := rfl

/- A universal polynomial-ring identity in particular holds under the Boolean
   specialization.  Boolean specialization is used only for the lower bound,
   not to certify either universal identity. -/
theorem lower_four_ordinary_registry
    (names : Fin q → WireLit n)
    (clauses : Fin m → List (Fin q × Bool))
    (classes : Fin m → SyntaxSlot n)
    (namesGood : ∀ i, validName (names i))
    (slotsGood : ∀ j, (classes j).isVariable = false
       ∧ (clauses j).map (tagged names) = (classes j).raw)
    (p : List (List (RegistryId q m))) (d : Nat)
    (degree : ∀ w ∈ p,w.length ≤ d)
    (strong : ∀ (R : Type) (o : F2Ops R) (e : Fin q → R),
        certEval o (strongOrd o clauses e) p = o.u)
    (weak : ∀ (R : Type) (o : F2Ops R) (e : Fin q → R),
        certEval o (weakOrd o e) p = o.z) : 4 ≤ d := by
  refine lower_four_numeric_registry names clauses classes namesGood slotsGood p d degree ?_ ?_
  · intro s
    have h := strong Bool booleanF2 (fun j => (names j).on s)
    rw [funext (strongOrd_section names clauses s),certificate_eval_section] at h
    exact h
  · intro s
    have h := weak Bool booleanF2 (fun j => (names j).on (cross s))
    rw [funext (weakOrd_section names s),certificate_eval_section] at h
    exact h
end P06.Tail
/- source: OriginalNumeric -/
namespace P06.Tail
open P06.Gates

/-- Original clause shapes use distinct positive coordinate masks, or the two
opposite XOR violations.  No auxiliary gate is admitted in this source type. -/
inductive OrigSlot (n : Nat) where
  | xorPair (i : Fin n) (bothTrue : Bool)
  | leftTop (m : Tri n) (h : 4 ≤ tl m)
  | rightTop (m : Tri n) (h : 5 ≤ tr m)
  | omittedZeroTarget

def OrigSlot.shape : OrigSlot n → RealGen n
  | .xorPair i false => .xor00 i
  | .xorPair i true => .xor11 i
  | .leftTop m h => .topL m h
  | .rightTop m h => .topR m h
  | .omittedZeroTarget => .zero
def plainMask (m : Tri n) : List (WireLit n) :=
  (inputs m).map (fun i => .plain (direct i))
def OrigSlot.raw : OrigSlot n → List (WireLit n)
  | .xorPair i t => xorLits i t
  | .leftTop m _ | .rightTop m _ => plainMask m
  | .omittedZeroTarget => [.plain (.const false)]

private theorem mask_matches (m s : Tri n) :
    boolProd ((plainMask m).map fun w => w.on s) = mv m s := by
  rw [mv_inputs]
  unfold plainMask
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  rcases x with ⟨i,b⟩
  simp [WireLit.on,direct,Factor.run]

theorem OrigSlot.matches (c : OrigSlot n) (s : Tri n) :
    boolProd (c.raw.map (fun w => w.on s)) = c.shape.strong s := by
  cases c with
  | xorPair i b =>
    cases b <;> simp [OrigSlot.raw,OrigSlot.shape,xorLits,boolProd,WireLit.on,Factor.run,RealGen.strong,xor00Value,xor11Value]
  | leftTop m h => exact mask_matches m s
  | rightTop m h => exact mask_matches m s
  | omittedZeroTarget => rfl

def origCode (names : Fin q → Factor n) (spec : Fin m → OrigSlot n)
    (j : RegistryId q m) : RealGen n :=
  match j with
  | .var i => .linear (names i)
  | .bool _ => .zero
  | .slot i => (spec i).shape

theorem origCode_original (names : Fin q → Factor n) (spec : Fin m → OrigSlot n)
    (j : RegistryId q m) : (origCode names spec j).original := by
  cases j with
  | var i => trivial
  | bool i => trivial
  | slot i =>
    change (spec i).shape.original
    cases spec i with
    | xorPair i b => cases b <;> trivial
    | _ => trivial

theorem lower_eight_ordinary_registry
    (names : Fin q → Factor n)
    (clauses : Fin m → List (Fin q × Bool)) (spec : Fin m → OrigSlot n)
    (good : ∀ j, (clauses j).map (tagged (fun i => .plain (names i))) = (spec j).raw)
    (p : List (List (RegistryId q m))) (d : Nat)
    (degree : ∀ w ∈ p,w.length ≤ d)
    (strong : ∀ (R : Type) (o : F2Ops R) (e : Fin q → R),
        certEval o (strongOrd o clauses e) p = o.u)
    (weak : ∀ (R : Type) (o : F2Ops R) (e : Fin q → R),
        certEval o (weakOrd o e) p = o.z) : 8 ≤ d := by
  have hs (s : Tri n) (j : RegistryId q m) :
      regStrong (fun i => .plain (names i)) clauses s j = (origCode names spec j).strong s := by
    cases j with
    | var i => rfl
    | bool i => exact encoded_boolean_realization _
    | slot i =>
      simp only [regStrong,origCode,rawNumeric_eq,good]
      exact OrigSlot.matches _ _
  have hw (s : Bits n) (j : RegistryId q m) :
      regWeak (fun i => .plain (names i)) s j = (origCode names spec j).weak s := by
    cases j with
    | var i => rfl
    | bool i => rfl
    | slot i =>
      change false = (spec i).shape.weak s
      cases spec i with
      | xorPair i b => cases b <;> rfl
      | _ => rfl
  refine encoded_section_lower_eight p (origCode names spec) d (origCode_original names spec) degree ?_ ?_
  · intro s
    have h := strong Bool booleanF2 (fun j => (WireLit.plain (names j)).on s)
    rw [funext (strongOrd_section (fun i => .plain (names i)) clauses s),
      certificate_eval_section,funext (hs s)] at h
    exact h
  · intro s
    have h := weak Bool booleanF2 (fun j => (WireLit.plain (names j)).on (cross s))
    rw [funext (weakOrd_section (fun i => .plain (names i)) s),
      certificate_eval_section,funext (hw s)] at h
    exact h
end P06.Tail
namespace P06.Tail.FixedNumericLower
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
deriving instance DecidableEq for Factor
deriving instance DecidableEq for WireLit
instance nameDec (w : WireLit n) : Decidable (validName w) := by
  cases w with
  | plain f => exact isTrue trivial
  | product a b t => cases t <;> first | exact isTrue trivial | exact isFalse (fun h => h)
def names (i : Fin 86) : WireLit 8 := (if i.val < 43 then (if i.val < 21 then (if i.val < 10 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then (.plain (.var 0 true false)) else (.plain (.var 1 true false))) else (if i.val < 3 then (.plain (.var 2 true false)) else (if i.val < 4 then (.plain (.var 3 true false)) else (.plain (.var 4 true false))))) else (if i.val < 7 then (if i.val < 6 then (.plain (.var 5 true false)) else (.plain (.var 6 true false))) else (if i.val < 8 then (.plain (.var 7 true false)) else (if i.val < 9 then (.plain (.var 0 false false)) else (.plain (.var 1 false false)))))) else (if i.val < 15 then (if i.val < 12 then (if i.val < 11 then (.plain (.var 2 false false)) else (.plain (.var 3 false false))) else (if i.val < 13 then (.plain (.var 4 false false)) else (if i.val < 14 then (.plain (.var 5 false false)) else (.plain (.var 6 false false))))) else (if i.val < 18 then (if i.val < 16 then (.plain (.var 7 false false)) else (if i.val < 17 then (.product (.var 0 true false) (.var 1 true false) false) else (.product (.var 2 true false) (.var 3 true false) false))) else (if i.val < 19 then (.product (.var 2 true false) (.var 4 true false) false) else (if i.val < 20 then (.product (.var 2 true false) (.var 5 true false) false) else (.product (.var 2 true false) (.var 6 true false) false)))))) else (if i.val < 32 then (if i.val < 26 then (if i.val < 23 then (if i.val < 22 then (.product (.var 2 true false) (.var 7 true false) false) else (.product (.var 3 true false) (.var 4 true false) false)) else (if i.val < 24 then (.product (.var 3 true false) (.var 5 true false) false) else (if i.val < 25 then (.product (.var 3 true false) (.var 6 true false) false) else (.product (.var 3 true false) (.var 7 true false) false)))) else (if i.val < 29 then (if i.val < 27 then (.product (.var 4 true false) (.var 5 true false) false) else (if i.val < 28 then (.product (.var 4 true false) (.var 6 true false) false) else (.product (.var 4 true false) (.var 7 true false) false))) else (if i.val < 30 then (.product (.var 5 true false) (.var 6 true false) false) else (if i.val < 31 then (.product (.var 5 true false) (.var 7 true false) false) else (.product (.var 6 true false) (.var 7 true false) false))))) else (if i.val < 37 then (if i.val < 34 then (if i.val < 33 then (.product (.var 0 true false) (.var 2 true false) false) else (.product (.var 0 true false) (.var 3 true false) false)) else (if i.val < 35 then (.product (.var 0 true false) (.var 4 true false) false) else (if i.val < 36 then (.product (.var 0 true false) (.var 5 true false) false) else (.product (.var 1 true false) (.var 2 true false) false)))) else (if i.val < 40 then (if i.val < 38 then (.product (.var 1 true false) (.var 3 true false) false) else (if i.val < 39 then (.product (.var 1 true false) (.var 4 true false) false) else (.product (.var 1 true false) (.var 5 true false) false))) else (if i.val < 41 then (.product (.var 0 false false) (.var 1 false false) false) else (if i.val < 42 then (.product (.var 2 false false) (.var 3 false false) false) else (.product (.var 2 false false) (.var 4 false false) false))))))) else (if i.val < 64 then (if i.val < 53 then (if i.val < 48 then (if i.val < 45 then (if i.val < 44 then (.product (.var 2 false false) (.var 5 false false) false) else (.product (.var 2 false false) (.var 6 false false) false)) else (if i.val < 46 then (.product (.var 3 false false) (.var 4 false false) false) else (if i.val < 47 then (.product (.var 3 false false) (.var 5 false false) false) else (.product (.var 3 false false) (.var 6 false false) false)))) else (if i.val < 50 then (if i.val < 49 then (.product (.var 4 false false) (.var 5 false false) false) else (.product (.var 4 false false) (.var 6 false false) false)) else (if i.val < 51 then (.product (.var 5 false false) (.var 6 false false) false) else (if i.val < 52 then (.product (.var 0 false false) (.var 2 false false) false) else (.product (.var 0 false false) (.var 3 false false) false))))) else (if i.val < 58 then (if i.val < 55 then (if i.val < 54 then (.product (.var 0 false false) (.var 4 false false) false) else (.product (.var 1 false false) (.var 2 false false) false)) else (if i.val < 56 then (.product (.var 1 false false) (.var 3 false false) false) else (if i.val < 57 then (.product (.var 1 false false) (.var 4 false false) false) else (.product (.var 4 false false) (.var 7 false false) false)))) else (if i.val < 61 then (if i.val < 59 then (.product (.var 5 false false) (.var 7 false false) false) else (if i.val < 60 then (.product (.var 6 false false) (.var 7 false false) false) else (.product (.var 1 true true) (.var 3 false false) false))) else (if i.val < 62 then (.product (.var 1 true true) (.var 2 true true) false) else (if i.val < 63 then (.product (.var 1 true true) (.var 4 false false) false) else (.product (.var 1 true true) (.var 5 false false) false)))))) else (if i.val < 75 then (if i.val < 69 then (if i.val < 66 then (if i.val < 65 then (.product (.var 1 true true) (.var 6 false false) false) else (.product (.var 1 true true) (.var 3 true true) false)) else (if i.val < 67 then (.product (.var 1 true true) (.var 4 true true) false) else (if i.val < 68 then (.product (.var 1 true true) (.var 5 true true) false) else (.product (.var 2 true true) (.var 4 false false) false)))) else (if i.val < 72 then (if i.val < 70 then (.product (.var 2 true true) (.var 3 true true) false) else (if i.val < 71 then (.product (.var 2 true true) (.var 5 false false) false) else (.product (.var 2 true true) (.var 6 false false) false))) else (if i.val < 73 then (.product (.var 2 true true) (.var 4 true true) false) else (if i.val < 74 then (.product (.var 2 true true) (.var 5 true true) false) else (.product (.var 3 true true) (.var 5 false false) false))))) else (if i.val < 80 then (if i.val < 77 then (if i.val < 76 then (.product (.var 3 true true) (.var 4 true true) false) else (.product (.var 3 true true) (.var 6 false false) false)) else (if i.val < 78 then (.product (.var 3 true true) (.var 5 true true) false) else (if i.val < 79 then (.product (.var 4 true true) (.var 6 false false) false) else (.product (.var 4 true true) (.var 5 true true) false)))) else (if i.val < 83 then (if i.val < 81 then (.product (.var 3 true true) (.var 7 false false) false) else (if i.val < 82 then (.product (.var 3 true true) (.var 6 true true) false) else (.product (.var 4 true true) (.var 7 false false) false))) else (if i.val < 84 then (.product (.var 4 true true) (.var 6 true true) false) else (if i.val < 85 then (.product (.var 5 true true) (.var 7 false false) false) else (.product (.var 5 true true) (.var 6 true true) false))))))))
def classes (j : Fin 416) : SyntaxSlot 8 := (if j.val < 208 then (if j.val < 104 then (if j.val < 52 then (if j.val < 26 then (if j.val < 13 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (.guard (.var 0 true false) (.var 1 true false) .needFirst) else (if j.val < 2 then (.guard (.var 0 true false) (.var 1 true false) .needSecond) else (.guard (.var 0 true false) (.var 1 true false) .sufficient))) else (if j.val < 4 then (.guard (.var 2 true false) (.var 3 true false) .needFirst) else (if j.val < 5 then (.guard (.var 2 true false) (.var 3 true false) .needSecond) else (.guard (.var 2 true false) (.var 3 true false) .sufficient)))) else (if j.val < 9 then (if j.val < 7 then (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (2,true) (3,true) rfl) else (if j.val < 8 then (.guard (.var 2 true false) (.var 4 true false) .needFirst) else (.guard (.var 2 true false) (.var 4 true false) .needSecond))) else (if j.val < 11 then (if j.val < 10 then (.guard (.var 2 true false) (.var 4 true false) .sufficient) else (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (2,true) (4,true) rfl)) else (if j.val < 12 then (.guard (.var 2 true false) (.var 5 true false) .needFirst) else (.guard (.var 2 true false) (.var 5 true false) .needSecond))))) else (if j.val < 19 then (if j.val < 16 then (if j.val < 14 then (.guard (.var 2 true false) (.var 5 true false) .sufficient) else (if j.val < 15 then (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (2,true) (5,true) rfl) else (.guard (.var 2 true false) (.var 6 true false) .needFirst))) else (if j.val < 17 then (.guard (.var 2 true false) (.var 6 true false) .needSecond) else (if j.val < 18 then (.guard (.var 2 true false) (.var 6 true false) .sufficient) else (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (2,true) (6,true) rfl)))) else (if j.val < 22 then (if j.val < 20 then (.guard (.var 2 true false) (.var 7 true false) .needFirst) else (if j.val < 21 then (.guard (.var 2 true false) (.var 7 true false) .needSecond) else (.guard (.var 2 true false) (.var 7 true false) .sufficient))) else (if j.val < 24 then (if j.val < 23 then (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (1,true) (2,true) (7,true) rfl) else (.guard (.var 3 true false) (.var 4 true false) .needFirst)) else (if j.val < 25 then (.guard (.var 3 true false) (.var 4 true false) .needSecond) else (.guard (.var 3 true false) (.var 4 true false) .sufficient)))))) else (if j.val < 39 then (if j.val < 32 then (if j.val < 29 then (if j.val < 27 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (3,true) (4,true) rfl) else (if j.val < 28 then (.guard (.var 3 true false) (.var 5 true false) .needFirst) else (.guard (.var 3 true false) (.var 5 true false) .needSecond))) else (if j.val < 30 then (.guard (.var 3 true false) (.var 5 true false) .sufficient) else (if j.val < 31 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (3,true) (5,true) rfl) else (.guard (.var 3 true false) (.var 6 true false) .needFirst)))) else (if j.val < 35 then (if j.val < 33 then (.guard (.var 3 true false) (.var 6 true false) .needSecond) else (if j.val < 34 then (.guard (.var 3 true false) (.var 6 true false) .sufficient) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (3,true) (6,true) rfl))) else (if j.val < 37 then (if j.val < 36 then (.guard (.var 3 true false) (.var 7 true false) .needFirst) else (.guard (.var 3 true false) (.var 7 true false) .needSecond)) else (if j.val < 38 then (.guard (.var 3 true false) (.var 7 true false) .sufficient) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (1,true) (3,true) (7,true) rfl))))) else (if j.val < 45 then (if j.val < 42 then (if j.val < 40 then (.guard (.var 4 true false) (.var 5 true false) .needFirst) else (if j.val < 41 then (.guard (.var 4 true false) (.var 5 true false) .needSecond) else (.guard (.var 4 true false) (.var 5 true false) .sufficient))) else (if j.val < 43 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (4,true) (5,true) rfl) else (if j.val < 44 then (.guard (.var 4 true false) (.var 6 true false) .needFirst) else (.guard (.var 4 true false) (.var 6 true false) .needSecond)))) else (if j.val < 48 then (if j.val < 46 then (.guard (.var 4 true false) (.var 6 true false) .sufficient) else (if j.val < 47 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (4,true) (6,true) rfl) else (.guard (.var 4 true false) (.var 7 true false) .needFirst))) else (if j.val < 50 then (if j.val < 49 then (.guard (.var 4 true false) (.var 7 true false) .needSecond) else (.guard (.var 4 true false) (.var 7 true false) .sufficient)) else (if j.val < 51 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (1,true) (4,true) (7,true) rfl) else (.guard (.var 5 true false) (.var 6 true false) .needFirst))))))) else (if j.val < 78 then (if j.val < 65 then (if j.val < 58 then (if j.val < 55 then (if j.val < 53 then (.guard (.var 5 true false) (.var 6 true false) .needSecond) else (if j.val < 54 then (.guard (.var 5 true false) (.var 6 true false) .sufficient) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (1,true) (5,true) (6,true) rfl))) else (if j.val < 56 then (.guard (.var 5 true false) (.var 7 true false) .needFirst) else (if j.val < 57 then (.guard (.var 5 true false) (.var 7 true false) .needSecond) else (.guard (.var 5 true false) (.var 7 true false) .sufficient)))) else (if j.val < 61 then (if j.val < 59 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (1,true) (5,true) (7,true) rfl) else (if j.val < 60 then (.guard (.var 6 true false) (.var 7 true false) .needFirst) else (.guard (.var 6 true false) (.var 7 true false) .needSecond))) else (if j.val < 63 then (if j.val < 62 then (.guard (.var 6 true false) (.var 7 true false) .sufficient) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (0,true) (1,true) (6,true) (7,true) rfl)) else (if j.val < 64 then (.guard (.var 0 true false) (.var 2 true false) .needFirst) else (.guard (.var 0 true false) (.var 2 true false) .needSecond))))) else (if j.val < 71 then (if j.val < 68 then (if j.val < 66 then (.guard (.var 0 true false) (.var 2 true false) .sufficient) else (if j.val < 67 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (2,true) (3,true) (4,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (2,true) (3,true) (5,true) rfl))) else (if j.val < 69 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (2,true) (3,true) (6,true) rfl) else (if j.val < 70 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (2,true) (3,true) (7,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (2,true) (4,true) (5,true) rfl)))) else (if j.val < 74 then (if j.val < 72 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (2,true) (4,true) (6,true) rfl) else (if j.val < 73 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (2,true) (4,true) (7,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (2,true) (5,true) (6,true) rfl))) else (if j.val < 76 then (if j.val < 75 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (2,true) (5,true) (7,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (0,true) (2,true) (6,true) (7,true) rfl)) else (if j.val < 77 then (.guard (.var 0 true false) (.var 3 true false) .needFirst) else (.guard (.var 0 true false) (.var 3 true false) .needSecond)))))) else (if j.val < 91 then (if j.val < 84 then (if j.val < 81 then (if j.val < 79 then (.guard (.var 0 true false) (.var 3 true false) .sufficient) else (if j.val < 80 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (0,true) (3,true) (4,true) (5,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (3,true) (4,true) (6,true) rfl))) else (if j.val < 82 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (3,true) (4,true) (7,true) rfl) else (if j.val < 83 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (3,true) (5,true) (6,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (3,true) (5,true) (7,true) rfl)))) else (if j.val < 87 then (if j.val < 85 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (0,true) (3,true) (6,true) (7,true) rfl) else (if j.val < 86 then (.guard (.var 0 true false) (.var 4 true false) .needFirst) else (.guard (.var 0 true false) (.var 4 true false) .needSecond))) else (if j.val < 89 then (if j.val < 88 then (.guard (.var 0 true false) (.var 4 true false) .sufficient) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (0,true) (4,true) (5,true) (6,true) rfl)) else (if j.val < 90 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (0,true) (4,true) (5,true) (7,true) rfl) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (0,true) (4,true) (6,true) (7,true) rfl))))) else (if j.val < 97 then (if j.val < 94 then (if j.val < 92 then (.guard (.var 0 true false) (.var 5 true false) .needFirst) else (if j.val < 93 then (.guard (.var 0 true false) (.var 5 true false) .needSecond) else (.guard (.var 0 true false) (.var 5 true false) .sufficient))) else (if j.val < 95 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (0,true) (5,true) (6,true) (7,true) rfl) else (if j.val < 96 then (.guard (.var 1 true false) (.var 2 true false) .needFirst) else (.guard (.var 1 true false) (.var 2 true false) .needSecond)))) else (if j.val < 100 then (if j.val < 98 then (.guard (.var 1 true false) (.var 2 true false) .sufficient) else (if j.val < 99 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide) (1,true) (2,true) (3,true) (4,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (1,true) (2,true) (3,true) (5,true) rfl))) else (if j.val < 102 then (if j.val < 101 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (1,true) (2,true) (3,true) (6,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (1,true) (2,true) (3,true) (7,true) rfl)) else (if j.val < 103 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (1,true) (2,true) (4,true) (5,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (1,true) (2,true) (4,true) (6,true) rfl)))))))) else (if j.val < 156 then (if j.val < 130 then (if j.val < 117 then (if j.val < 110 then (if j.val < 107 then (if j.val < 105 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (1,true) (2,true) (4,true) (7,true) rfl) else (if j.val < 106 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (1,true) (2,true) (5,true) (6,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (1,true) (2,true) (5,true) (7,true) rfl))) else (if j.val < 108 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (1,true) (2,true) (6,true) (7,true) rfl) else (if j.val < 109 then (.guard (.var 1 true false) (.var 3 true false) .needFirst) else (.guard (.var 1 true false) (.var 3 true false) .needSecond)))) else (if j.val < 113 then (if j.val < 111 then (.guard (.var 1 true false) (.var 3 true false) .sufficient) else (if j.val < 112 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (1,true) (3,true) (4,true) (5,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (1,true) (3,true) (4,true) (6,true) rfl))) else (if j.val < 115 then (if j.val < 114 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (1,true) (3,true) (4,true) (7,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (1,true) (3,true) (5,true) (6,true) rfl)) else (if j.val < 116 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (1,true) (3,true) (5,true) (7,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (1,true) (3,true) (6,true) (7,true) rfl))))) else (if j.val < 123 then (if j.val < 120 then (if j.val < 118 then (.guard (.var 1 true false) (.var 4 true false) .needFirst) else (if j.val < 119 then (.guard (.var 1 true false) (.var 4 true false) .needSecond) else (.guard (.var 1 true false) (.var 4 true false) .sufficient))) else (if j.val < 121 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (1,true) (4,true) (5,true) (6,true) rfl) else (if j.val < 122 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (1,true) (4,true) (5,true) (7,true) rfl) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (1,true) (4,true) (6,true) (7,true) rfl)))) else (if j.val < 126 then (if j.val < 124 then (.guard (.var 1 true false) (.var 5 true false) .needFirst) else (if j.val < 125 then (.guard (.var 1 true false) (.var 5 true false) .needSecond) else (.guard (.var 1 true false) (.var 5 true false) .sufficient))) else (if j.val < 128 then (if j.val < 127 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (1,true) (5,true) (6,true) (7,true) rfl) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide) (2,true) (3,true) (4,true) (5,true) rfl)) else (if j.val < 129 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide) (2,true) (3,true) (4,true) (6,true) rfl) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide) (2,true) (3,true) (4,true) (7,true) rfl)))))) else (if j.val < 143 then (if j.val < 136 then (if j.val < 133 then (if j.val < 131 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (2,true) (3,true) (5,true) (6,true) rfl) else (if j.val < 132 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (2,true) (3,true) (5,true) (7,true) rfl) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (2,true) (3,true) (6,true) (7,true) rfl))) else (if j.val < 134 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (2,true) (4,true) (5,true) (6,true) rfl) else (if j.val < 135 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (2,true) (4,true) (5,true) (7,true) rfl) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (2,true) (4,true) (6,true) (7,true) rfl)))) else (if j.val < 139 then (if j.val < 137 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (2,true) (5,true) (6,true) (7,true) rfl) else (if j.val < 138 then (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide) (3,true) (4,true) (5,true) (6,true) rfl) else (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide) (3,true) (4,true) (5,true) (7,true) rfl))) else (if j.val < 141 then (if j.val < 140 then (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (3,true) (4,true) (6,true) (7,true) rfl) else (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (3,true) (5,true) (6,true) (7,true) rfl)) else (if j.val < 142 then (.leftTop (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide) (4,true) (5,true) (6,true) (7,true) rfl) else (.guard (.var 0 false false) (.var 1 false false) .needFirst))))) else (if j.val < 149 then (if j.val < 146 then (if j.val < 144 then (.guard (.var 0 false false) (.var 1 false false) .needSecond) else (if j.val < 145 then (.guard (.var 0 false false) (.var 1 false false) .sufficient) else (.guard (.var 2 false false) (.var 3 false false) .needFirst))) else (if j.val < 147 then (.guard (.var 2 false false) (.var 3 false false) .needSecond) else (if j.val < 148 then (.guard (.var 2 false false) (.var 3 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (3,false) (4,false) rfl)))) else (if j.val < 152 then (if j.val < 150 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (3,false) (5,false) rfl) else (if j.val < 151 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (3,false) (6,false) rfl) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (3,false) (7,false) rfl))) else (if j.val < 154 then (if j.val < 153 then (.guard (.var 2 false false) (.var 4 false false) .needFirst) else (.guard (.var 2 false false) (.var 4 false false) .needSecond)) else (if j.val < 155 then (.guard (.var 2 false false) (.var 4 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (4,false) (5,false) rfl))))))) else (if j.val < 182 then (if j.val < 169 then (if j.val < 162 then (if j.val < 159 then (if j.val < 157 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (4,false) (6,false) rfl) else (if j.val < 158 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (4,false) (7,false) rfl) else (.guard (.var 2 false false) (.var 5 false false) .needFirst))) else (if j.val < 160 then (.guard (.var 2 false false) (.var 5 false false) .needSecond) else (if j.val < 161 then (.guard (.var 2 false false) (.var 5 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (5,false) (6,false) rfl)))) else (if j.val < 165 then (if j.val < 163 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (5,false) (7,false) rfl) else (if j.val < 164 then (.guard (.var 2 false false) (.var 6 false false) .needFirst) else (.guard (.var 2 false false) (.var 6 false false) .needSecond))) else (if j.val < 167 then (if j.val < 166 then (.guard (.var 2 false false) (.var 6 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (2,false) (6,false) (7,false) rfl)) else (if j.val < 168 then (.guard (.var 3 false false) (.var 4 false false) .needFirst) else (.guard (.var 3 false false) (.var 4 false false) .needSecond))))) else (if j.val < 175 then (if j.val < 172 then (if j.val < 170 then (.guard (.var 3 false false) (.var 4 false false) .sufficient) else (if j.val < 171 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (3,false) (4,false) (5,false) rfl) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (3,false) (4,false) (6,false) rfl))) else (if j.val < 173 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (3,false) (4,false) (7,false) rfl) else (if j.val < 174 then (.guard (.var 3 false false) (.var 5 false false) .needFirst) else (.guard (.var 3 false false) (.var 5 false false) .needSecond)))) else (if j.val < 178 then (if j.val < 176 then (.guard (.var 3 false false) (.var 5 false false) .sufficient) else (if j.val < 177 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (3,false) (5,false) (6,false) rfl) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (3,false) (5,false) (7,false) rfl))) else (if j.val < 180 then (if j.val < 179 then (.guard (.var 3 false false) (.var 6 false false) .needFirst) else (.guard (.var 3 false false) (.var 6 false false) .needSecond)) else (if j.val < 181 then (.guard (.var 3 false false) (.var 6 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (3,false) (6,false) (7,false) rfl)))))) else (if j.val < 195 then (if j.val < 188 then (if j.val < 185 then (if j.val < 183 then (.guard (.var 4 false false) (.var 5 false false) .needFirst) else (if j.val < 184 then (.guard (.var 4 false false) (.var 5 false false) .needSecond) else (.guard (.var 4 false false) (.var 5 false false) .sufficient))) else (if j.val < 186 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (1,false) (4,false) (5,false) (6,false) rfl) else (if j.val < 187 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (4,false) (5,false) (7,false) rfl) else (.guard (.var 4 false false) (.var 6 false false) .needFirst)))) else (if j.val < 191 then (if j.val < 189 then (.guard (.var 4 false false) (.var 6 false false) .needSecond) else (if j.val < 190 then (.guard (.var 4 false false) (.var 6 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (4,false) (6,false) (7,false) rfl))) else (if j.val < 193 then (if j.val < 192 then (.guard (.var 5 false false) (.var 6 false false) .needFirst) else (.guard (.var 5 false false) (.var 6 false false) .needSecond)) else (if j.val < 194 then (.guard (.var 5 false false) (.var 6 false false) .sufficient) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (1,false) (5,false) (6,false) (7,false) rfl))))) else (if j.val < 201 then (if j.val < 198 then (if j.val < 196 then (.guard (.var 0 false false) (.var 2 false false) .needFirst) else (if j.val < 197 then (.guard (.var 0 false false) (.var 2 false false) .needSecond) else (.guard (.var 0 false false) (.var 2 false false) .sufficient))) else (if j.val < 199 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide) (0,false) (2,false) (3,false) (4,false) (5,false) rfl) else (if j.val < 200 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (2,false) (3,false) (4,false) (6,false) rfl) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (2,false) (3,false) (4,false) (7,false) rfl)))) else (if j.val < 204 then (if j.val < 202 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (2,false) (3,false) (5,false) (6,false) rfl) else (if j.val < 203 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (2,false) (3,false) (5,false) (7,false) rfl) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (2,false) (3,false) (6,false) (7,false) rfl))) else (if j.val < 206 then (if j.val < 205 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (2,false) (4,false) (5,false) (6,false) rfl) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (2,false) (4,false) (5,false) (7,false) rfl)) else (if j.val < 207 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (2,false) (4,false) (6,false) (7,false) rfl) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (2,false) (5,false) (6,false) (7,false) rfl))))))))) else (if j.val < 312 then (if j.val < 260 then (if j.val < 234 then (if j.val < 221 then (if j.val < 214 then (if j.val < 211 then (if j.val < 209 then (.guard (.var 0 false false) (.var 3 false false) .needFirst) else (if j.val < 210 then (.guard (.var 0 false false) (.var 3 false false) .needSecond) else (.guard (.var 0 false false) (.var 3 false false) .sufficient))) else (if j.val < 212 then (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (0,false) (3,false) (4,false) (5,false) (6,false) rfl) else (if j.val < 213 then (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (0,false) (3,false) (4,false) (5,false) (7,false) rfl) else (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (3,false) (4,false) (6,false) (7,false) rfl)))) else (if j.val < 217 then (if j.val < 215 then (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (3,false) (5,false) (6,false) (7,false) rfl) else (if j.val < 216 then (.guard (.var 0 false false) (.var 4 false false) .needFirst) else (.guard (.var 0 false false) (.var 4 false false) .needSecond))) else (if j.val < 219 then (if j.val < 218 then (.guard (.var 0 false false) (.var 4 false false) .sufficient) else (.rightTop (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (0,false) (4,false) (5,false) (6,false) (7,false) rfl)) else (if j.val < 220 then (.guard (.var 1 false false) (.var 2 false false) .needFirst) else (.guard (.var 1 false false) (.var 2 false false) .needSecond))))) else (if j.val < 227 then (if j.val < 224 then (if j.val < 222 then (.guard (.var 1 false false) (.var 2 false false) .sufficient) else (if j.val < 223 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide) (1,false) (2,false) (3,false) (4,false) (5,false) rfl) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide) (1,false) (2,false) (3,false) (4,false) (6,false) rfl))) else (if j.val < 225 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide) (1,false) (2,false) (3,false) (4,false) (7,false) rfl) else (if j.val < 226 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (1,false) (2,false) (3,false) (5,false) (6,false) rfl) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (1,false) (2,false) (3,false) (5,false) (7,false) rfl)))) else (if j.val < 230 then (if j.val < 228 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (1,false) (2,false) (3,false) (6,false) (7,false) rfl) else (if j.val < 229 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (1,false) (2,false) (4,false) (5,false) (6,false) rfl) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (1,false) (2,false) (4,false) (5,false) (7,false) rfl))) else (if j.val < 232 then (if j.val < 231 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (1,false) (2,false) (4,false) (6,false) (7,false) rfl) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (1,false) (2,false) (5,false) (6,false) (7,false) rfl)) else (if j.val < 233 then (.guard (.var 1 false false) (.var 3 false false) .needFirst) else (.guard (.var 1 false false) (.var 3 false false) .needSecond)))))) else (if j.val < 247 then (if j.val < 240 then (if j.val < 237 then (if j.val < 235 then (.guard (.var 1 false false) (.var 3 false false) .sufficient) else (if j.val < 236 then (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (1,false) (3,false) (4,false) (5,false) (6,false) rfl) else (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (1,false) (3,false) (4,false) (5,false) (7,false) rfl))) else (if j.val < 238 then (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (1,false) (3,false) (4,false) (6,false) (7,false) rfl) else (if j.val < 239 then (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (1,false) (3,false) (5,false) (6,false) (7,false) rfl) else (.guard (.var 1 false false) (.var 4 false false) .needFirst)))) else (if j.val < 243 then (if j.val < 241 then (.guard (.var 1 false false) (.var 4 false false) .needSecond) else (if j.val < 242 then (.guard (.var 1 false false) (.var 4 false false) .sufficient) else (.rightTop (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (1,false) (4,false) (5,false) (6,false) (7,false) rfl))) else (if j.val < 245 then (if j.val < 244 then (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide) (2,false) (3,false) (4,false) (5,false) (6,false) rfl) else (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide) (2,false) (3,false) (4,false) (5,false) (7,false) rfl)) else (if j.val < 246 then (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (2,false) (3,false) (4,false) (6,false) (7,false) rfl) else (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (2,false) (3,false) (5,false) (6,false) (7,false) rfl))))) else (if j.val < 253 then (if j.val < 250 then (if j.val < 248 then (.rightTop (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (2,false) (4,false) (5,false) (6,false) (7,false) rfl) else (if j.val < 249 then (.rightTop (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide) (3,false) (4,false) (5,false) (6,false) (7,false) rfl) else (.xorPair 0 true))) else (if j.val < 251 then (.xorPair 0 false) else (if j.val < 252 then (.xorPair 1 true) else (.xorPair 1 false)))) else (if j.val < 256 then (if j.val < 254 then (.xorPair 2 true) else (if j.val < 255 then (.xorPair 2 false) else (.xorPair 3 true))) else (if j.val < 258 then (if j.val < 257 then (.xorPair 3 false) else (.xorPair 4 true)) else (if j.val < 259 then (.xorPair 4 false) else (.xorPair 5 true))))))) else (if j.val < 286 then (if j.val < 273 then (if j.val < 266 then (if j.val < 263 then (if j.val < 261 then (.xorPair 5 false) else (if j.val < 262 then (.xorPair 6 true) else (.xorPair 6 false))) else (if j.val < 264 then (.xorPair 7 true) else (if j.val < 265 then (.xorPair 7 false) else (.guard (.var 4 false false) (.var 7 false false) .needFirst)))) else (if j.val < 269 then (if j.val < 267 then (.guard (.var 4 false false) (.var 7 false false) .needSecond) else (if j.val < 268 then (.guard (.var 4 false false) (.var 7 false false) .sufficient) else (.guard (.var 5 false false) (.var 7 false false) .needFirst))) else (if j.val < 271 then (if j.val < 270 then (.guard (.var 5 false false) (.var 7 false false) .needSecond) else (.guard (.var 5 false false) (.var 7 false false) .sufficient)) else (if j.val < 272 then (.guard (.var 6 false false) (.var 7 false false) .needFirst) else (.guard (.var 6 false false) (.var 7 false false) .needSecond))))) else (if j.val < 279 then (if j.val < 276 then (if j.val < 274 then (.guard (.var 6 false false) (.var 7 false false) .sufficient) else (if j.val < 275 then (.weakenedXor 0 true (.var 1 false false)) else (.weakenedXor 0 false (.var 1 false false)))) else (if j.val < 277 then (.weakenedXor 1 true (.var 0 true true)) else (if j.val < 278 then (.weakenedXor 1 false (.var 0 true true)) else (.weakenedXor 2 true (.var 0 true true))))) else (if j.val < 282 then (if j.val < 280 then (.guard (.var 1 true true) (.var 3 false false) .needFirst) else (if j.val < 281 then (.guard (.var 1 true true) (.var 3 false false) .needSecond) else (.guard (.var 1 true true) (.var 3 false false) .sufficient))) else (if j.val < 284 then (if j.val < 283 then (.weakenedXor 2 false (.var 0 true true)) else (.weakenedXor 3 true (.var 0 true true))) else (if j.val < 285 then (.guard (.var 1 true true) (.var 2 true true) .needFirst) else (.guard (.var 1 true true) (.var 2 true true) .needSecond)))))) else (if j.val < 299 then (if j.val < 292 then (if j.val < 289 then (if j.val < 287 then (.guard (.var 1 true true) (.var 2 true true) .sufficient) else (if j.val < 288 then (.weakenedXor 3 false (.var 0 true true)) else (.weakenedXor 4 true (.var 0 true true)))) else (if j.val < 290 then (.weakenedXor 4 false (.var 0 true true)) else (if j.val < 291 then (.weakenedXor 5 true (.var 0 true true)) else (.weakenedXor 5 false (.var 0 true true))))) else (if j.val < 295 then (if j.val < 293 then (.weakenedXor 6 true (.var 0 true true)) else (if j.val < 294 then (.weakenedXor 6 false (.var 0 true true)) else (.weakenedXor 7 true (.var 0 true true)))) else (if j.val < 297 then (if j.val < 296 then (.weakenedXor 7 false (.var 0 true true)) else (.guard (.var 1 true true) (.var 4 false false) .needFirst)) else (if j.val < 298 then (.guard (.var 1 true true) (.var 4 false false) .needSecond) else (.guard (.var 1 true true) (.var 4 false false) .sufficient))))) else (if j.val < 305 then (if j.val < 302 then (if j.val < 300 then (.guard (.var 1 true true) (.var 5 false false) .needFirst) else (if j.val < 301 then (.guard (.var 1 true true) (.var 5 false false) .needSecond) else (.guard (.var 1 true true) (.var 5 false false) .sufficient))) else (if j.val < 303 then (.guard (.var 1 true true) (.var 6 false false) .needFirst) else (if j.val < 304 then (.guard (.var 1 true true) (.var 6 false false) .needSecond) else (.guard (.var 1 true true) (.var 6 false false) .sufficient)))) else (if j.val < 308 then (if j.val < 306 then (.guard (.var 1 true true) (.var 3 true true) .needFirst) else (if j.val < 307 then (.guard (.var 1 true true) (.var 3 true true) .needSecond) else (.guard (.var 1 true true) (.var 3 true true) .sufficient))) else (if j.val < 310 then (if j.val < 309 then (.guard (.var 1 true true) (.var 4 true true) .needFirst) else (.guard (.var 1 true true) (.var 4 true true) .needSecond)) else (if j.val < 311 then (.guard (.var 1 true true) (.var 4 true true) .sufficient) else (.guard (.var 1 true true) (.var 5 true true) .needFirst)))))))) else (if j.val < 364 then (if j.val < 338 then (if j.val < 325 then (if j.val < 318 then (if j.val < 315 then (if j.val < 313 then (.guard (.var 1 true true) (.var 5 true true) .needSecond) else (if j.val < 314 then (.guard (.var 1 true true) (.var 5 true true) .sufficient) else (.weakenedXor 0 true (.var 2 false false)))) else (if j.val < 316 then (.weakenedXor 0 false (.var 2 false false)) else (if j.val < 317 then (.guard (.var 2 true true) (.var 4 false false) .needFirst) else (.guard (.var 2 true true) (.var 4 false false) .needSecond)))) else (if j.val < 321 then (if j.val < 319 then (.guard (.var 2 true true) (.var 4 false false) .sufficient) else (if j.val < 320 then (.guard (.var 2 true true) (.var 3 true true) .needFirst) else (.guard (.var 2 true true) (.var 3 true true) .needSecond))) else (if j.val < 323 then (if j.val < 322 then (.guard (.var 2 true true) (.var 3 true true) .sufficient) else (.guard (.var 2 true true) (.var 5 false false) .needFirst)) else (if j.val < 324 then (.guard (.var 2 true true) (.var 5 false false) .needSecond) else (.guard (.var 2 true true) (.var 5 false false) .sufficient))))) else (if j.val < 331 then (if j.val < 328 then (if j.val < 326 then (.guard (.var 2 true true) (.var 6 false false) .needFirst) else (if j.val < 327 then (.guard (.var 2 true true) (.var 6 false false) .needSecond) else (.guard (.var 2 true true) (.var 6 false false) .sufficient))) else (if j.val < 329 then (.guard (.var 2 true true) (.var 4 true true) .needFirst) else (if j.val < 330 then (.guard (.var 2 true true) (.var 4 true true) .needSecond) else (.guard (.var 2 true true) (.var 4 true true) .sufficient)))) else (if j.val < 334 then (if j.val < 332 then (.guard (.var 2 true true) (.var 5 true true) .needFirst) else (if j.val < 333 then (.guard (.var 2 true true) (.var 5 true true) .needSecond) else (.guard (.var 2 true true) (.var 5 true true) .sufficient))) else (if j.val < 336 then (if j.val < 335 then (.weakenedXor 0 true (.var 3 false false)) else (.weakenedXor 0 false (.var 3 false false))) else (if j.val < 337 then (.guard (.var 3 true true) (.var 5 false false) .needFirst) else (.guard (.var 3 true true) (.var 5 false false) .needSecond)))))) else (if j.val < 351 then (if j.val < 344 then (if j.val < 341 then (if j.val < 339 then (.guard (.var 3 true true) (.var 5 false false) .sufficient) else (if j.val < 340 then (.guard (.var 3 true true) (.var 4 true true) .needFirst) else (.guard (.var 3 true true) (.var 4 true true) .needSecond))) else (if j.val < 342 then (.guard (.var 3 true true) (.var 4 true true) .sufficient) else (if j.val < 343 then (.guard (.var 3 true true) (.var 6 false false) .needFirst) else (.guard (.var 3 true true) (.var 6 false false) .needSecond)))) else (if j.val < 347 then (if j.val < 345 then (.guard (.var 3 true true) (.var 6 false false) .sufficient) else (if j.val < 346 then (.guard (.var 3 true true) (.var 5 true true) .needFirst) else (.guard (.var 3 true true) (.var 5 true true) .needSecond))) else (if j.val < 349 then (if j.val < 348 then (.guard (.var 3 true true) (.var 5 true true) .sufficient) else (.weakenedXor 0 true (.var 4 false false))) else (if j.val < 350 then (.weakenedXor 0 false (.var 4 false false)) else (.guard (.var 4 true true) (.var 6 false false) .needFirst))))) else (if j.val < 357 then (if j.val < 354 then (if j.val < 352 then (.guard (.var 4 true true) (.var 6 false false) .needSecond) else (if j.val < 353 then (.guard (.var 4 true true) (.var 6 false false) .sufficient) else (.guard (.var 4 true true) (.var 5 true true) .needFirst))) else (if j.val < 355 then (.guard (.var 4 true true) (.var 5 true true) .needSecond) else (if j.val < 356 then (.guard (.var 4 true true) (.var 5 true true) .sufficient) else (.weakenedXor 1 true (.var 2 false false))))) else (if j.val < 360 then (if j.val < 358 then (.weakenedXor 1 false (.var 2 false false)) else (if j.val < 359 then (.weakenedXor 2 true (.var 1 true true)) else (.weakenedXor 2 false (.var 1 true true)))) else (if j.val < 362 then (if j.val < 361 then (.weakenedXor 3 true (.var 1 true true)) else (.weakenedXor 3 false (.var 1 true true))) else (if j.val < 363 then (.weakenedXor 4 true (.var 1 true true)) else (.weakenedXor 4 false (.var 1 true true)))))))) else (if j.val < 390 then (if j.val < 377 then (if j.val < 370 then (if j.val < 367 then (if j.val < 365 then (.weakenedXor 5 true (.var 1 true true)) else (if j.val < 366 then (.weakenedXor 5 false (.var 1 true true)) else (.weakenedXor 6 true (.var 1 true true)))) else (if j.val < 368 then (.weakenedXor 6 false (.var 1 true true)) else (if j.val < 369 then (.weakenedXor 7 true (.var 1 true true)) else (.weakenedXor 7 false (.var 1 true true))))) else (if j.val < 373 then (if j.val < 371 then (.weakenedXor 1 true (.var 3 false false)) else (if j.val < 372 then (.weakenedXor 1 false (.var 3 false false)) else (.weakenedXor 1 true (.var 4 false false)))) else (if j.val < 375 then (if j.val < 374 then (.weakenedXor 1 false (.var 4 false false)) else (.weakenedXor 2 true (.var 3 false false))) else (if j.val < 376 then (.weakenedXor 2 false (.var 3 false false)) else (.weakenedXor 3 true (.var 2 true true)))))) else (if j.val < 383 then (if j.val < 380 then (if j.val < 378 then (.weakenedXor 3 false (.var 2 true true)) else (if j.val < 379 then (.weakenedXor 4 true (.var 2 true true)) else (.weakenedXor 4 false (.var 2 true true)))) else (if j.val < 381 then (.weakenedXor 5 true (.var 2 true true)) else (if j.val < 382 then (.weakenedXor 5 false (.var 2 true true)) else (.weakenedXor 6 true (.var 2 true true))))) else (if j.val < 386 then (if j.val < 384 then (.weakenedXor 6 false (.var 2 true true)) else (if j.val < 385 then (.weakenedXor 7 true (.var 2 true true)) else (.weakenedXor 7 false (.var 2 true true)))) else (if j.val < 388 then (if j.val < 387 then (.weakenedXor 2 true (.var 4 false false)) else (.weakenedXor 2 false (.var 4 false false))) else (if j.val < 389 then (.weakenedXor 3 true (.var 4 false false)) else (.weakenedXor 3 false (.var 4 false false))))))) else (if j.val < 403 then (if j.val < 396 then (if j.val < 393 then (if j.val < 391 then (.weakenedXor 4 true (.var 3 true true)) else (if j.val < 392 then (.weakenedXor 4 false (.var 3 true true)) else (.weakenedXor 5 true (.var 3 true true)))) else (if j.val < 394 then (.weakenedXor 5 false (.var 3 true true)) else (if j.val < 395 then (.weakenedXor 6 true (.var 3 true true)) else (.weakenedXor 6 false (.var 3 true true))))) else (if j.val < 399 then (if j.val < 397 then (.weakenedXor 7 true (.var 3 true true)) else (if j.val < 398 then (.weakenedXor 7 false (.var 3 true true)) else (.guard (.var 3 true true) (.var 7 false false) .needFirst))) else (if j.val < 401 then (if j.val < 400 then (.guard (.var 3 true true) (.var 7 false false) .needSecond) else (.guard (.var 3 true true) (.var 7 false false) .sufficient)) else (if j.val < 402 then (.guard (.var 3 true true) (.var 6 true true) .needFirst) else (.guard (.var 3 true true) (.var 6 true true) .needSecond))))) else (if j.val < 409 then (if j.val < 406 then (if j.val < 404 then (.guard (.var 3 true true) (.var 6 true true) .sufficient) else (if j.val < 405 then (.guard (.var 4 true true) (.var 7 false false) .needFirst) else (.guard (.var 4 true true) (.var 7 false false) .needSecond))) else (if j.val < 407 then (.guard (.var 4 true true) (.var 7 false false) .sufficient) else (if j.val < 408 then (.guard (.var 4 true true) (.var 6 true true) .needFirst) else (.guard (.var 4 true true) (.var 6 true true) .needSecond)))) else (if j.val < 412 then (if j.val < 410 then (.guard (.var 4 true true) (.var 6 true true) .sufficient) else (if j.val < 411 then (.guard (.var 5 true true) (.var 7 false false) .needFirst) else (.guard (.var 5 true true) (.var 7 false false) .needSecond))) else (if j.val < 414 then (if j.val < 413 then (.guard (.var 5 true true) (.var 7 false false) .sufficient) else (.guard (.var 5 true true) (.var 6 true true) .needFirst)) else (if j.val < 415 then (.guard (.var 5 true true) (.var 6 true true) .needSecond) else (.guard (.var 5 true true) (.var 6 true true) .sufficient))))))))))
def GoodName (i : Fin 86) : Prop := validName (names i)
def GoodSlot (j : Fin 416) : Prop := (classes j).isVariable = false ∧ (clauses j).map (tagged names) = (classes j).raw
instance (i : Fin 86) : Decidable (GoodName i) := by unfold GoodName; infer_instance
instance (j : Fin 416) : Decidable (GoodSlot j) := by unfold GoodSlot; infer_instance
theorem glueFin {N : Nat} (P : Fin N → Prop) (lo count : Nat) (h : lo+count ≤ N)
    (chunk : ∀ k : Fin count, P ⟨lo+k.val, by have := k.isLt; omega⟩)
    (i : Fin N) (hi : lo ≤ i.val) (hj : i.val < lo+count) : P i := by
  have k := chunk ⟨i.val-lo, by omega⟩
  have he : (⟨lo+(i.val-lo), by have := i.isLt; omega⟩ : Fin N) = i := by
    apply Fin.ext
    change lo+(i.val-lo) = i.val
    omega
  exact he ▸ k

theorem auditN0 : ∀ k : Fin 8, GoodName ⟨0+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN8 : ∀ k : Fin 8, GoodName ⟨8+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN16 : ∀ k : Fin 8, GoodName ⟨16+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN24 : ∀ k : Fin 8, GoodName ⟨24+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN32 : ∀ k : Fin 8, GoodName ⟨32+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN40 : ∀ k : Fin 8, GoodName ⟨40+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN48 : ∀ k : Fin 8, GoodName ⟨48+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN56 : ∀ k : Fin 8, GoodName ⟨56+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN64 : ∀ k : Fin 8, GoodName ⟨64+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN72 : ∀ k : Fin 8, GoodName ⟨72+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditN80 : ∀ k : Fin 6, GoodName ⟨80+k.val, by have := k.isLt; omega⟩ := by decide
theorem namesGood (i : Fin 86) : GoodName i := by
  have hi := i.isLt
  by_cases h0 : i.val < 8
  · exact glueFin GoodName 0 8 (by decide) auditN0 i (by omega) (by omega)
  by_cases h8 : i.val < 16
  · exact glueFin GoodName 8 8 (by decide) auditN8 i (by omega) (by omega)
  by_cases h16 : i.val < 24
  · exact glueFin GoodName 16 8 (by decide) auditN16 i (by omega) (by omega)
  by_cases h24 : i.val < 32
  · exact glueFin GoodName 24 8 (by decide) auditN24 i (by omega) (by omega)
  by_cases h32 : i.val < 40
  · exact glueFin GoodName 32 8 (by decide) auditN32 i (by omega) (by omega)
  by_cases h40 : i.val < 48
  · exact glueFin GoodName 40 8 (by decide) auditN40 i (by omega) (by omega)
  by_cases h48 : i.val < 56
  · exact glueFin GoodName 48 8 (by decide) auditN48 i (by omega) (by omega)
  by_cases h56 : i.val < 64
  · exact glueFin GoodName 56 8 (by decide) auditN56 i (by omega) (by omega)
  by_cases h64 : i.val < 72
  · exact glueFin GoodName 64 8 (by decide) auditN64 i (by omega) (by omega)
  by_cases h72 : i.val < 80
  · exact glueFin GoodName 72 8 (by decide) auditN72 i (by omega) (by omega)
  exact glueFin GoodName 80 6 (by decide) auditN80 i (by omega) (by omega)
theorem auditS0 : ∀ k : Fin 8, GoodSlot ⟨0+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS8 : ∀ k : Fin 8, GoodSlot ⟨8+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS16 : ∀ k : Fin 8, GoodSlot ⟨16+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS24 : ∀ k : Fin 8, GoodSlot ⟨24+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS32 : ∀ k : Fin 8, GoodSlot ⟨32+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS40 : ∀ k : Fin 8, GoodSlot ⟨40+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS48 : ∀ k : Fin 8, GoodSlot ⟨48+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS56 : ∀ k : Fin 8, GoodSlot ⟨56+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS64 : ∀ k : Fin 8, GoodSlot ⟨64+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS72 : ∀ k : Fin 8, GoodSlot ⟨72+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS80 : ∀ k : Fin 8, GoodSlot ⟨80+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS88 : ∀ k : Fin 8, GoodSlot ⟨88+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS96 : ∀ k : Fin 8, GoodSlot ⟨96+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS104 : ∀ k : Fin 8, GoodSlot ⟨104+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS112 : ∀ k : Fin 8, GoodSlot ⟨112+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS120 : ∀ k : Fin 8, GoodSlot ⟨120+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS128 : ∀ k : Fin 8, GoodSlot ⟨128+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS136 : ∀ k : Fin 8, GoodSlot ⟨136+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS144 : ∀ k : Fin 8, GoodSlot ⟨144+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS152 : ∀ k : Fin 8, GoodSlot ⟨152+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS160 : ∀ k : Fin 8, GoodSlot ⟨160+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS168 : ∀ k : Fin 8, GoodSlot ⟨168+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS176 : ∀ k : Fin 8, GoodSlot ⟨176+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS184 : ∀ k : Fin 8, GoodSlot ⟨184+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS192 : ∀ k : Fin 8, GoodSlot ⟨192+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS200 : ∀ k : Fin 8, GoodSlot ⟨200+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS208 : ∀ k : Fin 8, GoodSlot ⟨208+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS216 : ∀ k : Fin 8, GoodSlot ⟨216+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS224 : ∀ k : Fin 8, GoodSlot ⟨224+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS232 : ∀ k : Fin 8, GoodSlot ⟨232+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS240 : ∀ k : Fin 8, GoodSlot ⟨240+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS248 : ∀ k : Fin 8, GoodSlot ⟨248+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS256 : ∀ k : Fin 8, GoodSlot ⟨256+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS264 : ∀ k : Fin 8, GoodSlot ⟨264+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS272 : ∀ k : Fin 8, GoodSlot ⟨272+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS280 : ∀ k : Fin 8, GoodSlot ⟨280+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS288 : ∀ k : Fin 8, GoodSlot ⟨288+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS296 : ∀ k : Fin 8, GoodSlot ⟨296+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS304 : ∀ k : Fin 8, GoodSlot ⟨304+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS312 : ∀ k : Fin 8, GoodSlot ⟨312+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS320 : ∀ k : Fin 8, GoodSlot ⟨320+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS328 : ∀ k : Fin 8, GoodSlot ⟨328+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS336 : ∀ k : Fin 8, GoodSlot ⟨336+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS344 : ∀ k : Fin 8, GoodSlot ⟨344+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS352 : ∀ k : Fin 8, GoodSlot ⟨352+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS360 : ∀ k : Fin 8, GoodSlot ⟨360+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS368 : ∀ k : Fin 8, GoodSlot ⟨368+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS376 : ∀ k : Fin 8, GoodSlot ⟨376+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS384 : ∀ k : Fin 8, GoodSlot ⟨384+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS392 : ∀ k : Fin 8, GoodSlot ⟨392+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS400 : ∀ k : Fin 8, GoodSlot ⟨400+k.val, by have := k.isLt; omega⟩ := by decide
theorem auditS408 : ∀ k : Fin 8, GoodSlot ⟨408+k.val, by have := k.isLt; omega⟩ := by decide
theorem slotsGood (i : Fin 416) : GoodSlot i := by
  have hi := i.isLt
  by_cases h0 : i.val < 8
  · exact glueFin GoodSlot 0 8 (by decide) auditS0 i (by omega) (by omega)
  by_cases h8 : i.val < 16
  · exact glueFin GoodSlot 8 8 (by decide) auditS8 i (by omega) (by omega)
  by_cases h16 : i.val < 24
  · exact glueFin GoodSlot 16 8 (by decide) auditS16 i (by omega) (by omega)
  by_cases h24 : i.val < 32
  · exact glueFin GoodSlot 24 8 (by decide) auditS24 i (by omega) (by omega)
  by_cases h32 : i.val < 40
  · exact glueFin GoodSlot 32 8 (by decide) auditS32 i (by omega) (by omega)
  by_cases h40 : i.val < 48
  · exact glueFin GoodSlot 40 8 (by decide) auditS40 i (by omega) (by omega)
  by_cases h48 : i.val < 56
  · exact glueFin GoodSlot 48 8 (by decide) auditS48 i (by omega) (by omega)
  by_cases h56 : i.val < 64
  · exact glueFin GoodSlot 56 8 (by decide) auditS56 i (by omega) (by omega)
  by_cases h64 : i.val < 72
  · exact glueFin GoodSlot 64 8 (by decide) auditS64 i (by omega) (by omega)
  by_cases h72 : i.val < 80
  · exact glueFin GoodSlot 72 8 (by decide) auditS72 i (by omega) (by omega)
  by_cases h80 : i.val < 88
  · exact glueFin GoodSlot 80 8 (by decide) auditS80 i (by omega) (by omega)
  by_cases h88 : i.val < 96
  · exact glueFin GoodSlot 88 8 (by decide) auditS88 i (by omega) (by omega)
  by_cases h96 : i.val < 104
  · exact glueFin GoodSlot 96 8 (by decide) auditS96 i (by omega) (by omega)
  by_cases h104 : i.val < 112
  · exact glueFin GoodSlot 104 8 (by decide) auditS104 i (by omega) (by omega)
  by_cases h112 : i.val < 120
  · exact glueFin GoodSlot 112 8 (by decide) auditS112 i (by omega) (by omega)
  by_cases h120 : i.val < 128
  · exact glueFin GoodSlot 120 8 (by decide) auditS120 i (by omega) (by omega)
  by_cases h128 : i.val < 136
  · exact glueFin GoodSlot 128 8 (by decide) auditS128 i (by omega) (by omega)
  by_cases h136 : i.val < 144
  · exact glueFin GoodSlot 136 8 (by decide) auditS136 i (by omega) (by omega)
  by_cases h144 : i.val < 152
  · exact glueFin GoodSlot 144 8 (by decide) auditS144 i (by omega) (by omega)
  by_cases h152 : i.val < 160
  · exact glueFin GoodSlot 152 8 (by decide) auditS152 i (by omega) (by omega)
  by_cases h160 : i.val < 168
  · exact glueFin GoodSlot 160 8 (by decide) auditS160 i (by omega) (by omega)
  by_cases h168 : i.val < 176
  · exact glueFin GoodSlot 168 8 (by decide) auditS168 i (by omega) (by omega)
  by_cases h176 : i.val < 184
  · exact glueFin GoodSlot 176 8 (by decide) auditS176 i (by omega) (by omega)
  by_cases h184 : i.val < 192
  · exact glueFin GoodSlot 184 8 (by decide) auditS184 i (by omega) (by omega)
  by_cases h192 : i.val < 200
  · exact glueFin GoodSlot 192 8 (by decide) auditS192 i (by omega) (by omega)
  by_cases h200 : i.val < 208
  · exact glueFin GoodSlot 200 8 (by decide) auditS200 i (by omega) (by omega)
  by_cases h208 : i.val < 216
  · exact glueFin GoodSlot 208 8 (by decide) auditS208 i (by omega) (by omega)
  by_cases h216 : i.val < 224
  · exact glueFin GoodSlot 216 8 (by decide) auditS216 i (by omega) (by omega)
  by_cases h224 : i.val < 232
  · exact glueFin GoodSlot 224 8 (by decide) auditS224 i (by omega) (by omega)
  by_cases h232 : i.val < 240
  · exact glueFin GoodSlot 232 8 (by decide) auditS232 i (by omega) (by omega)
  by_cases h240 : i.val < 248
  · exact glueFin GoodSlot 240 8 (by decide) auditS240 i (by omega) (by omega)
  by_cases h248 : i.val < 256
  · exact glueFin GoodSlot 248 8 (by decide) auditS248 i (by omega) (by omega)
  by_cases h256 : i.val < 264
  · exact glueFin GoodSlot 256 8 (by decide) auditS256 i (by omega) (by omega)
  by_cases h264 : i.val < 272
  · exact glueFin GoodSlot 264 8 (by decide) auditS264 i (by omega) (by omega)
  by_cases h272 : i.val < 280
  · exact glueFin GoodSlot 272 8 (by decide) auditS272 i (by omega) (by omega)
  by_cases h280 : i.val < 288
  · exact glueFin GoodSlot 280 8 (by decide) auditS280 i (by omega) (by omega)
  by_cases h288 : i.val < 296
  · exact glueFin GoodSlot 288 8 (by decide) auditS288 i (by omega) (by omega)
  by_cases h296 : i.val < 304
  · exact glueFin GoodSlot 296 8 (by decide) auditS296 i (by omega) (by omega)
  by_cases h304 : i.val < 312
  · exact glueFin GoodSlot 304 8 (by decide) auditS304 i (by omega) (by omega)
  by_cases h312 : i.val < 320
  · exact glueFin GoodSlot 312 8 (by decide) auditS312 i (by omega) (by omega)
  by_cases h320 : i.val < 328
  · exact glueFin GoodSlot 320 8 (by decide) auditS320 i (by omega) (by omega)
  by_cases h328 : i.val < 336
  · exact glueFin GoodSlot 328 8 (by decide) auditS328 i (by omega) (by omega)
  by_cases h336 : i.val < 344
  · exact glueFin GoodSlot 336 8 (by decide) auditS336 i (by omega) (by omega)
  by_cases h344 : i.val < 352
  · exact glueFin GoodSlot 344 8 (by decide) auditS344 i (by omega) (by omega)
  by_cases h352 : i.val < 360
  · exact glueFin GoodSlot 352 8 (by decide) auditS352 i (by omega) (by omega)
  by_cases h360 : i.val < 368
  · exact glueFin GoodSlot 360 8 (by decide) auditS360 i (by omega) (by omega)
  by_cases h368 : i.val < 376
  · exact glueFin GoodSlot 368 8 (by decide) auditS368 i (by omega) (by omega)
  by_cases h376 : i.val < 384
  · exact glueFin GoodSlot 376 8 (by decide) auditS376 i (by omega) (by omega)
  by_cases h384 : i.val < 392
  · exact glueFin GoodSlot 384 8 (by decide) auditS384 i (by omega) (by omega)
  by_cases h392 : i.val < 400
  · exact glueFin GoodSlot 392 8 (by decide) auditS392 i (by omega) (by omega)
  by_cases h400 : i.val < 408
  · exact glueFin GoodSlot 400 8 (by decide) auditS400 i (by omega) (by omega)
  exact glueFin GoodSlot 408 8 (by decide) auditS408 i (by omega) (by omega)

theorem fixed_eight_reencoded_minimum_lower
    (p : List (List (RegistryId 86 416))) (d : Nat)
    (degree : ∀ w ∈ p, w.length ≤ d)
    (strong : ∀ s, evalSrc p (regStrong names clauses s) = true)
    (weak : ∀ s, evalSrc p (regWeak names s) = false) : 4 ≤ d :=
  lower_four_numeric_registry names clauses classes namesGood slotsGood p d degree strong weak
end P06.Tail.FixedNumericLower

namespace P06.Tail.FixedOriginalLower
open P06.Gates
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
def names (i : Fin 16) : Factor 8 := (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (.var 0 true false) else (.var 1 true false)) else (if i.val < 3 then (.var 2 true false) else (.var 3 true false))) else (if i.val < 6 then (if i.val < 5 then (.var 4 true false) else (.var 5 true false)) else (if i.val < 7 then (.var 6 true false) else (.var 7 true false)))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (.var 0 false false) else (.var 1 false false)) else (if i.val < 11 then (.var 2 false false) else (.var 3 false false))) else (if i.val < 14 then (if i.val < 13 then (.var 4 false false) else (.var 5 false false)) else (if i.val < 15 then (.var 6 false false) else (.var 7 false false)))))
def classes (i : Fin 142) : OrigSlot 8 := (if i.val < 71 then (if i.val < 35 then (if i.val < 17 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide))) else (if i.val < 3 then (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)))) else (if i.val < 6 then (if i.val < 5 then (.leftTop (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide))) else (if i.val < 7 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide))))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide))) else (if i.val < 11 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)))) else (if i.val < 14 then (if i.val < 13 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 15 then (.leftTop (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 16 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide))))))) else (if i.val < 26 then (if i.val < 21 then (if i.val < 19 then (if i.val < 18 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 20 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)))) else (if i.val < 23 then (if i.val < 22 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide))) else (if i.val < 24 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 25 then (.leftTop (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide)))))) else (if i.val < 30 then (if i.val < 28 then (if i.val < 27 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 29 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)))) else (if i.val < 32 then (if i.val < 31 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide))) else (if i.val < 33 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 34 then (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons (some true) (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)))))))) else (if i.val < 53 then (if i.val < 44 then (if i.val < 39 then (if i.val < 37 then (if i.val < 36 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide))) else (if i.val < 38 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)))) else (if i.val < 41 then (if i.val < 40 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide))) else (if i.val < 42 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 43 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)))))) else (if i.val < 48 then (if i.val < 46 then (if i.val < 45 then (.leftTop (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide))) else (if i.val < 47 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)))) else (if i.val < 50 then (if i.val < 49 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 51 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 52 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide))))))) else (if i.val < 62 then (if i.val < 57 then (if i.val < 55 then (if i.val < 54 then (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons (some true) (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 56 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.nil))))))))) (by decide)))) else (if i.val < 59 then (if i.val < 58 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide))) else (if i.val < 60 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 61 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)))))) else (if i.val < 66 then (if i.val < 64 then (if i.val < 63 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 65 then (.leftTop (.cons none (.cons none (.cons (some true) (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.nil))))))))) (by decide)))) else (if i.val < 68 then (if i.val < 67 then (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.nil))))))))) (by decide)) else (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.nil))))))))) (by decide))) else (if i.val < 69 then (.leftTop (.cons none (.cons none (.cons none (.cons (some true) (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (if i.val < 70 then (.leftTop (.cons none (.cons none (.cons none (.cons none (.cons (some true) (.cons (some true) (.cons (some true) (.cons (some true) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.nil))))))))) (by decide))))))))) else (if i.val < 106 then (if i.val < 88 then (if i.val < 79 then (if i.val < 75 then (if i.val < 73 then (if i.val < 72 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide))) else (if i.val < 74 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide)))) else (if i.val < 77 then (if i.val < 76 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 78 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide))))) else (if i.val < 83 then (if i.val < 81 then (if i.val < 80 then (.rightTop (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide))) else (if i.val < 82 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide)))) else (if i.val < 85 then (if i.val < 84 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 86 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (if i.val < 87 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide))))))) else (if i.val < 97 then (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 91 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide)))) else (if i.val < 94 then (if i.val < 93 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide))) else (if i.val < 95 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (if i.val < 96 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)))))) else (if i.val < 101 then (if i.val < 99 then (if i.val < 98 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 100 then (.rightTop (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)))) else (if i.val < 103 then (if i.val < 102 then (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 104 then (.rightTop (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (if i.val < 105 then (.rightTop (.cons (some false) (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.nil))))))))) (by decide)))))))) else (if i.val < 124 then (if i.val < 115 then (if i.val < 110 then (if i.val < 108 then (if i.val < 107 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 109 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide)))) else (if i.val < 112 then (if i.val < 111 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide))) else (if i.val < 113 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (if i.val < 114 then (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)))))) else (if i.val < 119 then (if i.val < 117 then (if i.val < 116 then (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 118 then (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)))) else (if i.val < 121 then (if i.val < 120 then (.rightTop (.cons none (.cons (some false) (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.nil))))))))) (by decide))) else (if i.val < 122 then (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.nil))))))))) (by decide)) else (if i.val < 123 then (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide))))))) else (if i.val < 133 then (if i.val < 128 then (if i.val < 126 then (if i.val < 125 then (.rightTop (.cons none (.cons none (.cons (some false) (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide)) else (.rightTop (.cons none (.cons none (.cons none (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.cons (some false) (.nil))))))))) (by decide))) else (if i.val < 127 then (.xorPair 0 true) else (.xorPair 0 false))) else (if i.val < 130 then (if i.val < 129 then (.xorPair 1 true) else (.xorPair 1 false)) else (if i.val < 131 then (.xorPair 2 true) else (if i.val < 132 then (.xorPair 2 false) else (.xorPair 3 true))))) else (if i.val < 137 then (if i.val < 135 then (if i.val < 134 then (.xorPair 3 false) else (.xorPair 4 true)) else (if i.val < 136 then (.xorPair 4 false) else (.xorPair 5 true))) else (if i.val < 139 then (if i.val < 138 then (.xorPair 5 false) else (.xorPair 6 true)) else (if i.val < 140 then (.xorPair 6 false) else (if i.val < 141 then (.xorPair 7 true) else (.xorPair 7 false)))))))))
def GoodSlot (j : Fin 142) : Prop :=
  (clauses j).map (tagged (fun i => .plain (names i))) = (classes j).raw
instance (j : Fin 142) : Decidable (GoodSlot j) := by unfold GoodSlot; infer_instance

theorem audit0 : ∀ k : Fin 8, GoodSlot ⟨0+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit8 : ∀ k : Fin 8, GoodSlot ⟨8+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit16 : ∀ k : Fin 8, GoodSlot ⟨16+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit24 : ∀ k : Fin 8, GoodSlot ⟨24+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit32 : ∀ k : Fin 8, GoodSlot ⟨32+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit40 : ∀ k : Fin 8, GoodSlot ⟨40+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit48 : ∀ k : Fin 8, GoodSlot ⟨48+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit56 : ∀ k : Fin 8, GoodSlot ⟨56+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit64 : ∀ k : Fin 8, GoodSlot ⟨64+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit72 : ∀ k : Fin 8, GoodSlot ⟨72+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit80 : ∀ k : Fin 8, GoodSlot ⟨80+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit88 : ∀ k : Fin 8, GoodSlot ⟨88+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit96 : ∀ k : Fin 8, GoodSlot ⟨96+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit104 : ∀ k : Fin 8, GoodSlot ⟨104+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit112 : ∀ k : Fin 8, GoodSlot ⟨112+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit120 : ∀ k : Fin 8, GoodSlot ⟨120+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit128 : ∀ k : Fin 8, GoodSlot ⟨128+k.val, by have := k.isLt; omega⟩ := by decide
theorem audit136 : ∀ k : Fin 6, GoodSlot ⟨136+k.val, by have := k.isLt; omega⟩ := by decide
theorem slotsGood (i : Fin 142) : GoodSlot i := by
  have hi := i.isLt
  by_cases h0 : i.val < 8
  · exact FixedNumericLower.glueFin GoodSlot 0 8 (by decide) audit0 i (by omega) (by omega)
  by_cases h8 : i.val < 16
  · exact FixedNumericLower.glueFin GoodSlot 8 8 (by decide) audit8 i (by omega) (by omega)
  by_cases h16 : i.val < 24
  · exact FixedNumericLower.glueFin GoodSlot 16 8 (by decide) audit16 i (by omega) (by omega)
  by_cases h24 : i.val < 32
  · exact FixedNumericLower.glueFin GoodSlot 24 8 (by decide) audit24 i (by omega) (by omega)
  by_cases h32 : i.val < 40
  · exact FixedNumericLower.glueFin GoodSlot 32 8 (by decide) audit32 i (by omega) (by omega)
  by_cases h40 : i.val < 48
  · exact FixedNumericLower.glueFin GoodSlot 40 8 (by decide) audit40 i (by omega) (by omega)
  by_cases h48 : i.val < 56
  · exact FixedNumericLower.glueFin GoodSlot 48 8 (by decide) audit48 i (by omega) (by omega)
  by_cases h56 : i.val < 64
  · exact FixedNumericLower.glueFin GoodSlot 56 8 (by decide) audit56 i (by omega) (by omega)
  by_cases h64 : i.val < 72
  · exact FixedNumericLower.glueFin GoodSlot 64 8 (by decide) audit64 i (by omega) (by omega)
  by_cases h72 : i.val < 80
  · exact FixedNumericLower.glueFin GoodSlot 72 8 (by decide) audit72 i (by omega) (by omega)
  by_cases h80 : i.val < 88
  · exact FixedNumericLower.glueFin GoodSlot 80 8 (by decide) audit80 i (by omega) (by omega)
  by_cases h88 : i.val < 96
  · exact FixedNumericLower.glueFin GoodSlot 88 8 (by decide) audit88 i (by omega) (by omega)
  by_cases h96 : i.val < 104
  · exact FixedNumericLower.glueFin GoodSlot 96 8 (by decide) audit96 i (by omega) (by omega)
  by_cases h104 : i.val < 112
  · exact FixedNumericLower.glueFin GoodSlot 104 8 (by decide) audit104 i (by omega) (by omega)
  by_cases h112 : i.val < 120
  · exact FixedNumericLower.glueFin GoodSlot 112 8 (by decide) audit112 i (by omega) (by omega)
  by_cases h120 : i.val < 128
  · exact FixedNumericLower.glueFin GoodSlot 120 8 (by decide) audit120 i (by omega) (by omega)
  by_cases h128 : i.val < 136
  · exact FixedNumericLower.glueFin GoodSlot 128 8 (by decide) audit128 i (by omega) (by omega)
  exact FixedNumericLower.glueFin GoodSlot 136 6 (by decide) audit136 i (by omega) (by omega)

theorem fixed_eight_original_ordinary_lower
    (p : List (List (RegistryId 16 142))) (d : Nat)
    (degree : ∀ w ∈ p,w.length ≤ d)
    (strong : ∀ (R : Type) (o : F2Ops R) (e : Fin 16 → R),
        certEval o (strongOrd o clauses e) p = o.u)
    (weak : ∀ (R : Type) (o : F2Ops R) (e : Fin 16 → R),
        certEval o (weakOrd o e) p = o.z) : 8 ≤ d :=
  lower_eight_ordinary_registry names clauses classes slotsGood p d degree strong weak
end P06.Tail.FixedOriginalLower

end LowerProofSupport
namespace P06.Tail
theorem new_min_bound : ∀ d, HasRef FixedNumericLower.clauses d → 4 ≤ d := by
  intro d h
  rcases h with ⟨p, degree, strong, weak⟩
  exact lower_four_ordinary_registry FixedNumericLower.names FixedNumericLower.clauses
    FixedNumericLower.classes FixedNumericLower.namesGood FixedNumericLower.slotsGood
    p d degree strong weak

theorem old_min_bound : ∀ d, HasRef FixedOriginalLower.clauses d → 8 ≤ d := by
  intro d h
  rcases h with ⟨p, degree, strong, weak⟩
  exact lower_eight_ordinary_registry FixedOriginalLower.names FixedOriginalLower.clauses
    FixedOriginalLower.classes FixedOriginalLower.slotsGood p d degree strong weak
end P06.Tail
end

section
namespace P06.Upper
open P06.Gates P06.Tail
variable {q m : Nat}
abbrev Word (q : Nat) := List (Fin q × Bool)
/-- A vanishing-at-zero source polynomial lifting a specified literal product. -/
def Can (cl : Rows q m) (d : Nat) (l : Word q) : Prop :=
  ∃ p : List (List (RegistryId q m)), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Fin q → R),
      certEval o (strongOrd o cl e) p = (l.map (f2Lit o e)).foldr o.m o.u) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Fin q → R), certEval o (weakOrd o e) p = o.z)
end P06.Upper
end

section
namespace P06.Upper.Products
open P06.Gates P06.Tail P06.Template
variable {q m g : Nat} {R : Type} {cl : Rows q m} {d k : Nat}

abbrev Form (q : Nat) := (R : Type) → F2Ops R → (Fin q → R) → R
abbrev Lit (q : Nat) := Fin q × Bool

def term (l : Word q) : Form q := fun _ o e => (l.map (f2Lit o e)).foldr o.m o.u
def plus (s t : Form q) : Form q := fun R o e => o.a (s R o e) (t R o e)
def times (s t : Form q) : Form q := fun R o e => o.m (s R o e) (t R o e)

/-- A source expression of bounded degree. When `b` is true the expression
    must also vanish on clearing every placeholder. -/
def Lifted (cl : Rows q m) (b : Bool) (d : Nat) (f : Form q) : Prop :=
  ∃ p : Source (RegistryId q m), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Fin q → R), certEval o (strongOrd o cl e) p = f R o e) ∧
    (b = true → ∀ (R : Type) (o : F2Ops R) (e : Fin q → R), certEval o (weakOrd o e) p = o.z)

variable {a b : Bool} {s t : Form q}

theorem Lifted.can {l : Word q} (h : Lifted cl true d (term l)) : Can cl d l := by
  obtain ⟨p,hp,hs,hw⟩ := h
  exact ⟨p,hp,hs,hw rfl⟩

theorem Lifted.relax (h : Lifted cl a d s) (bound : d ≤ k) (hb : b = true → a = true) :
    Lifted cl b k s := by
  obtain ⟨p,hp,hs,hw⟩ := h
  exact ⟨p,fun w h' => Nat.le_trans (hp w h') bound,hs,fun u => hw (hb u)⟩

theorem Lifted.changeForm (h : Lifted cl a d s)
    (eq : ∀ (R : Type) (o : F2Ops R) (e : Fin q → R), s R o e = t R o e) : Lifted cl a d t := by
  rw [← show s = t from funext fun R => funext fun o => funext fun e => eq R o e]
  exact h

theorem azRight (o : F2Ops R) (x : R) : o.a x o.z = x := by rw [o.ac, o.az]
theorem muRight (o : F2Ops R) (x : R) : o.m x o.u = x := by rw [o.mc, o.mu]
theorem mzRight (o : F2Ops R) (x : R) : o.m x o.z = o.z := by rw [o.mc, o.mz]
theorem distRight (o : F2Ops R) (x y z : R) : o.m (o.a x y) z = o.a (o.m x z) (o.m y z) := by
  rw [o.mc _ z, o.dist, o.mc z x, o.mc z y]

theorem catEval (o : F2Ops R) (v : RegistryId q m → R) (p r : Source (RegistryId q m)) :
    certEval o v (p ++ r) = o.a (certEval o v p) (certEval o v r) := by
  induction p with
  | nil => exact (o.az _).symm
  | cons w p ih =>
    change o.a (evMono o.u o.m v w) (certEval o v (p ++ r)) =
      o.a (o.a (evMono o.u o.m v w) (certEval o v p)) (certEval o v r)
    rw [ih, o.aa]

theorem Lifted.add (h : Lifted cl a d s) (h' : Lifted cl a d t) : Lifted cl a d (plus s t) := by
  obtain ⟨p,hp,hs,hw⟩ := h
  obtain ⟨r,hr,ht,hv⟩ := h'
  refine ⟨p ++ r, ?_, ?_, ?_⟩
  · intro w hm
    exact (List.mem_append.mp hm).elim (hp w) (hr w)
  · intro R o e
    rw [catEval,hs,ht]; rfl
  · intro h R o e
    rw [catEval,hw h,hv h,o.az]

def crossProd {α : Type} (p r : Source α) := p.flatMap fun u => r.map fun v => u ++ v

theorem wordCat {α : Type} (o : F2Ops R) (v : α → R) (w z : List α) :
    evMono o.u o.m v (w ++ z) = o.m (evMono o.u o.m v w) (evMono o.u o.m v z) := by
  induction w with
  | nil => exact (o.mu _).symm
  | cons i w ih =>
    change o.m (v i) (evMono o.u o.m v (w ++ z)) =
      o.m (o.m (v i) (evMono o.u o.m v w)) (evMono o.u o.m v z)
    rw [ih,o.ma]

theorem rowEval (o : F2Ops R) (v : RegistryId q m → R) (w : List (RegistryId q m))
    (r : Source (RegistryId q m)) : certEval o v (r.map (w ++ ·)) =
      o.m (evMono o.u o.m v w) (certEval o v r) := by
  induction r with
  | nil => exact (mzRight o _).symm
  | cons z r ih =>
    change o.a (evMono o.u o.m v (w ++ z)) (certEval o v (r.map (w ++ ·))) =
      o.m (evMono o.u o.m v w) (o.a (evMono o.u o.m v z) (certEval o v r))
    rw [wordCat o,ih,o.dist]

theorem crossEval (o : F2Ops R) (v : RegistryId q m → R) (p r : Source (RegistryId q m)) :
    certEval o v (crossProd p r) = o.m (certEval o v p) (certEval o v r) := by
  induction p with
  | nil => exact (o.mz _).symm
  | cons w p ih =>
    change certEval o v (r.map (w ++ ·) ++ crossProd p r) =
      o.m (o.a (evMono o.u o.m v w) (certEval o v p)) (certEval o v r)
    rw [catEval,rowEval,ih,distRight]

theorem Lifted.mul (h : Lifted cl a d s) (h' : Lifted cl b k t) :
    Lifted cl (a || b) (d+k) (times s t) := by
  obtain ⟨p,hp,hs,hw⟩ := h
  obtain ⟨r,hr,ht,hv⟩ := h'
  refine ⟨crossProd p r, ?_, ?_, ?_⟩
  · intro w hm
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hm
    rw [List.length_append]
    exact Nat.add_le_add (hp u hu) (hr v hv')
  · intro R o e
    rw [crossEval,hs,ht]; rfl
  · intro h R o e
    rw [crossEval]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [hw h,o.mz]
    · rw [hv h,mzRight]

theorem Lifted.cat {u v : Word q} (h : Lifted cl a d (term u)) (h' : Lifted cl b k (term v)) :
    Lifted cl (a || b) (d+k) (term (u ++ v)) := by
  apply (h.mul h').changeForm
  intro R o e
  exact (wordCat o (f2Lit o e) u v).symm

theorem unitTerm (cl : Rows q m) : Lifted cl false d (term []) := by
  refine ⟨[[]], by simp, ?_, by simp⟩
  intro R o e
  exact azRight o o.u

theorem oneLit (cl : Rows q m) (l : Lit q) : Lifted cl false 1 (term [l]) := by
  rcases l with ⟨i,t⟩
  cases t
  · refine ⟨[[.var i]], by simp, ?_, by simp⟩
    intro R o e
    exact azRight o (o.m (e i) o.u)
  · refine ⟨[[],[.var i]], by simp, ?_, by simp⟩
    intro R o e
    change o.a o.u (o.a (o.m (e i) o.u) o.z) = o.m (o.a o.u (e i)) o.u
    rw [azRight,muRight,muRight]

theorem freeWord (cl : Rows q m) (l : Word q) : Lifted cl false l.length (term l) := by
  induction l with
  | nil => exact unitTerm cl
  | cons a l ih =>
    have h := (oneLit cl a).cat ih
    rw [Nat.add_comm 1] at h
    exact h

theorem slotTerm (cl : Rows q m) (j : Fin m) : Lifted cl true 1 (term (cl j)) := by
  refine ⟨[[.slot j]], by simp, ?_, ?_⟩
  · intro R o e
    change o.a (o.m (term (cl j) R o e) o.u) o.z = term (cl j) R o e
    rw [azRight,muRight]
  · intro _ R o e
    change o.a (o.m o.z o.u) o.z = o.z
    rw [o.mz,o.az]

/-- A wire is addressed by its output, two input literals and three actual
    clause positions. No gate equation is added to the IPS source. -/
structure Gate (q m : Nat) where
  w : Fin q
  x : Lit q
  y : Lit q
  i : Fin m
  j : Fin m
  k : Fin m

def inv (x : Lit q) : Lit q := (x.1, !x.2)
def Gate.out (p : Gate q m) : Lit q := (p.w,false)
def Gate.ins (p : Gate q m) : Word q := [p.x,p.y]

def Gate.ok (p : Gate q m) (cl : Rows q m) : Bool :=
  cl p.i == [p.out, inv p.x] && cl p.j == [p.out, p.x, inv p.y] && cl p.k == [inv p.out,p.x,p.y]

theorem complement (o : F2Ops R) (e : Fin q → R) (l : Lit q) :
    f2Lit o e (inv l) = o.a o.u (f2Lit o e l) := by
  rcases l with ⟨i,b⟩
  cases b
  · rfl
  · change e i = o.a o.u (o.a o.u (e i))
    rw [← o.aa,o.self,o.az]

theorem gateIdentity (o : F2Ops R) (w x y : R) :
    o.a (o.a (o.m w (o.a o.u x)) (o.m w (o.m x (o.a o.u y)))) (o.m (o.a o.u w) (o.m x y)) =
      o.a w (o.m x y) := by
  rw [← o.dist, o.dist x, muRight, o.aa o.u x (o.a x (o.m x y)),
      ← o.aa x x, o.self, o.az, o.dist, muRight, distRight, o.mu]
  rw [o.aa, o.ac (o.m x y), ← o.aa (o.m w (o.m x y)),o.self,o.az]

theorem correction (p : Gate q m) (h : p.ok cl = true) :
    Lifted cl true 1 (plus (term [p.out]) (term p.ins)) := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := (by simpa only [Gate.ok,Bool.and_eq_true,beq_iff_eq] using h :
    (cl p.i = [p.out,inv p.x] ∧ cl p.j = [p.out,p.x,inv p.y]) ∧ cl p.k = [inv p.out,p.x,p.y])
  apply (((slotTerm cl p.i).add (slotTerm cl p.j)).add (slotTerm cl p.k)).changeForm
  intro R o e
  rw [ha,hb,hc]
  simp only [plus,term,Gate.ins,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
    complement,muRight]
  exact gateIdentity o _ _ _

theorem decoded (p : Gate q m) (h : p.ok cl = true) : Lifted cl false 1 (term p.ins) := by
  have a := (correction p h).relax (Nat.le_refl 1) (b:=false) (by simp)
  apply ((oneLit cl p.out).add a).changeForm
  intro R o e
  simp only [plus,← o.aa,o.self,o.az]

theorem correctionPair (p r : Gate q m) (hp : p.ok cl = true) (hr : r.ok cl = true) :
    Lifted cl true 2 (plus (term (p.ins ++ r.ins)) (term [p.out,r.out])) := by
  have a : Lifted cl true 2 _ := (correction p hp).mul (decoded r hr)
  have b : Lifted cl true 2 _ := (oneLit cl p.out).mul (correction r hr)
  apply (a.add b).changeForm
  intro R o e
  have split (x y : Word q) : term (x ++ y) R o e = o.m (term x R o e) (term y R o e) :=
    wordCat o (f2Lit o e) x y
  rw [show [p.out,r.out] = [p.out] ++ [r.out] from rfl]
  simp only [times,plus,split,distRight,o.dist]
  let t := o.m (term [p.out] R o e) (term r.ins R o e)
  let u := o.m (term p.ins R o e) (term r.ins R o e)
  let v := o.m (term [p.out] R o e) (term [r.out] R o e)
  change o.a (o.a t u) (o.a v t) = o.a u v
  rw [o.ac t u,o.aa, o.ac v t,← o.aa t t,o.self,o.az]

end P06.Upper.Products
end

section
namespace P06.Upper.Products
open P06.Gates P06.Tail P06.Template
variable {q m g : Nat} {cl : Rows q m}

/-- A packing specifies actual wires for successive pairs, leaving at most
    one literal unpaired. Its cost counts source factors, not expanded degree. -/
def fits (book : Fin g → Gate q m) : Nat → List (Fin g) → Word q → Bool
  | _, [], [] => true
  | _+1, [], [_] => true
  | k+1, i::is, a::b::rest =>
    ((book i).x == a && (book i).y == b) && fits book k is rest
  | _, _, _ => false

variable {book : Fin g → Gate q m}

theorem packed (good : ∀ i, (book i).ok cl = true) (d : Nat) (ids : List (Fin g)) (l : Word q)
    (h : fits book d ids l = true) : Lifted cl false d (term l) := by
  induction ids generalizing d l with
  | nil =>
    cases l with
    | nil => exact unitTerm cl
    | cons a l =>
      cases d with
      | zero => cases l <;> simp [fits] at h
      | succ d =>
        cases l with
        | nil => exact (oneLit cl a).relax (by omega) id
        | cons b l => simp [fits] at h
  | cons i ids ih =>
    cases d with
    | zero => cases l <;> simp [fits] at h
    | succ d =>
      match l with
      | [] => simp [fits] at h
      | [_] => simp [fits] at h
      | a::b::l =>
        simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨rfl,rfl⟩,ht⟩ := h
        have hp := (decoded (book i) (good i)).cat (ih d l ht)
        rw [Nat.add_comm 1] at hp
        exact hp

def oldCheck (cl : Rows q m) (j : Fin m) (l : Word q) : Bool :=
  let t := l.drop (cl j).length
  ((cl j ++ t) == l) && decide (t.length ≤ 7)

theorem oldSound (j : Fin m) (l : Word q) (h : oldCheck cl j l = true) : Can cl 8 l := by
  simp only [oldCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have ht := (freeWord cl _).relax (b:=false) h.2 id
  have hr : Can cl 8 (cl j ++ l.drop (cl j).length) := ((slotTerm cl j).cat ht).can
  exact h.1 ▸ hr

inductive Hint (m g : Nat) where
  | direct (j : Fin m) (pack : List (Fin g))
  | top (j : Fin m) (a b : Fin g) (whole rest : List (Fin g))

def checkNew (cl : Rows q m) (book : Fin g → Gate q m) (hint : Hint m g) (l : Word q) : Bool :=
  match hint with
  | .direct j pack =>
    let t := l.drop (cl j).length
    ((cl j ++ t) == l) && fits book 3 pack t
  | .top j a b p r =>
    let z := l.drop 4
    let suffix := (cl j).drop 2
    let extra := z.drop suffix.length
    (((book a).ins ++ (book b).ins) ++ z == l) &&
      ([ (book a).out, (book b).out ] ++ suffix == cl j) &&
      (suffix ++ extra == z) && fits book 2 p z && fits book 3 r extra

theorem topLift (a b : Gate q m) (ha : a.ok cl = true) (hb : b.ok cl = true)
    (j : Fin m) (suffix extra z : Word q) (ht : [a.out,b.out] ++ suffix = cl j)
    (hs : suffix ++ extra = z) (hz : Lifted cl false 2 (term z))
    (he : Lifted cl false 3 (term extra)) : Can cl 4 ((a.ins ++ b.ins) ++ z) := by
  have base : Lifted cl true 4 (term (cl j ++ extra)) := (slotTerm cl j).cat he
  rw [← ht,List.append_assoc,hs] at base
  have corr : Lifted cl true 4 _ := (correctionPair a b ha hb).mul hz
  apply Lifted.can
  apply (corr.add base).changeForm
  intro R o e
  have split (x y : Word q) : term (x ++ y) R o e = o.m (term x R o e) (term y R o e) :=
    wordCat o (f2Lit o e) x y
  unfold plus times
  rw [split [a.out,b.out] z,split (a.ins ++ b.ins) z,distRight,o.aa,o.self,azRight]

theorem newSound (good : ∀ i, (book i).ok cl = true) (hint : Hint m g) (l : Word q)
    (h : checkNew cl book hint l = true) : Can cl 4 l := by
  cases hint with
  | direct j p =>
    simp only [checkNew,Bool.and_eq_true,beq_iff_eq] at h
    have hr : Can cl 4 (cl j ++ l.drop (cl j).length) :=
      ((slotTerm cl j).cat (packed good 3 p _ h.2)).can
    exact h.1 ▸ hr
  | top j a b p r =>
    simp only [checkNew,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hl,ht⟩,hs⟩,hz⟩,he⟩ := h
    have hr := topLift (book a) (book b) (good a) (good b) j _ _ _ ht hs
      (packed good 2 p _ hz) (packed good 3 r _ he)
    exact hl ▸ hr

def allCovered {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | h::hs, l::ls => test h l && allCovered test hs ls
  | _, _ => false

theorem allCovered_sound {α β : Type} (test : α → β → Bool) (P : β → Prop)
    (sound : ∀ h l, test h l = true → P l) (hs : List α) (ls : List β)
    (ok : allCovered test hs ls = true) : ∀ l ∈ ls, P l := by
  induction hs generalizing ls with
  | nil => cases ls <;> simp_all [allCovered]
  | cons h hs ih =>
    cases ls with
    | nil => simp
    | cons a ls =>
      simp only [allCovered,Bool.and_eq_true] at ok
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact sound h _ ok.1
      · exact ih ls ok.2 l hl

end P06.Upper.Products
end

section
namespace P06.Upper
open P06.Gates P06.Tail P06.Upper.Products
variable {q m : Nat} {R : Type}

abbrev Coord := Fin 8
abbrev Profile := Nat → Bool

def up (f : Profile) : Profile := fun k => f (k+1)
def diff (f : Profile) : Profile := fun k => xor (f k) (f (k+1))
def left : Profile := fun k => k == 4 || k == 8
def right : Profile := fun k => 5 ≤ k && k ≤ 8

def supports : List Coord → Profile → List (List Coord)
  | [], f => if f 0 then [[]] else []
  | i::is, f => supports is f ++ (supports is (up f)).map (i :: ·)

def word (x : Coord → Fin q) (b : Bool) (s : List Coord) : Word q := s.map fun i => (x i,b)

def slides (x u : Coord → Fin q) (pre : Word q) : List Coord → List (Word q)
  | [] => []
  | i::is =>
    let t := pre ++ word u false is
    ((x i,false)::(u i,false)::t) :: ((x i,true)::(u i,true)::t) ::
      slides x u (pre ++ [(x i,true)]) is

/-- The two threshold expansions plus the genuine XOR correction terms. -/
def needs (x u : Coord → Fin q) : List (Word q) :=
  let ids := List.finRange 8
  let ls := supports ids left
  let rs := supports ids right
  ls.map (word x false) ++ (rs.map (word u false) ++ rs.flatMap (slides x u []))

def total (o : F2Ops R) (e : Fin q → R) : List (Word q) → R
  | [] => o.z
  | w::ws => o.a (term w R o e) (total o e ws)

theorem totalCat (o : F2Ops R) (e : Fin q → R) (ws zs : List (Word q)) :
    total o e (ws ++ zs) = o.a (total o e ws) (total o e zs) := by
  induction ws with
  | nil => exact (o.az _).symm
  | cons w ws ih => simp only [List.cons_append,total,ih,o.aa]

theorem shuffle (o : F2Ops R) (a b c d : R) :
    o.a (o.a a b) (o.a c d) = o.a (o.a a c) (o.a b d) := by
  rw [o.aa,← o.aa b c,o.ac b c,o.aa c b,← o.aa a c]

theorem twoXor (o : F2Ops R) (x u : R) :
    o.a (o.m x u) (o.m (o.a o.u x) (o.a o.u u)) = o.a u (o.a o.u x) := by
  rw [distRight,o.mu,o.dist x,muRight]
  let v := o.m x u
  change o.a v (o.a (o.a o.u u) (o.a x v)) = o.a u (o.a o.u x)
  rw [o.ac x v,← o.aa,shuffle,o.self,o.az,o.ac o.u u,o.aa]

theorem slideAlgebra (o : F2Ops R) (x u p a b : R) :
    o.a (o.m x (o.m u (o.m p b)))
      (o.a (o.m (o.a o.u x) (o.m (o.a o.u u) (o.m p b)))
        (o.m (o.m p (o.a o.u x)) (o.a a b))) =
    o.m p (o.a (o.m (o.a o.u x) a) (o.m u b)) := by
  rw [← o.aa,← o.ma x u,← o.ma (o.a o.u x) (o.a o.u u),← distRight,twoXor]
  rw [← o.ma _ p b,o.mc _ p,o.ma p,o.ma p,← o.dist p]
  let v := o.a o.u x
  change o.m p (o.a (o.m (o.a u v) b) (o.m v (o.a a b))) = _
  rw [distRight,o.dist v,shuffle,o.self,azRight,o.ac (o.m u b)]

theorem slidesSum (o : F2Ops R) (e : Fin q → R) (x u : Coord → Fin q)
    (is : List Coord) (pre : Word q) :
    total o e (slides x u pre is) = o.m (term pre R o e)
      (o.a (term (word x true is) R o e) (term (word u false is) R o e)) := by
  induction is generalizing pre with
  | nil =>
    change o.z = o.m (term pre R o e) (o.a o.u o.u)
    rw [o.self,mzRight]
  | cons i is ih =>
    simp only [slides,total,ih]
    have cat (p r : Word q) : term (p ++ r) R o e = o.m (term p R o e) (term r R o e) :=
      wordCat o (f2Lit o e) p r
    have cons (l : Lit q) (w : Word q) : term (l :: w) R o e = o.m (f2Lit o e l) (term w R o e) := rfl
    simp only [cons,cat,word,List.map_cons]
    change o.a (o.m (e (x i)) (o.m (e (u i)) _))
      (o.a (o.m (o.a o.u (e (x i))) (o.m (o.a o.u (e (u i))) _))
      (o.m (o.m (term pre R o e) (o.m (o.a o.u (e (x i))) o.u)) _)) = _
    rw [muRight]
    exact slideAlgebra o (e (x i)) (e (u i)) (term pre R o e)
      (term (word x true is) R o e) (term (word u false is) R o e)

theorem corrected (o : F2Ops R) (e : Fin q → R) (x u : Coord → Fin q) (rs : List (List Coord)) :
    total o e (rs.map (word u false) ++ rs.flatMap (slides x u [])) = total o e (rs.map (word x true)) := by
  rw [totalCat]
  induction rs with
  | nil => exact o.az _
  | cons s rs ih =>
    simp only [List.map_cons,List.flatMap_cons,total,totalCat,slidesSum]
    change o.a (o.a _ _) (o.a (o.m o.u _) _) = _
    rw [o.mu,shuffle,ih, o.ac (term (word x true s) R o e),← o.aa,o.self,o.az]

/-- Evaluate the symmetric multilinear polynomial with the specified
    coefficient at each cardinality, using the constant/linear split. -/
def spine (o : F2Ops R) (v : Coord → R) : List Coord → Profile → R
  | [], f => if f 0 then o.u else o.z
  | i::is, f => o.a (spine o v is f) (o.m (v i) (spine o v is (up f)))

theorem factored (o : F2Ops R) (e : Fin q → R) (x : Coord → Fin q) (b : Bool) (i : Coord)
    (ss : List (List Coord)) :
    total o e ((ss.map (i :: ·)).map (word x b)) =
      o.m (f2Lit o e (x i,b)) (total o e (ss.map (word x b))) := by
  induction ss with
  | nil => exact (mzRight o _).symm
  | cons s ss ih =>
    simp only [List.map_cons,total,ih,o.dist]
    rfl

theorem spineSum (o : F2Ops R) (e : Fin q → R) (x : Coord → Fin q) (b : Bool)
    (is : List Coord) (f : Profile) :
    total o e ((supports is f).map (word x b)) = spine o (fun i => f2Lit o e (x i,b)) is f := by
  induction is generalizing f with
  | nil =>
    cases h : f 0
    · simp [supports,spine,h,total]
    · simp only [supports,spine,h,↓reduceIte,List.map_cons,List.map_nil,total,azRight]; rfl
  | cons i is ih =>
    simp only [supports,spine,List.map_append,totalCat,factored,ih]

theorem spineDiff (o : F2Ops R) (v : Coord → R) (is : List Coord) (f : Profile) :
    spine o v is (diff f) = o.a (spine o v is f) (spine o v is (up f)) := by
  induction is generalizing f with
  | nil => cases h : f 0 <;> cases h' : f 1 <;> simp [spine,diff,up,h,h',o.self,o.az,azRight]
  | cons i is ih =>
    simp only [spine,show up (diff f) = diff (up f) from rfl,ih,o.dist]
    exact shuffle o _ _ _ _

def partitionOK : Nat → Profile → Profile → Bool → Bool
  | 0, f, g, b => xor (f 0) (g 0) == b
  | n+1, f, g, b => partitionOK n f (diff g) b && partitionOK n (up f) (up g) false

theorem partition (o : F2Ops R) (v : Coord → R) (is : List Coord) (f g : Profile) (b : Bool)
    (h : partitionOK is.length f g b = true) :
    o.a (spine o v is f) (spine o (fun i => o.a o.u (v i)) is g) = if b then o.u else o.z := by
  induction is generalizing f g b with
  | nil =>
    simp only [List.length_nil,partitionOK,beq_iff_eq] at h
    subst b
    cases h : f 0 <;> cases k : g 0 <;> simp [spine,h,k,o.self,o.az,azRight]
  | cons i is ih =>
    simp only [List.length_cons,partitionOK,Bool.and_eq_true] at h
    have lo := ih f (diff g) b h.1
    have hi := ih (up f) (up g) false h.2
    rw [spineDiff] at lo
    simp only [Bool.false_eq_true,↓reduceIte] at hi
    rw [spine,spine,distRight,o.mu,← o.aa (spine o _ is g),shuffle,← o.dist,hi,mzRight,azRight,lo]

theorem whole (o : F2Ops R) (e : Fin q → R) (x u : Coord → Fin q) : total o e (needs x u) = o.u := by
  unfold needs
  rw [totalCat,corrected,spineSum,spineSum]
  exact partition o (fun i => e (x i)) (List.finRange 8) left right true (by decide +kernel)

theorem accumulate (cl : Rows q m) (d : Nat) (ls : List (Word q))
    (h : ∀ l ∈ ls, Can cl d l) : Lifted cl true d (fun _ o e => total o e ls) := by
  induction ls with
  | nil => exact ⟨[],by simp,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨p,hp,hs,hw⟩ := h l (by simp)
    have a : Lifted cl true d (term l) := ⟨p,hp,hs,fun _ => hw⟩
    exact a.add (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem assemble (cl : Rows q m) (d : Nat) (x u : Coord → Fin q)
    (h : ∀ l ∈ needs x u, Can cl d l) : HasRef cl d := by
  obtain ⟨p,hp,hs,hw⟩ := accumulate cl d _ h
  exact ⟨p,hp,fun _ o e => (hs _ o e).trans (whole o e x u),hw rfl⟩

end P06.Upper
end

section
namespace P06.Upper.Fixed
open P06.Gates P06.Tail P06.Upper.Products
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- Each entry gives an output, two signed inputs and the indices of its
    three guarded AND clauses. -/
def wires (j : Fin 70) : Gate 86 416 :=
  (if j.val < 35 then (if j.val < 17 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then ⟨16,(0,false),(1,false),0,1,2⟩ else
  ⟨17,(2,false),(3,false),3,4,5⟩) else
  (if j.val < 3 then ⟨18,(2,false),(4,false),7,8,9⟩ else
  ⟨19,(2,false),(5,false),11,12,13⟩)) else
  (if j.val < 6 then (if j.val < 5 then ⟨20,(2,false),(6,false),15,16,17⟩ else
  ⟨21,(2,false),(7,false),19,20,21⟩) else
  (if j.val < 7 then ⟨22,(3,false),(4,false),23,24,25⟩ else
  ⟨23,(3,false),(5,false),27,28,29⟩))) else
  (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then ⟨24,(3,false),(6,false),31,32,33⟩ else
  ⟨25,(3,false),(7,false),35,36,37⟩) else
  (if j.val < 11 then ⟨26,(4,false),(5,false),39,40,41⟩ else
  ⟨27,(4,false),(6,false),43,44,45⟩)) else
  (if j.val < 14 then (if j.val < 13 then ⟨28,(4,false),(7,false),47,48,49⟩ else
  ⟨29,(5,false),(6,false),51,52,53⟩) else
  (if j.val < 15 then ⟨30,(5,false),(7,false),55,56,57⟩ else
  (if j.val < 16 then ⟨31,(6,false),(7,false),59,60,61⟩ else
  ⟨32,(0,false),(2,false),63,64,65⟩))))) else
  (if j.val < 26 then (if j.val < 21 then (if j.val < 19 then (if j.val < 18 then ⟨33,(0,false),(3,false),76,77,78⟩ else
  ⟨34,(0,false),(4,false),85,86,87⟩) else
  (if j.val < 20 then ⟨35,(0,false),(5,false),91,92,93⟩ else
  ⟨36,(1,false),(2,false),95,96,97⟩)) else
  (if j.val < 23 then (if j.val < 22 then ⟨37,(1,false),(3,false),108,109,110⟩ else
  ⟨38,(1,false),(4,false),117,118,119⟩) else
  (if j.val < 24 then ⟨39,(1,false),(5,false),123,124,125⟩ else
  (if j.val < 25 then ⟨40,(8,false),(9,false),142,143,144⟩ else
  ⟨41,(10,false),(11,false),145,146,147⟩)))) else
  (if j.val < 30 then (if j.val < 28 then (if j.val < 27 then ⟨42,(10,false),(12,false),152,153,154⟩ else
  ⟨43,(10,false),(13,false),158,159,160⟩) else
  (if j.val < 29 then ⟨44,(10,false),(14,false),163,164,165⟩ else
  ⟨45,(11,false),(12,false),167,168,169⟩)) else
  (if j.val < 32 then (if j.val < 31 then ⟨46,(11,false),(13,false),173,174,175⟩ else
  ⟨47,(11,false),(14,false),178,179,180⟩) else
  (if j.val < 33 then ⟨48,(12,false),(13,false),182,183,184⟩ else
  (if j.val < 34 then ⟨49,(12,false),(14,false),187,188,189⟩ else
  ⟨50,(13,false),(14,false),191,192,193⟩)))))) else
  (if j.val < 52 then (if j.val < 43 then (if j.val < 39 then (if j.val < 37 then (if j.val < 36 then ⟨51,(8,false),(10,false),195,196,197⟩ else
  ⟨52,(8,false),(11,false),208,209,210⟩) else
  (if j.val < 38 then ⟨53,(8,false),(12,false),215,216,217⟩ else
  ⟨54,(9,false),(10,false),219,220,221⟩)) else
  (if j.val < 41 then (if j.val < 40 then ⟨55,(9,false),(11,false),232,233,234⟩ else
  ⟨56,(9,false),(12,false),239,240,241⟩) else
  (if j.val < 42 then ⟨57,(12,false),(15,false),265,266,267⟩ else
  ⟨58,(13,false),(15,false),268,269,270⟩))) else
  (if j.val < 47 then (if j.val < 45 then (if j.val < 44 then ⟨59,(14,false),(15,false),271,272,273⟩ else
  ⟨60,(1,true),(11,false),279,280,281⟩) else
  (if j.val < 46 then ⟨61,(1,true),(2,true),284,285,286⟩ else
  ⟨62,(1,true),(12,false),296,297,298⟩)) else
  (if j.val < 49 then (if j.val < 48 then ⟨63,(1,true),(13,false),299,300,301⟩ else
  ⟨64,(1,true),(14,false),302,303,304⟩) else
  (if j.val < 50 then ⟨65,(1,true),(3,true),305,306,307⟩ else
  (if j.val < 51 then ⟨66,(1,true),(4,true),308,309,310⟩ else
  ⟨67,(1,true),(5,true),311,312,313⟩))))) else
  (if j.val < 61 then (if j.val < 56 then (if j.val < 54 then (if j.val < 53 then ⟨68,(2,true),(12,false),316,317,318⟩ else
  ⟨69,(2,true),(3,true),319,320,321⟩) else
  (if j.val < 55 then ⟨70,(2,true),(13,false),322,323,324⟩ else
  ⟨71,(2,true),(14,false),325,326,327⟩)) else
  (if j.val < 58 then (if j.val < 57 then ⟨72,(2,true),(4,true),328,329,330⟩ else
  ⟨73,(2,true),(5,true),331,332,333⟩) else
  (if j.val < 59 then ⟨74,(3,true),(13,false),336,337,338⟩ else
  (if j.val < 60 then ⟨75,(3,true),(4,true),339,340,341⟩ else
  ⟨76,(3,true),(14,false),342,343,344⟩)))) else
  (if j.val < 65 then (if j.val < 63 then (if j.val < 62 then ⟨77,(3,true),(5,true),345,346,347⟩ else
  ⟨78,(4,true),(14,false),350,351,352⟩) else
  (if j.val < 64 then ⟨79,(4,true),(5,true),353,354,355⟩ else
  ⟨80,(3,true),(15,false),398,399,400⟩)) else
  (if j.val < 67 then (if j.val < 66 then ⟨81,(3,true),(6,true),401,402,403⟩ else
  ⟨82,(4,true),(15,false),404,405,406⟩) else
  (if j.val < 68 then ⟨83,(4,true),(6,true),407,408,409⟩ else
  (if j.val < 69 then ⟨84,(5,true),(15,false),410,411,412⟩ else
  ⟨85,(5,true),(6,true),413,414,415⟩)))))))

theorem wiresOK : ∀ i, (wires i).ok FixedNumericLower.clauses = true := by decide +kernel

def x16 (i : Coord) : Fin 16 := ⟨i.val, by omega⟩
def u16 (i : Coord) : Fin 16 := ⟨i.val+8, by omega⟩
def x86 (i : Coord) : Fin 86 := ⟨i.val, by omega⟩
def u86 (i : Coord) : Fin 86 := ⟨i.val+8, by omega⟩

/- Lifting instructions are untrusted: each row and each packing is checked
   against both the specified clause table and the required literal word. -/
def originalRows0 : List (Fin 142) := [
  69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,
  54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,
  39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,
  24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,
  9,8,7,6,5,4]

def originalRows1 : List (Fin 142) := [
  3,2,1,0,0,125,124,123,122,121,120,120,119,118,117,
  116,115,115,114,113,112,111,111,110,109,108,108,107,106,106,
  105,105,105,105,104,103,102,101,100,100,99,98,97,96,96,
  95,94,93,93,92,91,91,90,90,90,90,89,88,87,86,
  86,85,84,83,83,82]

def originalRows2 : List (Fin 142) := [
  81,81,80,80,80,80,79,78,77,77,76,75,75,74,74,
  74,74,73,72,72,71,71,71,71,70,70,70,70,70,70,
  70,70,132,133,134,135,136,137,138,139,140,141,130,131,134,
  135,136,137,138,139,140,141,130,131,132,133,136,137,138,139,
  140,141,130,131,132,133]

def originalRows3 : List (Fin 142) := [
  134,135,138,139,140,141,130,131,132,133,134,135,136,137,140,
  141,130,131,132,133,134,135,136,137,138,139,130,131,132,133,
  134,135,136,137,138,139,140,141,128,129,134,135,136,137,138,
  139,140,141,128,129,132,133,136,137,138,139,140,141,128,129,
  132,133,134,135,138,139]

def originalRows4 : List (Fin 142) := [
  140,141,128,129,132,133,134,135,136,137,140,141,128,129,132,
  133,134,135,136,137,138,139,128,129,132,133,134,135,136,137,
  138,139,140,141,128,129,130,131,136,137,138,139,140,141,128,
  129,130,131,134,135,138,139,140,141,128,129,130,131,134,135,
  136,137,140,141,128,129]

def originalRows5 : List (Fin 142) := [
  130,131,134,135,136,137,138,139,128,129,130,131,134,135,136,
  137,138,139,140,141,128,129,130,131,132,133,138,139,140,141,
  128,129,130,131,132,133,136,137,140,141,128,129,130,131,132,
  133,136,137,138,139,128,129,130,131,132,133,136,137,138,139,
  140,141,128,129,130,131]

def originalRows6 : List (Fin 142) := [
  132,133,134,135,140,141,128,129,130,131,132,133,134,135,138,
  139,128,129,130,131,132,133,134,135,138,139,140,141,128,129,
  130,131,132,133,134,135,136,137,128,129,130,131,132,133,134,
  135,136,137,140,141,128,129,130,131,132,133,134,135,136,137,
  138,139,128,129,130,131]

def originalRows7 : List (Fin 142) := [
  132,133,134,135,136,137,138,139,140,141,126,127,134,135,136,
  137,138,139,140,141,126,127,132,133,136,137,138,139,140,141,
  126,127,132,133,134,135,138,139,140,141,126,127,132,133,134,
  135,136,137,140,141,126,127,132,133,134,135,136,137,138,139,
  126,127,132,133,134,135]

def originalRows8 : List (Fin 142) := [
  136,137,138,139,140,141,126,127,130,131,136,137,138,139,140,
  141,126,127,130,131,134,135,138,139,140,141,126,127,130,131,
  134,135,136,137,140,141,126,127,130,131,134,135,136,137,138,
  139,126,127,130,131,134,135,136,137,138,139,140,141,126,127,
  130,131,132,133,138,139]

def originalRows9 : List (Fin 142) := [
  140,141,126,127,130,131,132,133,136,137,140,141,126,127,130,
  131,132,133,136,137,138,139,126,127,130,131,132,133,136,137,
  138,139,140,141,126,127,130,131,132,133,134,135,140,141,126,
  127,130,131,132,133,134,135,138,139,126,127,130,131,132,133,
  134,135,138,139,140,141]

def originalRows10 : List (Fin 142) := [
  126,127,130,131,132,133,134,135,136,137,126,127,130,131,132,
  133,134,135,136,137,140,141,126,127,130,131,132,133,134,135,
  136,137,138,139,126,127,130,131,132,133,134,135,136,137,138,
  139,140,141,126,127,128,129,136,137,138,139,140,141,126,127,
  128,129,134,135,138,139]

def originalRows11 : List (Fin 142) := [
  140,141,126,127,128,129,134,135,136,137,140,141,126,127,128,
  129,134,135,136,137,138,139,126,127,128,129,134,135,136,137,
  138,139,140,141,126,127,128,129,132,133,138,139,140,141,126,
  127,128,129,132,133,136,137,140,141,126,127,128,129,132,133,
  136,137,138,139,126,127]

def originalRows12 : List (Fin 142) := [
  128,129,132,133,136,137,138,139,140,141,126,127,128,129,132,
  133,134,135,140,141,126,127,128,129,132,133,134,135,138,139,
  126,127,128,129,132,133,134,135,138,139,140,141,126,127,128,
  129,132,133,134,135,136,137,126,127,128,129,132,133,134,135,
  136,137,140,141,126,127]

def originalRows13 : List (Fin 142) := [
  128,129,132,133,134,135,136,137,138,139,126,127,128,129,132,
  133,134,135,136,137,138,139,140,141,126,127,128,129,130,131,
  138,139,140,141,126,127,128,129,130,131,136,137,140,141,126,
  127,128,129,130,131,136,137,138,139,126,127,128,129,130,131,
  136,137,138,139,140,141]

def originalRows14 : List (Fin 142) := [
  126,127,128,129,130,131,134,135,140,141,126,127,128,129,130,
  131,134,135,138,139,126,127,128,129,130,131,134,135,138,139,
  140,141,126,127,128,129,130,131,134,135,136,137,126,127,128,
  129,130,131,134,135,136,137,140,141,126,127,128,129,130,131,
  134,135,136,137,138,139]

def originalRows15 : List (Fin 142) := [
  126,127,128,129,130,131,134,135,136,137,138,139,140,141,126,
  127,128,129,130,131,132,133,140,141,126,127,128,129,130,131,
  132,133,138,139,126,127,128,129,130,131,132,133,138,139,140,
  141,126,127,128,129,130,131,132,133,136,137,126,127,128,129,
  130,131,132,133,136,137]

def originalRows16 : List (Fin 142) := [
  140,141,126,127,128,129,130,131,132,133,136,137,138,139,126,
  127,128,129,130,131,132,133,136,137,138,139,140,141,126,127,
  128,129,130,131,132,133,134,135,126,127,128,129,130,131,132,
  133,134,135,140,141,126,127,128,129,130,131,132,133,134,135,
  138,139,126,127,128,129]

def originalRows17 : List (Fin 142) := [
  130,131,132,133,134,135,138,139,140,141,126,127,128,129,130,
  131,132,133,134,135,136,137,126,127,128,129,130,131,132,133,
  134,135,136,137,140,141,126,127,128,129,130,131,132,133,134,
  135,136,137,138,139,126,127,128,129,130,131,132,133,134,135,
  136,137,138,139,140,141]

def originalRows : List (Fin 142) :=
  originalRows0 ++
  originalRows1 ++
  originalRows2 ++
  originalRows3 ++
  originalRows4 ++
  originalRows5 ++
  originalRows6 ++
  originalRows7 ++
  originalRows8 ++
  originalRows9 ++
  originalRows10 ++
  originalRows11 ++
  originalRows12 ++
  originalRows13 ++
  originalRows14 ++
  originalRows15 ++
  originalRows16 ++
  originalRows17

def encodedRows0 : List (Hint 416 70) := [
  .top 141 10 15 [] [],.top 140 7 15 [] [],.top 139 6 15 [] [],.top 138 6 14 [] [],
  .top 137 6 13 [] [],.top 136 3 15 [] [],.top 135 2 15 [] [],.top 134 2 14 [] [],
  .top 133 2 13 [] [],.top 132 1 15 [] [],.top 131 1 14 [] [],.top 130 1 13 [] [],
  .top 129 1 12 [] [],.top 128 1 11 [] [],.top 127 1 10 [] [],.top 126 23 15 [] [],
  .top 122 22 15 [] [],.top 121 22 14 [] [],.top 120 22 13 [] [],.top 116 21 15 [] [],
  .top 115 21 14 [] [],.top 114 21 13 [] [],.top 113 21 12 [] [],.top 112 21 11 [] [],
  .top 111 21 10 [] [],.top 107 20 15 [] [],.top 106 20 14 [] [],.top 105 20 13 [] [],
  .top 104 20 12 [] [],.top 103 20 11 [] [],.top 102 20 10 [] [],.top 101 20 9 [] [],
  .top 100 20 8 [] [],.top 99 20 7 [] [],.top 98 20 6 [] [],.top 94 19 15 [] [],
  .top 90 18 15 [] [],.top 89 18 14 [] [],.top 88 18 13 [] [],.top 84 17 15 [] [],
  .top 83 17 14 [] [],.top 82 17 13 [] [],.top 81 17 12 [] [],.top 80 17 11 [] [],
  .top 79 17 10 [] [],.top 75 16 15 [] [],.top 74 16 14 [] [],.top 73 16 13 [] [],
  .top 72 16 12 [] [],.top 71 16 11 [] [],.top 70 16 10 [] [],.top 69 16 9 [] [],
  .top 68 16 8 [] [],.top 67 16 7 [] [],.top 66 16 6 [] [],.top 62 0 15 [] [],
  .top 58 0 14 [] [],.top 54 0 13 [] [],.top 50 0 12 [] [],.top 46 0 11 [] [],
  .top 42 0 10 [] [],.top 38 0 9 [] [],.top 34 0 8 [] [],.top 30 0 7 [] [],
  .top 26 0 6 [] [],.top 22 0 5 [] []]

def encodedRows1 : List (Hint 416 70) := [
  .top 18 0 4 [] [],.top 14 0 3 [] [],.top 10 0 2 [] [],.top 6 0 1 [] [],
  .top 6 0 1 [10,15] [10,15],.top 248 29 34 [] [],.top 247 26 34 [] [],.top 246 25 34 [] [],
  .top 245 25 33 [] [],.top 244 25 32 [] [],.top 243 25 32 [] [],.top 243 25 32 [43] [],
  .top 242 40 34 [] [],.top 238 39 34 [] [],.top 237 39 33 [] [],.top 236 39 32 [] [],
  .top 235 39 32 [] [],.top 235 39 32 [43] [],.top 231 38 34 [] [],.top 230 38 33 [] [],
  .top 229 38 32 [] [],.top 228 38 32 [] [],.top 228 38 32 [43] [],.top 227 38 31 [] [],
  .top 226 38 30 [] [],.top 225 38 30 [] [],.top 225 38 30 [43] [],.top 224 38 29 [] [],
  .top 223 38 29 [] [],.top 223 38 29 [43] [],.top 222 38 29 [] [],.top 222 38 29 [42] [],
  .top 222 38 29 [34] [],.top 222 38 29 [34] [43],.top 218 37 34 [] [],.top 214 36 34 [] [],
  .top 213 36 33 [] [],.top 212 36 32 [] [],.top 211 36 32 [] [],.top 211 36 32 [43] [],
  .top 207 35 34 [] [],.top 206 35 33 [] [],.top 205 35 32 [] [],.top 204 35 32 [] [],
  .top 204 35 32 [43] [],.top 203 35 31 [] [],.top 202 35 30 [] [],.top 201 35 30 [] [],
  .top 201 35 30 [43] [],.top 200 35 29 [] [],.top 199 35 29 [] [],.top 199 35 29 [43] [],
  .top 198 35 29 [] [],.top 198 35 29 [42] [],.top 198 35 29 [34] [],.top 198 35 29 [34] [43],
  .top 194 24 34 [] [],.top 190 24 33 [] [],.top 186 24 32 [] [],.top 185 24 32 [] [],
  .top 185 24 32 [43] [],.top 181 24 31 [] [],.top 177 24 30 [] [],.top 176 24 30 [] [],
  .top 176 24 30 [43] [],.top 172 24 29 [] []]

def encodedRows2 : List (Hint 416 70) := [
  .top 171 24 29 [] [],.top 171 24 29 [43] [],.top 170 24 29 [] [],.top 170 24 29 [42] [],
  .top 170 24 29 [34] [],.top 170 24 29 [34] [43],.top 166 24 28 [] [],.top 162 24 27 [] [],
  .top 161 24 27 [] [],.top 161 24 27 [43] [],.top 157 24 26 [] [],.top 156 24 26 [] [],
  .top 156 24 26 [43] [],.top 155 24 26 [] [],.top 155 24 26 [42] [],.top 155 24 26 [34] [],
  .top 155 24 26 [34] [43],.top 151 24 25 [] [],.top 150 24 25 [] [],.top 150 24 25 [43] [],
  .top 149 24 25 [] [],.top 149 24 25 [42] [],.top 149 24 25 [34] [],.top 149 24 25 [34] [43],
  .top 148 24 25 [] [],.top 148 24 25 [41] [],.top 148 24 25 [33] [],.top 148 24 25 [33] [43],
  .top 148 24 25 [32] [],.top 148 24 25 [32] [42],.top 148 24 25 [32] [34],.top 148 24 25 [32,43] [34],
  .direct 388 [34],.direct 389 [34],.direct 390 [34],.direct 391 [34],
  .direct 392 [62],.direct 393 [62],.direct 394 [63],.direct 395 [63],
  .direct 396 [63],.direct 397 [63],.direct 386 [34],.direct 387 [34],
  .direct 378 [34],.direct 379 [34],.direct 380 [62],.direct 381 [62],
  .direct 382 [63],.direct 383 [63],.direct 384 [63],.direct 385 [63],
  .direct 374 [34],.direct 375 [34],.direct 376 [34],.direct 377 [34],
  .direct 380 [60],.direct 381 [60],.direct 382 [61],.direct 383 [61],
  .direct 384 [61],.direct 385 [61],.direct 374 [33],.direct 375 [33],
  .direct 376 [33],.direct 377 [33]]

def encodedRows3 : List (Hint 416 70) := [
  .direct 378 [60],.direct 379 [60],.direct 382 [59],.direct 383 [59],
  .direct 384 [59],.direct 385 [59],.direct 374 [32],.direct 375 [32],
  .direct 376 [32],.direct 377 [32],.direct 378 [58],.direct 379 [58],
  .direct 380 [59],.direct 381 [59],.direct 384 [59],.direct 385 [59],
  .direct 374 [32],.direct 375 [32],.direct 376 [32],.direct 377 [32],
  .direct 378 [58],.direct 379 [58],.direct 380 [59],.direct 381 [59],
  .direct 382 [59],.direct 383 [59],.direct 374 [32,43],.direct 375 [32,43],
  .direct 376 [32,43],.direct 377 [32,43],.direct 378 [58,43],.direct 379 [58,43],
  .direct 380 [59,43],.direct 381 [59,43],.direct 382 [59,68],.direct 383 [59,68],
  .direct 384 [59,69],.direct 385 [59,69],.direct 372 [34],.direct 373 [34],
  .direct 362 [34],.direct 363 [34],.direct 364 [62],.direct 365 [62],
  .direct 366 [63],.direct 367 [63],.direct 368 [63],.direct 369 [63],
  .direct 370 [34],.direct 371 [34],.direct 360 [34],.direct 361 [34],
  .direct 364 [60],.direct 365 [60],.direct 366 [61],.direct 367 [61],
  .direct 368 [61],.direct 369 [61],.direct 370 [33],.direct 371 [33],
  .direct 360 [33],.direct 361 [33],.direct 362 [60],.direct 363 [60],
  .direct 366 [59],.direct 367 [59]]

def encodedRows4 : List (Hint 416 70) := [
  .direct 368 [59],.direct 369 [59],.direct 370 [32],.direct 371 [32],
  .direct 360 [32],.direct 361 [32],.direct 362 [58],.direct 363 [58],
  .direct 364 [59],.direct 365 [59],.direct 368 [59],.direct 369 [59],
  .direct 370 [32],.direct 371 [32],.direct 360 [32],.direct 361 [32],
  .direct 362 [58],.direct 363 [58],.direct 364 [59],.direct 365 [59],
  .direct 366 [59],.direct 367 [59],.direct 370 [32,43],.direct 371 [32,43],
  .direct 360 [32,43],.direct 361 [32,43],.direct 362 [58,43],.direct 363 [58,43],
  .direct 364 [59,43],.direct 365 [59,43],.direct 366 [59,68],.direct 367 [59,68],
  .direct 368 [59,69],.direct 369 [59,69],.direct 356 [34],.direct 357 [34],
  .direct 358 [34],.direct 359 [34],.direct 364 [55],.direct 365 [55],
  .direct 366 [57],.direct 367 [57],.direct 368 [57],.direct 369 [57],
  .direct 356 [33],.direct 357 [33],.direct 358 [33],.direct 359 [33],
  .direct 362 [55],.direct 363 [55],.direct 366 [56],.direct 367 [56],
  .direct 368 [56],.direct 369 [56],.direct 356 [32],.direct 357 [32],
  .direct 358 [32],.direct 359 [32],.direct 362 [54],.direct 363 [54],
  .direct 364 [56],.direct 365 [56],.direct 368 [56],.direct 369 [56],
  .direct 356 [32],.direct 357 [32]]

def encodedRows5 : List (Hint 416 70) := [
  .direct 358 [32],.direct 359 [32],.direct 362 [54],.direct 363 [54],
  .direct 364 [56],.direct 365 [56],.direct 366 [56],.direct 367 [56],
  .direct 356 [32,43],.direct 357 [32,43],.direct 358 [32,43],.direct 359 [32,43],
  .direct 362 [54,43],.direct 363 [54,43],.direct 364 [56,43],.direct 365 [56,43],
  .direct 366 [56,68],.direct 367 [56,68],.direct 368 [56,69],.direct 369 [56,69],
  .direct 356 [31],.direct 357 [31],.direct 358 [31],.direct 359 [31],
  .direct 360 [55],.direct 361 [55],.direct 366 [53],.direct 367 [53],
  .direct 368 [53],.direct 369 [53],.direct 356 [30],.direct 357 [30],
  .direct 358 [30],.direct 359 [30],.direct 360 [54],.direct 361 [54],
  .direct 364 [53],.direct 365 [53],.direct 368 [53],.direct 369 [53],
  .direct 356 [30],.direct 357 [30],.direct 358 [30],.direct 359 [30],
  .direct 360 [54],.direct 361 [54],.direct 364 [53],.direct 365 [53],
  .direct 366 [53],.direct 367 [53],.direct 356 [30,43],.direct 357 [30,43],
  .direct 358 [30,43],.direct 359 [30,43],.direct 360 [54,43],.direct 361 [54,43],
  .direct 364 [53,43],.direct 365 [53,43],.direct 366 [53,68],.direct 367 [53,68],
  .direct 368 [53,69],.direct 369 [53,69],.direct 356 [29],.direct 357 [29],
  .direct 358 [29],.direct 359 [29]]

def encodedRows6 : List (Hint 416 70) := [
  .direct 360 [52],.direct 361 [52],.direct 362 [53],.direct 363 [53],
  .direct 368 [53],.direct 369 [53],.direct 356 [29],.direct 357 [29],
  .direct 358 [29],.direct 359 [29],.direct 360 [52],.direct 361 [52],
  .direct 362 [53],.direct 363 [53],.direct 366 [53],.direct 367 [53],
  .direct 356 [29,43],.direct 357 [29,43],.direct 358 [29,43],.direct 359 [29,43],
  .direct 360 [52,43],.direct 361 [52,43],.direct 362 [53,43],.direct 363 [53,43],
  .direct 366 [53,66],.direct 367 [53,66],.direct 368 [53,67],.direct 369 [53,67],
  .direct 356 [29],.direct 357 [29],.direct 358 [29],.direct 359 [29],
  .direct 360 [52],.direct 361 [52],.direct 362 [53],.direct 363 [53],
  .direct 364 [53],.direct 365 [53],.direct 356 [29,42],.direct 357 [29,42],
  .direct 358 [29,42],.direct 359 [29,42],.direct 360 [52,42],.direct 361 [52,42],
  .direct 362 [53,42],.direct 363 [53,42],.direct 364 [53,66],.direct 365 [53,66],
  .direct 368 [53,63],.direct 369 [53,63],.direct 356 [29,34],.direct 357 [29,34],
  .direct 358 [29,34],.direct 359 [29,34],.direct 360 [52,34],.direct 361 [52,34],
  .direct 362 [53,34],.direct 363 [53,34],.direct 364 [53,62],.direct 365 [53,62],
  .direct 366 [53,63],.direct 367 [53,63],.direct 356 [29,34],.direct 357 [29,34],
  .direct 358 [29,34],.direct 359 [29,34]]

def encodedRows7 : List (Hint 416 70) := [
  .direct 360 [52,34],.direct 361 [52,34],.direct 362 [53,34],.direct 363 [53,34],
  .direct 364 [53,62],.direct 365 [53,62],.direct 366 [53,63],.direct 367 [53,63],
  .direct 368 [53,63],.direct 369 [53,63],.direct 348 [34],.direct 349 [34],
  .direct 288 [34],.direct 289 [34],.direct 290 [62],.direct 291 [62],
  .direct 292 [63],.direct 293 [63],.direct 294 [63],.direct 295 [63],
  .direct 334 [34],.direct 335 [34],.direct 283 [34],.direct 287 [34],
  .direct 290 [60],.direct 291 [60],.direct 292 [61],.direct 293 [61],
  .direct 294 [61],.direct 295 [61],.direct 334 [33],.direct 335 [33],
  .direct 283 [33],.direct 287 [33],.direct 288 [60],.direct 289 [60],
  .direct 292 [59],.direct 293 [59],.direct 294 [59],.direct 295 [59],
  .direct 334 [32],.direct 335 [32],.direct 283 [32],.direct 287 [32],
  .direct 288 [58],.direct 289 [58],.direct 290 [59],.direct 291 [59],
  .direct 294 [59],.direct 295 [59],.direct 334 [32],.direct 335 [32],
  .direct 283 [32],.direct 287 [32],.direct 288 [58],.direct 289 [58],
  .direct 290 [59],.direct 291 [59],.direct 292 [59],.direct 293 [59],
  .direct 334 [32,43],.direct 335 [32,43],.direct 283 [32,43],.direct 287 [32,43],
  .direct 288 [58,43],.direct 289 [58,43]]

def encodedRows8 : List (Hint 416 70) := [
  .direct 290 [59,43],.direct 291 [59,43],.direct 292 [59,68],.direct 293 [59,68],
  .direct 294 [59,69],.direct 295 [59,69],.direct 314 [34],.direct 315 [34],
  .direct 278 [34],.direct 282 [34],.direct 290 [55],.direct 291 [55],
  .direct 292 [57],.direct 293 [57],.direct 294 [57],.direct 295 [57],
  .direct 314 [33],.direct 315 [33],.direct 278 [33],.direct 282 [33],
  .direct 288 [55],.direct 289 [55],.direct 292 [56],.direct 293 [56],
  .direct 294 [56],.direct 295 [56],.direct 314 [32],.direct 315 [32],
  .direct 278 [32],.direct 282 [32],.direct 288 [54],.direct 289 [54],
  .direct 290 [56],.direct 291 [56],.direct 294 [56],.direct 295 [56],
  .direct 314 [32],.direct 315 [32],.direct 278 [32],.direct 282 [32],
  .direct 288 [54],.direct 289 [54],.direct 290 [56],.direct 291 [56],
  .direct 292 [56],.direct 293 [56],.direct 314 [32,43],.direct 315 [32,43],
  .direct 278 [32,43],.direct 282 [32,43],.direct 288 [54,43],.direct 289 [54,43],
  .direct 290 [56,43],.direct 291 [56,43],.direct 292 [56,68],.direct 293 [56,68],
  .direct 294 [56,69],.direct 295 [56,69],.direct 314 [31],.direct 315 [31],
  .direct 278 [31],.direct 282 [31],.direct 283 [55],.direct 287 [55],
  .direct 292 [53],.direct 293 [53]]

def encodedRows9 : List (Hint 416 70) := [
  .direct 294 [53],.direct 295 [53],.direct 314 [30],.direct 315 [30],
  .direct 278 [30],.direct 282 [30],.direct 283 [54],.direct 287 [54],
  .direct 290 [53],.direct 291 [53],.direct 294 [53],.direct 295 [53],
  .direct 314 [30],.direct 315 [30],.direct 278 [30],.direct 282 [30],
  .direct 283 [54],.direct 287 [54],.direct 290 [53],.direct 291 [53],
  .direct 292 [53],.direct 293 [53],.direct 314 [30,43],.direct 315 [30,43],
  .direct 278 [30,43],.direct 282 [30,43],.direct 283 [54,43],.direct 287 [54,43],
  .direct 290 [53,43],.direct 291 [53,43],.direct 292 [53,68],.direct 293 [53,68],
  .direct 294 [53,69],.direct 295 [53,69],.direct 314 [29],.direct 315 [29],
  .direct 278 [29],.direct 282 [29],.direct 283 [52],.direct 287 [52],
  .direct 288 [53],.direct 289 [53],.direct 294 [53],.direct 295 [53],
  .direct 314 [29],.direct 315 [29],.direct 278 [29],.direct 282 [29],
  .direct 283 [52],.direct 287 [52],.direct 288 [53],.direct 289 [53],
  .direct 292 [53],.direct 293 [53],.direct 314 [29,43],.direct 315 [29,43],
  .direct 278 [29,43],.direct 282 [29,43],.direct 283 [52,43],.direct 287 [52,43],
  .direct 288 [53,43],.direct 289 [53,43],.direct 292 [53,66],.direct 293 [53,66],
  .direct 294 [53,67],.direct 295 [53,67]]

def encodedRows10 : List (Hint 416 70) := [
  .direct 314 [29],.direct 315 [29],.direct 278 [29],.direct 282 [29],
  .direct 283 [52],.direct 287 [52],.direct 288 [53],.direct 289 [53],
  .direct 290 [53],.direct 291 [53],.direct 314 [29,42],.direct 315 [29,42],
  .direct 278 [29,42],.direct 282 [29,42],.direct 283 [52,42],.direct 287 [52,42],
  .direct 288 [53,42],.direct 289 [53,42],.direct 290 [53,66],.direct 291 [53,66],
  .direct 294 [53,63],.direct 295 [53,63],.direct 314 [29,34],.direct 315 [29,34],
  .direct 278 [29,34],.direct 282 [29,34],.direct 283 [52,34],.direct 287 [52,34],
  .direct 288 [53,34],.direct 289 [53,34],.direct 290 [53,62],.direct 291 [53,62],
  .direct 292 [53,63],.direct 293 [53,63],.direct 314 [29,34],.direct 315 [29,34],
  .direct 278 [29,34],.direct 282 [29,34],.direct 283 [52,34],.direct 287 [52,34],
  .direct 288 [53,34],.direct 289 [53,34],.direct 290 [53,62],.direct 291 [53,62],
  .direct 292 [53,63],.direct 293 [53,63],.direct 294 [53,63],.direct 295 [53,63],
  .direct 274 [34],.direct 275 [34],.direct 276 [34],.direct 277 [34],
  .direct 290 [48],.direct 291 [48],.direct 292 [51],.direct 293 [51],
  .direct 294 [51],.direct 295 [51],.direct 274 [33],.direct 275 [33],
  .direct 276 [33],.direct 277 [33],.direct 288 [48],.direct 289 [48],
  .direct 292 [50],.direct 293 [50]]

def encodedRows11 : List (Hint 416 70) := [
  .direct 294 [50],.direct 295 [50],.direct 274 [32],.direct 275 [32],
  .direct 276 [32],.direct 277 [32],.direct 288 [47],.direct 289 [47],
  .direct 290 [50],.direct 291 [50],.direct 294 [50],.direct 295 [50],
  .direct 274 [32],.direct 275 [32],.direct 276 [32],.direct 277 [32],
  .direct 288 [47],.direct 289 [47],.direct 290 [50],.direct 291 [50],
  .direct 292 [50],.direct 293 [50],.direct 274 [32,43],.direct 275 [32,43],
  .direct 276 [32,43],.direct 277 [32,43],.direct 288 [47,43],.direct 289 [47,43],
  .direct 290 [50,43],.direct 291 [50,43],.direct 292 [50,68],.direct 293 [50,68],
  .direct 294 [50,69],.direct 295 [50,69],.direct 274 [31],.direct 275 [31],
  .direct 276 [31],.direct 277 [31],.direct 283 [48],.direct 287 [48],
  .direct 292 [49],.direct 293 [49],.direct 294 [49],.direct 295 [49],
  .direct 274 [30],.direct 275 [30],.direct 276 [30],.direct 277 [30],
  .direct 283 [47],.direct 287 [47],.direct 290 [49],.direct 291 [49],
  .direct 294 [49],.direct 295 [49],.direct 274 [30],.direct 275 [30],
  .direct 276 [30],.direct 277 [30],.direct 283 [47],.direct 287 [47],
  .direct 290 [49],.direct 291 [49],.direct 292 [49],.direct 293 [49],
  .direct 274 [30,43],.direct 275 [30,43]]

def encodedRows12 : List (Hint 416 70) := [
  .direct 276 [30,43],.direct 277 [30,43],.direct 283 [47,43],.direct 287 [47,43],
  .direct 290 [49,43],.direct 291 [49,43],.direct 292 [49,68],.direct 293 [49,68],
  .direct 294 [49,69],.direct 295 [49,69],.direct 274 [29],.direct 275 [29],
  .direct 276 [29],.direct 277 [29],.direct 283 [46],.direct 287 [46],
  .direct 288 [49],.direct 289 [49],.direct 294 [49],.direct 295 [49],
  .direct 274 [29],.direct 275 [29],.direct 276 [29],.direct 277 [29],
  .direct 283 [46],.direct 287 [46],.direct 288 [49],.direct 289 [49],
  .direct 292 [49],.direct 293 [49],.direct 274 [29,43],.direct 275 [29,43],
  .direct 276 [29,43],.direct 277 [29,43],.direct 283 [46,43],.direct 287 [46,43],
  .direct 288 [49,43],.direct 289 [49,43],.direct 292 [49,66],.direct 293 [49,66],
  .direct 294 [49,67],.direct 295 [49,67],.direct 274 [29],.direct 275 [29],
  .direct 276 [29],.direct 277 [29],.direct 283 [46],.direct 287 [46],
  .direct 288 [49],.direct 289 [49],.direct 290 [49],.direct 291 [49],
  .direct 274 [29,42],.direct 275 [29,42],.direct 276 [29,42],.direct 277 [29,42],
  .direct 283 [46,42],.direct 287 [46,42],.direct 288 [49,42],.direct 289 [49,42],
  .direct 290 [49,66],.direct 291 [49,66],.direct 294 [49,63],.direct 295 [49,63],
  .direct 274 [29,34],.direct 275 [29,34]]

def encodedRows13 : List (Hint 416 70) := [
  .direct 276 [29,34],.direct 277 [29,34],.direct 283 [46,34],.direct 287 [46,34],
  .direct 288 [49,34],.direct 289 [49,34],.direct 290 [49,62],.direct 291 [49,62],
  .direct 292 [49,63],.direct 293 [49,63],.direct 274 [29,34],.direct 275 [29,34],
  .direct 276 [29,34],.direct 277 [29,34],.direct 283 [46,34],.direct 287 [46,34],
  .direct 288 [49,34],.direct 289 [49,34],.direct 290 [49,62],.direct 291 [49,62],
  .direct 292 [49,63],.direct 293 [49,63],.direct 294 [49,63],.direct 295 [49,63],
  .direct 274 [28],.direct 275 [28],.direct 276 [28],.direct 277 [28],
  .direct 278 [48],.direct 282 [48],.direct 292 [45],.direct 293 [45],
  .direct 294 [45],.direct 295 [45],.direct 274 [27],.direct 275 [27],
  .direct 276 [27],.direct 277 [27],.direct 278 [47],.direct 282 [47],
  .direct 290 [45],.direct 291 [45],.direct 294 [45],.direct 295 [45],
  .direct 274 [27],.direct 275 [27],.direct 276 [27],.direct 277 [27],
  .direct 278 [47],.direct 282 [47],.direct 290 [45],.direct 291 [45],
  .direct 292 [45],.direct 293 [45],.direct 274 [27,43],.direct 275 [27,43],
  .direct 276 [27,43],.direct 277 [27,43],.direct 278 [47,43],.direct 282 [47,43],
  .direct 290 [45,43],.direct 291 [45,43],.direct 292 [45,68],.direct 293 [45,68],
  .direct 294 [45,69],.direct 295 [45,69]]

def encodedRows14 : List (Hint 416 70) := [
  .direct 274 [26],.direct 275 [26],.direct 276 [26],.direct 277 [26],
  .direct 278 [46],.direct 282 [46],.direct 288 [45],.direct 289 [45],
  .direct 294 [45],.direct 295 [45],.direct 274 [26],.direct 275 [26],
  .direct 276 [26],.direct 277 [26],.direct 278 [46],.direct 282 [46],
  .direct 288 [45],.direct 289 [45],.direct 292 [45],.direct 293 [45],
  .direct 274 [26,43],.direct 275 [26,43],.direct 276 [26,43],.direct 277 [26,43],
  .direct 278 [46,43],.direct 282 [46,43],.direct 288 [45,43],.direct 289 [45,43],
  .direct 292 [45,66],.direct 293 [45,66],.direct 294 [45,67],.direct 295 [45,67],
  .direct 274 [26],.direct 275 [26],.direct 276 [26],.direct 277 [26],
  .direct 278 [46],.direct 282 [46],.direct 288 [45],.direct 289 [45],
  .direct 290 [45],.direct 291 [45],.direct 274 [26,42],.direct 275 [26,42],
  .direct 276 [26,42],.direct 277 [26,42],.direct 278 [46,42],.direct 282 [46,42],
  .direct 288 [45,42],.direct 289 [45,42],.direct 290 [45,66],.direct 291 [45,66],
  .direct 294 [45,63],.direct 295 [45,63],.direct 274 [26,34],.direct 275 [26,34],
  .direct 276 [26,34],.direct 277 [26,34],.direct 278 [46,34],.direct 282 [46,34],
  .direct 288 [45,34],.direct 289 [45,34],.direct 290 [45,62],.direct 291 [45,62],
  .direct 292 [45,63],.direct 293 [45,63]]

def encodedRows15 : List (Hint 416 70) := [
  .direct 274 [26,34],.direct 275 [26,34],.direct 276 [26,34],.direct 277 [26,34],
  .direct 278 [46,34],.direct 282 [46,34],.direct 288 [45,34],.direct 289 [45,34],
  .direct 290 [45,62],.direct 291 [45,62],.direct 292 [45,63],.direct 293 [45,63],
  .direct 294 [45,63],.direct 295 [45,63],.direct 274 [25],.direct 275 [25],
  .direct 276 [25],.direct 277 [25],.direct 278 [44],.direct 282 [44],
  .direct 283 [45],.direct 287 [45],.direct 294 [45],.direct 295 [45],
  .direct 274 [25],.direct 275 [25],.direct 276 [25],.direct 277 [25],
  .direct 278 [44],.direct 282 [44],.direct 283 [45],.direct 287 [45],
  .direct 292 [45],.direct 293 [45],.direct 274 [25,43],.direct 275 [25,43],
  .direct 276 [25,43],.direct 277 [25,43],.direct 278 [44,43],.direct 282 [44,43],
  .direct 283 [45,43],.direct 287 [45,43],.direct 292 [45,64],.direct 293 [45,64],
  .direct 294 [45,65],.direct 295 [45,65],.direct 274 [25],.direct 275 [25],
  .direct 276 [25],.direct 277 [25],.direct 278 [44],.direct 282 [44],
  .direct 283 [45],.direct 287 [45],.direct 290 [45],.direct 291 [45],
  .direct 274 [25,42],.direct 275 [25,42],.direct 276 [25,42],.direct 277 [25,42],
  .direct 278 [44,42],.direct 282 [44,42],.direct 283 [45,42],.direct 287 [45,42],
  .direct 290 [45,64],.direct 291 [45,64]]

def encodedRows16 : List (Hint 416 70) := [
  .direct 294 [45,61],.direct 295 [45,61],.direct 274 [25,34],.direct 275 [25,34],
  .direct 276 [25,34],.direct 277 [25,34],.direct 278 [44,34],.direct 282 [44,34],
  .direct 283 [45,34],.direct 287 [45,34],.direct 290 [45,60],.direct 291 [45,60],
  .direct 292 [45,61],.direct 293 [45,61],.direct 274 [25,34],.direct 275 [25,34],
  .direct 276 [25,34],.direct 277 [25,34],.direct 278 [44,34],.direct 282 [44,34],
  .direct 283 [45,34],.direct 287 [45,34],.direct 290 [45,60],.direct 291 [45,60],
  .direct 292 [45,61],.direct 293 [45,61],.direct 294 [45,61],.direct 295 [45,61],
  .direct 274 [25],.direct 275 [25],.direct 276 [25],.direct 277 [25],
  .direct 278 [44],.direct 282 [44],.direct 283 [45],.direct 287 [45],
  .direct 288 [45],.direct 289 [45],.direct 274 [25,41],.direct 275 [25,41],
  .direct 276 [25,41],.direct 277 [25,41],.direct 278 [44,41],.direct 282 [44,41],
  .direct 283 [45,41],.direct 287 [45,41],.direct 288 [45,64],.direct 289 [45,64],
  .direct 294 [45,59],.direct 295 [45,59],.direct 274 [25,33],.direct 275 [25,33],
  .direct 276 [25,33],.direct 277 [25,33],.direct 278 [44,33],.direct 282 [44,33],
  .direct 283 [45,33],.direct 287 [45,33],.direct 288 [45,60],.direct 289 [45,60],
  .direct 292 [45,59],.direct 293 [45,59],.direct 274 [25,33],.direct 275 [25,33],
  .direct 276 [25,33],.direct 277 [25,33]]

def encodedRows17 : List (Hint 416 70) := [
  .direct 278 [44,33],.direct 282 [44,33],.direct 283 [45,33],.direct 287 [45,33],
  .direct 288 [45,60],.direct 289 [45,60],.direct 292 [45,59],.direct 293 [45,59],
  .direct 294 [45,59],.direct 295 [45,59],.direct 274 [25,32],.direct 275 [25,32],
  .direct 276 [25,32],.direct 277 [25,32],.direct 278 [44,32],.direct 282 [44,32],
  .direct 283 [45,32],.direct 287 [45,32],.direct 288 [45,58],.direct 289 [45,58],
  .direct 290 [45,59],.direct 291 [45,59],.direct 274 [25,32],.direct 275 [25,32],
  .direct 276 [25,32],.direct 277 [25,32],.direct 278 [44,32],.direct 282 [44,32],
  .direct 283 [45,32],.direct 287 [45,32],.direct 288 [45,58],.direct 289 [45,58],
  .direct 290 [45,59],.direct 291 [45,59],.direct 294 [45,59],.direct 295 [45,59],
  .direct 274 [25,32],.direct 275 [25,32],.direct 276 [25,32],.direct 277 [25,32],
  .direct 278 [44,32],.direct 282 [44,32],.direct 283 [45,32],.direct 287 [45,32],
  .direct 288 [45,58],.direct 289 [45,58],.direct 290 [45,59],.direct 291 [45,59],
  .direct 292 [45,59],.direct 293 [45,59],.direct 274 [25,32,43],.direct 275 [25,32,43],
  .direct 276 [25,32,43],.direct 277 [25,32,43],.direct 278 [44,32,43],.direct 282 [44,32,43],
  .direct 283 [45,32,43],.direct 287 [45,32,43],.direct 288 [45,58,43],.direct 289 [45,58,43],
  .direct 290 [45,59,43],.direct 291 [45,59,43],.direct 292 [45,59,68],.direct 293 [45,59,68],
  .direct 294 [45,59,69],.direct 295 [45,59,69]]

def encodedRows : List (Hint 416 70) :=
  encodedRows0 ++
  encodedRows1 ++
  encodedRows2 ++
  encodedRows3 ++
  encodedRows4 ++
  encodedRows5 ++
  encodedRows6 ++
  encodedRows7 ++
  encodedRows8 ++
  encodedRows9 ++
  encodedRows10 ++
  encodedRows11 ++
  encodedRows12 ++
  encodedRows13 ++
  encodedRows14 ++
  encodedRows15 ++
  encodedRows16 ++
  encodedRows17

theorem old_upper : HasRef FixedOriginalLower.clauses 8 := by
  apply assemble _ _ x16 u16
  exact allCovered_sound (oldCheck FixedOriginalLower.clauses) _ oldSound
    originalRows (needs x16 u16) (by decide +kernel)

theorem new_upper : HasRef FixedNumericLower.clauses 4 := by
  apply assemble _ _ x86 u86
  exact allCovered_sound (checkNew FixedNumericLower.clauses wires) _ (newSound wiresOK)
    encodedRows (needs x86 u86) (by decide +kernel)

end P06.Upper.Fixed
end

theorem solution :
    P06.Tail.ExactMin P06.Tail.FixedOriginalLower.clauses 8 ∧
    P06.Tail.ExactMin P06.Tail.FixedNumericLower.clauses 4 :=
  ⟨⟨P06.Upper.Fixed.old_upper, P06.Tail.old_min_bound⟩,
   ⟨P06.Upper.Fixed.new_upper, P06.Tail.new_min_bound⟩⟩
