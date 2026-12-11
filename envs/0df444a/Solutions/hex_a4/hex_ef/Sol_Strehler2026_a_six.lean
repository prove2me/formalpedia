-- Prove2me | solution 1 for Strehler2026.a_six
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:16:50.002084+00:00
-- url     : https://prove2.me/submissions/fb051cee-4802-4357-823f-c15c093032c3

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Theorems.hex_0d.hex_16.Thm_Strehler2026_lower_bound
import Theorems.hex_81.hex_51.Thm_Strehler2026_defect_ge_events
import Theorems.hex_bd.hex_30.Thm_Strehler2026_move_balance
import Theorems.hex_3b.hex_4e.Thm_Strehler2026_potential_values
import Mathlib

namespace Strehler2026
namespace ASix

/-! ### A computable model of positions -/

/-- A computable position: each pile is an ordered pair of cards. -/
abbrev St := List (ℕ × ℕ)

def pile (p : ℕ × ℕ) : Multiset ℕ := {p.1, p.2}

def toPos (s : St) : Position := s.map pile

def mk (u v : ℕ) : ℕ × ℕ := bif Nat.ble u v then (u, v) else (v, u)

lemma pile_mk (u v : ℕ) : pile (mk u v) = {u, v} := by
  unfold mk pile
  cases Nat.ble u v
  · exact Multiset.pair_comm _ _
  · rfl

lemma mk_lt {u v : ℕ} (hu : u < 8) (hv : v < 8) : (mk u v).1 < 8 ∧ (mk u v).2 < 8 := by
  unfold mk
  cases Nat.ble u v
  · exact ⟨hv, hu⟩
  · exact ⟨hu, hv⟩

lemma pair_eq {a b x z : ℕ} (h : ({a, b} : Multiset ℕ) = {x, z}) :
    (a = x ∧ b = z) ∨ (a = z ∧ b = x) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_eq_cons] at h
  rcases h with ⟨rfl, h⟩ | ⟨_, cs, h1, h2⟩
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp h⟩
  · rw [Multiset.singleton_eq_cons_iff] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    exact Or.inr ⟨h2.1.symm, rfl⟩

lemma toPos_cand (x z y w : ℕ) (rest : St) :
    toPos (mk y z :: mk x w :: rest) =
      ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: toPos rest := by
  simp [toPos, pile_mk]

/-! ### The defect of a move -/

/-- Twice the weight `lam`. -/
def lam2 (x y o : ℕ) : ℕ :=
  if y < o ∧ o < x then 0 else if o = x ∨ o = y then 1 else 2

lemma lam2_eq (x y o : ℕ) : (lam2 x y o : ℚ) = 2 * lam x y o := by
  unfold lam2 lam
  split_ifs <;> norm_num

/-- A lower bound for twice the defect `3 + ΔΨ` of the move exchanging `x` and `y`. -/
def dl (x y z w : ℕ) : ℕ := if y < x then lam2 x y z + lam2 x y w else 8

lemma dl_le (pre post : Position) (x y z w : ℕ) (hxy : x ≠ y) :
    (dl x y z w : ℤ) ≤
      sumSgn (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        sumSgn (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) + 6 := by
  have hb := move_balance pre post x y z w
  unfold Psi at hb
  have key : (dl x y z w : ℚ) ≤
      (sumSgn (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) : ℚ) -
        (sumSgn (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) : ℚ) + 6 := by
    rcases lt_or_gt_of_ne hxy with h | h
    · have h2 := hb.2 h
      have : dl x y z w = 8 := by unfold dl; rw [if_neg (by omega)]
      rw [this]; push_cast; linarith
    · have h1 := hb.1 h
      have : dl x y z w = lam2 x y z + lam2 x y w := by unfold dl; rw [if_pos h]
      rw [this]; push_cast; rw [lam2_eq, lam2_eq]; linarith
  exact_mod_cast key

/-! ### Events still to come

Every move has twice its defect at least its number of events. Pile number `j` still needs
`r j` events: none if it already is the goal pile `{j+1, j+1}`, two (an opening and a closing)
if it is homogeneous but not the goal pile, one (a closing) otherwise. -/

open Classical in
/-- Indicator of a homogeneous pile. -/
noncomputable def hom (A : Multiset ℕ) : ℕ := if IsHom A then 1 else 0

lemma events_eq (P₁ P₂ Q₁ Q₂ : Multiset ℕ) :
    events P₁ P₂ Q₁ Q₂ = hom P₁ + hom Q₁ + hom P₂ + hom Q₂ := rfl

lemma isHom_pair (u v : ℕ) : IsHom ({u, v} : Multiset ℕ) ↔ u = v := by
  constructor
  · rintro ⟨c, hc⟩
    rcases pair_eq hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
  · rintro rfl
    exact ⟨u, rfl⟩

lemma hom_pair (u v : ℕ) : hom ({u, v} : Multiset ℕ) = if u = v then 1 else 0 := by
  unfold hom
  by_cases h : u = v
  · rw [if_pos ((isHom_pair u v).2 h), if_pos h]
  · rw [if_neg (fun hh => h ((isHom_pair u v).1 hh)), if_neg h]

open Classical in
/-- Events that pile number `j` (0-based) still needs. -/
noncomputable def r (j : ℕ) (A : Multiset ℕ) : ℕ :=
  if A = {j + 1, j + 1} then 0 else if IsHom A then 2 else 1

/-- `r` on an explicit pile. -/
def rS (j u v : ℕ) : ℕ := if u = v then (if u = j + 1 then 0 else 2) else 1

lemma rS_le (j u v : ℕ) : rS j u v ≤ 2 := by
  unfold rS; split_ifs <;> omega

lemma r_pair (j u v : ℕ) : r j ({u, v} : Multiset ℕ) = rS j u v := by
  unfold r rS
  by_cases h : u = v
  · subst h
    by_cases h2 : u = j + 1
    · subst h2
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
    · have hne : ¬ (({u, u} : Multiset ℕ) = {j + 1, j + 1}) := by
        intro he
        rcases pair_eq he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h2 h1
      rw [if_neg hne, if_pos ((isHom_pair u u).2 rfl), if_pos rfl, if_neg h2]
  · have hne : ¬ (({u, v} : Multiset ℕ) = {j + 1, j + 1}) := by
      intro he
      rcases pair_eq he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h (h1.trans h2.symm)
    rw [if_neg hne, if_neg (fun hh => h ((isHom_pair u v).1 hh)), if_neg h]

/-- Exchanging one card of a pile lowers `r` by at most the events of that pile. -/
lemma r_step {j x y z : ℕ} (hxy : x ≠ y) :
    r j ({x, z} : Multiset ℕ) ≤
      r j ({y, z} : Multiset ℕ) + hom ({x, z} : Multiset ℕ) + hom ({y, z} : Multiset ℕ) := by
  simp only [r_pair, hom_pair, rS]
  split_ifs <;> omega

/-- Events still to come, for the piles numbered from `j` on. -/
noncomputable def Rfrom : ℕ → Position → ℕ
  | _, [] => 0
  | j, A :: rest => r j A + Rfrom (j + 1) rest

/-- Events still to come: a lower bound for twice the total defect of any continuation
that reaches the goal. -/
noncomputable def R (p : Position) : ℕ := Rfrom 0 p

lemma Rfrom_split (post : Position) (A B : Multiset ℕ) : ∀ (pre : Position) (j : ℕ),
    Rfrom j (pre ++ A :: B :: post) =
      Rfrom j pre + r (j + pre.length) A + r (j + pre.length + 1) B +
        Rfrom (j + pre.length + 2) post := by
  intro pre
  induction pre with
  | nil => intro j; simp [Rfrom]; ring
  | cons P pre ih =>
    intro j
    have e1 : j + 1 + pre.length = j + (pre.length + 1) := by omega
    simp only [List.cons_append, Rfrom, ih, List.length_cons, e1]
    omega

/-- A move lowers `sumSgn + R` by at most `6`. -/
lemma lipR {p q : Position} (h : IsMove p q) :
    sumSgn p + (R p : ℤ) ≤ sumSgn q + (R q : ℤ) + 6 := by
  obtain ⟨pre, post, x, y, z, w, hxy, rfl, rfl⟩ := h
  have hd := defect_ge_events pre post x y z w
  unfold Psi at hd
  rw [events_eq] at hd
  unfold R
  rw [Rfrom_split, Rfrom_split]
  have h1 := r_step (j := 0 + pre.length) (z := z) hxy
  have h2 := r_step (j := 0 + pre.length + 1) (z := w) hxy.symm
  have key : ((hom ({x, z} : Multiset ℕ) + hom ({y, z} : Multiset ℕ) + hom ({y, w} : Multiset ℕ)
      + hom ({x, w} : Multiset ℕ) : ℕ) : ℤ) ≤ 6 +
      (sumSgn (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        sumSgn (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) := by
    have : (((hom ({x, z} : Multiset ℕ) + hom ({y, z} : Multiset ℕ) + hom ({y, w} : Multiset ℕ)
      + hom ({x, w} : Multiset ℕ) : ℕ) : ℤ) : ℚ) ≤ ((6 +
      (sumSgn (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) -
        sumSgn (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post)) : ℤ) : ℚ) := by
      push_cast; push_cast at hd; linarith
    exact_mod_cast this
  push_cast at key ⊢
  omega

/-- A move that lowers `sumSgn + R` by `6` passes the filter. -/
lemma filter_of_tight (pre post : Position) (x y z w : ℕ) (hxy : x ≠ y)
    (ht : sumSgn (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) +
        (R (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) : ℤ) + 6 ≤
      sumSgn (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) +
        (R (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) : ℤ)) :
    dl x y z w + rS pre.length y z + rS (pre.length + 1) x w ≤
      rS pre.length x z + rS (pre.length + 1) y w := by
  have hdl := dl_le pre post x y z w hxy
  unfold R at ht
  rw [Rfrom_split, Rfrom_split] at ht
  simp only [r_pair, Nat.zero_add] at ht
  push_cast at ht
  omega

/-- `R` on a computable position. -/
def RS : ℕ → St → ℕ
  | _, [] => 0
  | j, (a, b) :: s => rS j a b + RS (j + 1) s

lemma Rfrom_toPos : ∀ (s : St) (j : ℕ), Rfrom j (toPos s) = RS j s := by
  intro s
  induction s with
  | nil => intro j; rfl
  | cons p s ih =>
    intro j
    obtain ⟨a, b⟩ := p
    have := ih (j + 1)
    simp only [toPos, List.map_cons, Rfrom, RS, pile] at this ⊢
    rw [this, r_pair]

def startL : St := [(6, 6), (5, 5), (4, 4), (3, 3), (2, 2), (1, 1)]
def goalL : St := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6)]

lemma start_eq : start 6 = toPos startL := rfl
lemma goal_eq : goal 6 = toPos goalL := rfl

lemma R_start : R (start 6) = 12 := by
  rw [start_eq]; unfold R; rw [Rfrom_toPos]; rfl

lemma R_goal : R (goal 6) = 0 := by
  rw [goal_eq]; unfold R; rw [Rfrom_toPos]; rfl

lemma sumSgn_start : sumSgn (start 6) = 60 := by
  have h := (potential_values 6).1
  unfold Psi at h
  have : (sumSgn (start 6) : ℚ) = 60 := by push_cast at h; linarith
  exact_mod_cast this

lemma sumSgn_goal : sumSgn (goal 6) = -60 := by
  have h := (potential_values 6).2
  unfold Psi at h
  have : (sumSgn (goal 6) : ℚ) = -60 := by push_cast at h; linarith
  exact_mod_cast this

/-- From a position `q` that reaches the goal in `k` moves: `sumSgn q + R q ≤ 6 k - 60`. -/
lemma back : ∀ (k : ℕ) (q g : Position), ReachIn k q g → g = goal 6 →
    sumSgn q + (R q : ℤ) ≤ 6 * (k : ℤ) - 60 := by
  intro k q g h
  induction h with
  | refl p => intro hp; subst hp; rw [sumSgn_goal, R_goal]; norm_num
  | step hm _ ih =>
    intro hr
    have h1 := ih hr
    have h2 := lipR hm
    push_cast
    linarith


/-! ### Coding positions as natural numbers -/

lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

/-- One step of the base-8 encoding: append the two cards `a`, `b` to the digits of `acc`. -/
def h2 (acc a b : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul acc 8) a) 8) b

/-- The cards of a position in base 8, appended to the digits of `acc`. -/
def encR : St → ℕ → ℕ
  | [], acc => acc
  | (a, b) :: s, acc => encR s (h2 acc a b)

lemma encR_cons (p : ℕ × ℕ) (s : St) (acc : ℕ) : encR (p :: s) acc = encR s (h2 acc p.1 p.2) := by
  cases p; rfl

def dg (c k : ℕ) : ℕ := Nat.mod (Nat.div c k) 8

/-- The position coded by `c`: its twelve base-8 digits. -/
def digs (c : ℕ) : St :=
  [(dg c 8589934592, dg c 1073741824), (dg c 134217728, dg c 16777216),
    (dg c 2097152, dg c 262144), (dg c 32768, dg c 4096),
    (dg c 512, dg c 64), (dg c 8, dg c 1)]

lemma dg_lt (c k : ℕ) : dg c k < 8 := Nat.mod_lt _ (by norm_num)

lemma digs_wf (c : ℕ) : ∀ p ∈ digs c, p.1 < 8 ∧ p.2 < 8 := by
  intro p hp
  simp only [digs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨dg_lt _ _, dg_lt _ _⟩

lemma digs_encR (s : St) (hlen : s.length = 6) (hd : ∀ p ∈ s, p.1 < 8 ∧ p.2 < 8) :
    digs (encR s 0) = s := by
  rcases s with _ | ⟨⟨a1, b1⟩, s⟩
  · simp at hlen
  rcases s with _ | ⟨⟨a2, b2⟩, s⟩
  · simp at hlen
  rcases s with _ | ⟨⟨a3, b3⟩, s⟩
  · simp at hlen
  rcases s with _ | ⟨⟨a4, b4⟩, s⟩
  · simp at hlen
  rcases s with _ | ⟨⟨a5, b5⟩, s⟩
  · simp at hlen
  rcases s with _ | ⟨⟨a6, b6⟩, s⟩
  · simp at hlen
  rcases s with _ | ⟨p7, s⟩
  swap
  · simp at hlen
  have h1 := hd (a1, b1) (by simp)
  have h2' := hd (a2, b2) (by simp)
  have h3 := hd (a3, b3) (by simp)
  have h4 := hd (a4, b4) (by simp)
  have h5 := hd (a5, b5) (by simp)
  have h6 := hd (a6, b6) (by simp)
  simp only at h1 h2' h3 h4 h5 h6
  simp only [encR, h2, digs, dg, nadd, nmul, ndiv, nmod, List.cons.injEq, Prod.mk.injEq,
    and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-! ### The filter, by table lookup -/

/-- Cost of the left pile `{x, z} ↦ {y, z}` (pile number `j`), shifted by `2`;
`7` for a backward move. -/
def gL (j x y z : ℕ) : ℕ := if y < x then lam2 x y z + rS j y z + 2 - rS j x z else 7

/-- Cost of the right pile `{y, w} ↦ {x, w}` (pile number `j`), shifted by `2`;
`7` for a backward move. -/
def gR (j x y w : ℕ) : ℕ := if y < x then lam2 x y w + rS j x w + 2 - rS j y w else 7

/-- The values of `gL`, three bits each, at index `((j * 8 + x) * 8 + y) * 8 + z`. -/
def GLT : ℕ := 0xffffff5249244a49244949244929244925244924a4492494ffffffffffff8a49248949248929248925248924a4892494ffffffffffffffffff9149249129249125249124a4912494ffffffffffffffffffffffff9229249225249224a4922494ffffffffffffffffffffffffffffff9245249244a4924494ffffffffffffffffffffffffffffffffffff9248a4924894ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff9249248a49248949248929248925248924a4892494ffffffffffff8a49248949248929248925248924a4892494ffffffffffffffffff9149249129249125249124a4912494ffffffffffffffffffffffff9229249225249224a4922494ffffffffffffffffffffffffffffff9245249244a4924494ffffffffffffffffffffffffffffffffffff9248a4924894ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff4a49244a49244949244929244925244924a4492494ffffffffffff9249249149249129249125249124a4912494ffffffffffffffffff9149249129249125249124a4912494ffffffffffffffffffffffff9229249225249224a4922494ffffffffffffffffffffffffffffff9245249244a4924494ffffffffffffffffffffffffffffffffffff9248a4924894ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff5249244949244949244929244925244924a4492494ffffffffffff8949248949248929248925248924a4892494ffffffffffffffffff9249249229249225249224a4922494ffffffffffffffffffffffff9229249225249224a4922494ffffffffffffffffffffffffffffff9245249244a4924494ffffffffffffffffffffffffffffffffffff9248a4924894ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff5249244a49244929244929244925244924a4492494ffffffffffff8a49248929248929248925248924a4892494ffffffffffffffffff9129249129249125249124a4912494ffffffffffffffffffffffff9249249245249244a4924494ffffffffffffffffffffffffffffff9245249244a4924494ffffffffffffffffffffffffffffffffffff9248a4924894ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff5249244a49244949244925244925244924a4492494ffffffffffff8a49248949248925248925248924a4892494ffffffffffffffffff9149249125249125249124a4912494ffffffffffffffffffffffff9225249225249224a4922494ffffffffffffffffffffffffffffff9249249248a4924894ffffffffffffffffffffffffffffffffffff9248a4924894ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff5249244a49244949244929244924a44924a4492494ffffffffffff8a49248949248929248924a48924a4892494ffffffffffffffffff9149249129249124a49124a4912494ffffffffffffffffffffffff9229249224a49224a4922494ffffffffffffffffffffffffffffff9244a49244a4924494ffffffffffffffffffffffffffffffffffff924924924914ffffffffffffffffffffffffffffffffffffffffff924914ffffffffffffffffffffffffffffffffffffffffffffffffffffff5249244a4924494924492924492524492494492494ffffffffffff8a4924894924892924892524892494892494ffffffffffffffffff914924912924912524912494912494ffffffffffffffffffffffff922924922524922494922494ffffffffffffffffffffffffffffff924524924494924494ffffffffffffffffffffffffffffffffffff924894924894ffffffffffffffffffffffffffffffffffffffffff924924ffffffffffffffffffffffffffffffffffffffffffffffff

/-- The values of `gR`, three bits each, at index `((j * 8 + x) * 8 + y) * 8 + w`. -/
def GRT : ℕ := 0xffffff8a49248949248929248925248924a4892494892492ffffffffffff9149249129249125249124a4912494912492ffffffffffffffffff9229249225249224a4922494922492ffffffffffffffffffffffff9245249244a4924494924492ffffffffffffffffffffffffffffff9248a4924894924892ffffffffffffffffffffffffffffffffffff924914924912ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff4a49244949244929244925244924a4492494492492ffffffffffff9149249129249125249124a4912494912492ffffffffffffffffff9229249225249224a4922494922492ffffffffffffffffffffffff9245249244a4924494924492ffffffffffffffffffffffffffffff9248a4924894924892ffffffffffffffffffffffffffffffffffff924914924912ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff9249248949248929248925248924a4892494892492ffffffffffff8949248929248925248924a4892494892492ffffffffffffffffff9229249225249224a4922494922492ffffffffffffffffffffffff9245249244a4924494924492ffffffffffffffffffffffffffffff9248a4924894924892ffffffffffffffffffffffffffffffffffff924914924912ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff8a49248a49248929248925248924a4892494892492ffffffffffff9249249129249125249124a4912494912492ffffffffffffffffff9129249125249124a4912494912492ffffffffffffffffffffffff9245249244a4924494924492ffffffffffffffffffffffffffffff9248a4924894924892ffffffffffffffffffffffffffffffffffff924914924912ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff8a49248949248949248925248924a4892494892492ffffffffffff9149249149249125249124a4912494912492ffffffffffffffffff9249249225249224a4922494922492ffffffffffffffffffffffff9225249224a4922494922492ffffffffffffffffffffffffffffff9248a4924894924892ffffffffffffffffffffffffffffffffffff924914924912ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff8a49248949248929248929248924a4892494892492ffffffffffff9149249129249129249124a4912494912492ffffffffffffffffff9229249229249224a4922494922492ffffffffffffffffffffffff9249249244a4924494924492ffffffffffffffffffffffffffffff9244a4924494924492ffffffffffffffffffffffffffffffffffff924914924912ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff8a4924894924892924892524892524892494892492ffffffffffff914924912924912524912524912494912492ffffffffffffffffff922924922524922524922494922492ffffffffffffffffffffffff924524924524924494924492ffffffffffffffffffffffffffffff924924924894924892ffffffffffffffffffffffffffffffffffff924894924892ffffffffffffffffffffffffffffffffffffffffff924922ffffffffffffffffffffffffffffffffffffffffffffffffffffff8a49248949248929248925248924a48924a4892492ffffffffffff9149249129249125249124a49124a4912492ffffffffffffffffff9229249225249224a49224a4922492ffffffffffffffffffffffff9245249244a49244a4924492ffffffffffffffffffffffffffffff9248a49248a4924892ffffffffffffffffffffffffffffffffffff924924924912ffffffffffffffffffffffffffffffffffffffffff924912ffffffffffffffffffffffffffffffffffffffffffffffff

def tIdx (j x y o : ℕ) : ℕ :=
  Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul j 8) x) 8) y) 8) o) 3

def tL (j x y z : ℕ) : ℕ := Nat.land (Nat.shiftRight GLT (tIdx j x y z)) 7

def tR (j x y w : ℕ) : ℕ := Nat.land (Nat.shiftRight GRT (tIdx j x y w)) 7

/-- The tables hold the values of `gL` and `gR`. -/
theorem tbl_ok : ∀ j < 6, ∀ x < 8, ∀ y < 8, ∀ o < 8,
    tL j x y o = gL j x y o ∧ tR j x y o = gR j x y o := by decide +kernel

/-- The filter: the move exchanging `x` (left pile, companion `z`) and `y` (right pile,
companion `w`) at boundary `i` can be part of a solution with 22 moves. -/
def keepT (i x z y w : ℕ) : Bool := Nat.ble (Nat.add (tL i x y z) (tR (Nat.succ i) x y w)) 4

lemma keepT_of {i x y z w : ℕ} (hi : i < 5) (hx : x < 8) (hy : y < 8) (hz : z < 8) (hw : w < 8)
    (hxy : x ≠ y)
    (hf : dl x y z w + rS i y z + rS (i + 1) x w ≤ rS i x z + rS (i + 1) y w) :
    keepT i x z y w = true := by
  unfold keepT
  have e1 := (tbl_ok i (by omega) x hx y hy z hz).1
  have e2 := (tbl_ok (i + 1) (by omega) x hx y hy w hw).2
  show Nat.ble (tL i x y z + tR (i + 1) x y w) 4 = true
  rw [e1, e2]
  apply Nat.ble_eq_true_of_le
  have b1 := rS_le i x z
  have b2 := rS_le (i + 1) y w
  unfold gL gR
  unfold dl at hf
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [if_neg (by omega)] at hf
    omega
  · rw [if_pos h] at hf
    rw [if_pos h, if_pos h]
    omega

/-! ### Tables of positions -/

/-- Slot `k` of a table of 36-bit entries. -/
def slot (A k : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul k 36)) 68719476735

lemma slot_zero (k : ℕ) : slot 0 k = 0 := by
  unfold slot
  show (0 >>> (Nat.mul k 36)) &&& 68719476735 = 0
  simp

/-- Is `e` stored in one of its two slots of the table `A`? -/
def probe (A m1 m2 e : ℕ) : Bool :=
  bif Nat.beq (slot A (Nat.mod e (Nat.succ m1))) e then true
  else Nat.beq (slot A (Nat.add (Nat.succ m1) (Nat.mod e (Nat.succ m2)))) e

lemma probe_sound {A m1 m2 e : ℕ} (h : probe A m1 m2 e = true) :
    ∃ k, k < m1 + m2 + 2 ∧ slot A k = e := by
  unfold probe at h
  cases h1 : Nat.beq (slot A (Nat.mod e (Nat.succ m1))) e
  · rw [h1] at h
    simp only [cond_false] at h
    refine ⟨Nat.add (Nat.succ m1) (Nat.mod e (Nat.succ m2)), ?_, Nat.eq_of_beq_eq_true h⟩
    have := Nat.mod_lt e (Nat.succ_pos m2)
    simp only [nadd, nmod, Nat.succ_eq_add_one] at this ⊢
    omega
  · refine ⟨Nat.mod e (Nat.succ m1), ?_, Nat.eq_of_beq_eq_true h1⟩
    have := Nat.mod_lt e (Nat.succ_pos m1)
    simp only [nmod, Nat.succ_eq_add_one] at this ⊢
    omega

/-! ### Checking all moves of a position -/

/-- One candidate move at boundary `i`: if it passes the filter, the new position must be
in the table. -/
def candB (A m1 m2 i x z y w pv : ℕ) (rest : St) : Bool :=
  bif keepT i x z y w then
    probe A m1 m2 (encR rest (h2 (h2 pv (mk y z).1 (mk y z).2) (mk x w).1 (mk x w).2))
  else true

lemma candB_true {A m1 m2 i x z y w pv : ℕ} {rest : St}
    (h : candB A m1 m2 i x z y w pv rest = true) (hk : keepT i x z y w = true) :
    probe A m1 m2 (encR (mk y z :: mk x w :: rest) pv) = true := by
  unfold candB at h
  rw [hk] at h
  rw [encR_cons, encR_cons]
  exact h

/-- All candidate moves of a position pass `candB`. -/
def chkR (A m1 m2 : ℕ) : ℕ → ℕ → St → Bool
  | i, pv, (a, b) :: (c, d) :: rest =>
      candB A m1 m2 i a b c d pv rest && (candB A m1 m2 i a b d c pv rest &&
        (candB A m1 m2 i b a c d pv rest && (candB A m1 m2 i b a d c pv rest &&
          chkR A m1 m2 (Nat.succ i) (h2 pv a b) ((c, d) :: rest))))
  | _, _, _ => true

lemma chkR_complete (A m1 m2 : ℕ) (post : Position) (x y z w : ℕ) (hxy : x ≠ y) :
    ∀ (pre : Position) (s : St) (i pv : ℕ), chkR A m1 m2 i pv s = true →
      (∀ p ∈ s, p.1 < 8 ∧ p.2 < 8) → i + s.length ≤ 6 →
      toPos s = pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post →
      dl x y z w + rS (i + pre.length) y z + rS (i + pre.length + 1) x w ≤
        rS (i + pre.length) x z + rS (i + pre.length + 1) y w →
      ∃ s', toPos s' = pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post ∧
        s'.length = s.length ∧ (∀ p ∈ s', p.1 < 8 ∧ p.2 < 8) ∧
        probe A m1 m2 (encR s' pv) = true := by
  intro pre
  induction pre with
  | nil =>
    intro s i pv hchk hd hlen hs hf
    match s, hchk, hd, hlen, hs with
    | [], _, _, _, hs => simp [toPos] at hs
    | [_], _, _, _, hs => simp [toPos] at hs
    | (a, b) :: (c, d) :: rest, hchk, hd, hlen, hs =>
      simp only [toPos, List.map_cons, List.nil_append, List.cons.injEq, pile] at hs
      obtain ⟨h1, h2', h3⟩ := hs
      have h3' : toPos rest = post := h3
      simp only [chkR, Bool.and_eq_true] at hchk
      obtain ⟨k1, k2, k3, k4, _⟩ := hchk
      obtain ⟨ha1, ha2⟩ := hd (a, b) (by simp)
      obtain ⟨hc1, hc2⟩ := hd (c, d) (by simp)
      simp only at ha1 ha2 hc1 hc2
      have hrest : ∀ p ∈ rest, p.1 < 8 ∧ p.2 < 8 := fun p hp => hd p (by simp [hp])
      have hi : i < 5 := by simp only [List.length_cons] at hlen; omega
      simp only [List.length_nil, Nat.add_zero] at hf
      rcases pair_eq h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases pair_eq h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        have hk := keepT_of hi (by assumption) (by assumption) (by assumption) (by assumption)
          hxy hf
        have hpr := by
          first
            | exact candB_true k1 hk
            | exact candB_true k2 hk
            | exact candB_true k3 hk
            | exact candB_true k4 hk
        refine ⟨_, ?_, ?_, ?_, hpr⟩
        · rw [toPos_cand, h3']; rfl
        · simp
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact mk_lt (by assumption) (by assumption)
          · exact mk_lt (by assumption) (by assumption)
          · exact hrest p hp
  | cons P pre ih =>
    intro s i pv hchk hd hlen hs hf
    match s, hchk, hd, hlen, hs with
    | [], _, _, _, hs => simp [toPos] at hs
    | [_], _, _, _, hs =>
      simp only [toPos, List.map_cons, List.map_nil, List.cons_append, List.cons.injEq] at hs
      have := hs.2
      simp at this
    | (a, b) :: (c, d) :: rest, hchk, hd, hlen, hs =>
      simp only [toPos, List.map_cons, List.cons_append, List.cons.injEq] at hs
      obtain ⟨h1, h2'⟩ := hs
      simp only [chkR, Bool.and_eq_true] at hchk
      obtain ⟨_, _, _, _, k5⟩ := hchk
      have e1 : i + 1 + pre.length = i + (pre.length + 1) := by omega
      simp only [List.length_cons] at hf hlen
      obtain ⟨s', hs', hl', hwf', hpr'⟩ := ih ((c, d) :: rest) (i + 1) (h2 pv a b) k5
        (fun p hp => hd p (List.mem_cons_of_mem _ hp))
        (by simp only [List.length_cons]; omega)
        (by simpa [toPos] using h2')
        (by rw [e1]; exact hf)
      refine ⟨(a, b) :: s', ?_, ?_, ?_, hpr'⟩
      · simp only [toPos, List.map_cons, List.cons_append, List.cons.injEq]
        exact ⟨h1, hs'⟩
      · simp only [List.length_cons] at hl' ⊢
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hd _ (by simp)
        · exact hwf' p hp

/-- `candB` at boundary 0, with the 4 piles to the right written out. -/
def cX0 (A m1 m2 x z y w pv s1 t1 s2 t2 s3 t3 s4 t4 : ℕ) : Bool :=
  bif keepT 0 x z y w then probe A m1 m2 (h2 (h2 (h2 (h2 (h2 (h2 pv (mk y z).1 (mk y z).2) (mk x w).1 (mk x w).2) s1 t1) s2 t2) s3 t3) s4 t4) else true

/-- `candB` at boundary 1, with the 3 piles to the right written out. -/
def cX1 (A m1 m2 x z y w pv s1 t1 s2 t2 s3 t3 : ℕ) : Bool :=
  bif keepT 1 x z y w then probe A m1 m2 (h2 (h2 (h2 (h2 (h2 pv (mk y z).1 (mk y z).2) (mk x w).1 (mk x w).2) s1 t1) s2 t2) s3 t3) else true

/-- `candB` at boundary 2, with the 2 piles to the right written out. -/
def cX2 (A m1 m2 x z y w pv s1 t1 s2 t2 : ℕ) : Bool :=
  bif keepT 2 x z y w then probe A m1 m2 (h2 (h2 (h2 (h2 pv (mk y z).1 (mk y z).2) (mk x w).1 (mk x w).2) s1 t1) s2 t2) else true

/-- `candB` at boundary 3, with the 1 piles to the right written out. -/
def cX3 (A m1 m2 x z y w pv s1 t1 : ℕ) : Bool :=
  bif keepT 3 x z y w then probe A m1 m2 (h2 (h2 (h2 pv (mk y z).1 (mk y z).2) (mk x w).1 (mk x w).2) s1 t1) else true

/-- `candB` at boundary 4, with the 0 piles to the right written out. -/
def cX4 (A m1 m2 x z y w pv : ℕ) : Bool :=
  bif keepT 4 x z y w then probe A m1 m2 (h2 (h2 pv (mk y z).1 (mk y z).2) (mk x w).1 (mk x w).2) else true

/-- `chkR A m1 m2 0 0` on an explicit position, written out. -/
def chk12 (A m1 m2 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℕ) : Bool :=
  cX0 A m1 m2 a1 b1 a2 b2 0 a3 b3 a4 b4 a5 b5 a6 b6 &&
    (cX0 A m1 m2 a1 b1 b2 a2 0 a3 b3 a4 b4 a5 b5 a6 b6 &&
    (cX0 A m1 m2 b1 a1 a2 b2 0 a3 b3 a4 b4 a5 b5 a6 b6 &&
    (cX0 A m1 m2 b1 a1 b2 a2 0 a3 b3 a4 b4 a5 b5 a6 b6 &&
    (cX1 A m1 m2 a2 b2 a3 b3 (h2 0 a1 b1) a4 b4 a5 b5 a6 b6 &&
    (cX1 A m1 m2 a2 b2 b3 a3 (h2 0 a1 b1) a4 b4 a5 b5 a6 b6 &&
    (cX1 A m1 m2 b2 a2 a3 b3 (h2 0 a1 b1) a4 b4 a5 b5 a6 b6 &&
    (cX1 A m1 m2 b2 a2 b3 a3 (h2 0 a1 b1) a4 b4 a5 b5 a6 b6 &&
    (cX2 A m1 m2 a3 b3 a4 b4 (h2 (h2 0 a1 b1) a2 b2) a5 b5 a6 b6 &&
    (cX2 A m1 m2 a3 b3 b4 a4 (h2 (h2 0 a1 b1) a2 b2) a5 b5 a6 b6 &&
    (cX2 A m1 m2 b3 a3 a4 b4 (h2 (h2 0 a1 b1) a2 b2) a5 b5 a6 b6 &&
    (cX2 A m1 m2 b3 a3 b4 a4 (h2 (h2 0 a1 b1) a2 b2) a5 b5 a6 b6 &&
    (cX3 A m1 m2 a4 b4 a5 b5 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a6 b6 &&
    (cX3 A m1 m2 a4 b4 b5 a5 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a6 b6 &&
    (cX3 A m1 m2 b4 a4 a5 b5 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a6 b6 &&
    (cX3 A m1 m2 b4 a4 b5 a5 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a6 b6 &&
    (cX4 A m1 m2 a5 b5 a6 b6 (h2 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a4 b4) &&
    (cX4 A m1 m2 a5 b5 b6 a6 (h2 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a4 b4) &&
    (cX4 A m1 m2 b5 a5 a6 b6 (h2 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a4 b4) &&
    (cX4 A m1 m2 b5 a5 b6 a6 (h2 (h2 (h2 (h2 0 a1 b1) a2 b2) a3 b3) a4 b4) &&
    (true))))))))))))))))))))


/-- `chkR` on the position coded by `c`, written out without recursion. -/
def chkX (A m1 m2 c : ℕ) : Bool :=
  chk12 A m1 m2 (dg c 8589934592) (dg c 1073741824) (dg c 134217728) (dg c 16777216)
    (dg c 2097152) (dg c 262144) (dg c 32768) (dg c 4096) (dg c 512) (dg c 64) (dg c 8) (dg c 1)

theorem chkX_eq (A m1 m2 c : ℕ) : chkX A m1 m2 c = chkR A m1 m2 0 0 (digs c) := rfl

lemma chkX_zero (A m1 m2 : ℕ) : chkX A m1 m2 0 = true := rfl

/-- Every nonzero entry among the first `k` slots of the table `A` passes `chkX` against
the table `A'`. -/
def chkLayer (A A' m1 m2 : ℕ) : ℕ → Bool
  | 0 => true
  | Nat.succ k =>
      match slot A k with
      | 0 => chkLayer A A' m1 m2 k
      | Nat.succ c => bif chkX A' m1 m2 (Nat.succ c) then chkLayer A A' m1 m2 k else false

lemma chkLayer_sound (A A' m1 m2 : ℕ) : ∀ M, chkLayer A A' m1 m2 M = true →
    ∀ k < M, chkX A' m1 m2 (slot A k) = true := by
  intro M
  induction M with
  | zero => intro _ k hk; omega
  | succ M ih =>
    intro h k hk
    rw [chkLayer] at h
    split at h
    · next heq =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact ih h k hk'
      · rw [heq]; exact chkX_zero _ _ _
    · next c heq =>
      cases hx : chkX A' m1 m2 (Nat.succ c)
      · rw [hx] at h; simp at h
      · rw [hx] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact ih h k hk'
        · rw [heq]; exact hx

/-! ### The tables: all positions that a 22-move solution can visit after `i` moves -/

def A0 : ℕ := 0xdad91b489000000000

def A1 : ℕ := 0xdad71c489000000000000000000dad9134c9000000000bae91b489da595b489000000000000000000000000000000000000000000000000000000000000000000000000dad91b28a

def A2 : ℕ := 0xbae91b28aba599b489000000000000000000000000000dad6e44890000000000000000000000000000000000000000000009ae95b489000000000000000000000000000bae71c489000000000000000000000000000da59534c9000000000000000000da595b28ad9d95c489000000000dad91328b000000000bae9134c9000000000000000000000000000dad51c4c9000000000000000000dad71c28ada571d489000000000000000000dad90b4cadad713509000000000

def A3 : ℕ := 0xd9d95c28ad9c95d489000000000ba599b28a000000000000000000000000000000000000000000000dad90b29300000000000000000000000000000000000000000000096e99b489000000000000000000b9d99c4890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ae71d489000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bae71c28a000000000000000000bae91328b0000000009ae9534c9da595328b000000000000000000bae6e4489000000000da5713549dad70b50ad9d953509da594b4cad9d725489000000000bae7135099ae95b28adad90a4cbdad31c4caba571e489000000000000000000000000000000000000000000000dad4dc509000000000bae51c4c9000000000dad51c28b000000000ba59934c90000000007ae95c489dad71328c000000000bae90b4cada551d4c9dad6e428a000000000000000000000000000000000000d9595c4c90000000009a5b9b489000000000dad513709da571d28a000000000000000000

def A4 : ℕ := 0x9a575e489000000000000000000000000000000000000000000000da551d28b9ae71d28aba571358900000000000000000000000000000000000000000000000000000000000000076e99c489000000000000000000d9d94b50ad957254c9000000000000000000000000000000000000000000000dad31c293000000000b9d7264890000000000000000007ae95c28a5ae95c4c9000000000000000000000000000000000000000000000000000000000000000000000000000000000bae51c28b9a5b9b28a000000000000000000000000000000000000000000000000000000000000000dad31370aba551e4c90000000000000000000000000007ae725489000000000d9595c28b000000000bae513709000000000000000000000000000000000000000000000000000000d8d95c4ca0000000000000000009ae95328b00000000096e71e489000000000000000000000000000d95953709000000000000000000000000000000000000000000000000000000000000000d9495d4c90000000000000000000000000009ae51d4c900000000000000000000000000000000000099d99d4890000000000000000000000000007a695d489000000000000000000000000000dad50b50bda594b293dad3144cb000000000bae4dc509bae90b2930000000007a5b9c489000000000000000000d9c95d28a000000000000000000da570b54a000000000000000000000000000da531d4ca000000000ba598b4cadad70a4ccdad4dc28c0000000009ae94b4cad9d95328cdad5132cc000000000000000000d9d714549000000000d9d51d509000000000b9c95e4890000000007ae953509000000000000000000000000000000000000d9c953549000000000bae71328cbae70b50a000000000ba599328b00000000000000000096e9934c9bae6e428a9a5b934c9b9599c4c9dad2dc50adad70b2949ae713549000000000000000000000000000ba571e28ada594a4cbb9d99c28a000000000b9d993509bae90a4cb000000000da54dc549da5513749000000000000000000000000000d9575c50900000000000000000096e99b28abae31c4cad9d72528ada571328d000000000000000000

def A5 : ℕ := 0x9ae94a4cb0000000000000000007a5b93509b9579c50900000000000000000099d9935490000000000000000000000000000000000000000000000000000000000000000000000009ae71328d0000000000000000000000000000000000000000000009ae51d28b00000000076e993509000000000000000000000000000000000000000000000b9d72628a000000000000000000000000000000000000000000000000000000000000000000000000000000000ba551e28b0000000000000000005ae75c509000000000bae31370a00000000000000000096e99328b0000000000000000000000000000000000000000000007a5766489000000000000000000000000000d8d9544cb00000000000000000000000000000000000000000000000000000000000000079d9a5489d9d31d50ad956e55095a5b9c4c9b8d99c4ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9c95328dd8d75c50a00000000096e713589000000000d94953749000000000000000000000000000b9c95358900000000072e99d489ba55137890000000000000000000000000000000000000000000000000000007ae95328c0000000000000000005ae95c28b000000000d9d94a4cc0000000000000000000000000007a695d28a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8d7254ca0000000000000000000000000007ae7145490000000009ae94b2930000000000000000000000000000000000000000000000000000000000000000000000000000000007a69535490000000000000000003ae95c4ca0000000000000000000000000000000000000000000005a695d4c900000000076695e489000000000000000000000000000000000000000000000ba598b293000000000000000000b9495e4c97a5b9c28abae3144cbbae70a4cc95d99e489dad50b29c000000000d9575c28c000000000bae5132cc000000000000000000b9d714589d9d51d28c000000000ba570b58ad9551d709000000000000000000000000000000000000000000000000000000000000000dad30b51396e71e28a76e726489000000000d8d95c2930000000000000000000000000009a5753589000000000bae31c293dad4cb50c000000000d9d70c54a56e99c4c976e99c28ada570b295d8d95370a000000000000000000d9d71428dbae4dc28c000000000d9d94b29499d72e489000000000d9d4e45490000000000000000009ae31d4ca000000000b9c95e28a000000000bae2dc50a9a555e4c9000000000000000000000000000000000000dad3132d4d9d5139490000000009ae513749dad2d44ccb9599c28b9a5b8b4ca000000000b9d99328c7ae51d509da531374ab959937090000000009ae4dc54900000000000000000000000000099599d4c9000000000d9475c549da52dc54a000000000ba571328e000000000000000000d9c51d549000000000000000000d8c95d4cada570a4cd000000000d9594b50b000000000000000000000000000da55132cddad2dc29496e51e4c9000000000ba54dc589000000000da53154cb00000000000000000096e98b4ca9a5b9328bbae70b2940000000000000000000000000007ae94b50a5ae953709000000000000000000000000000000000000000000000b9d51e509000000000dad29c50b000000000000000000000000000d9395d509b9d98b50abae50b50bd9c94b54a000000000000000000ba598a4cbd959532ccda54dc28d99d99d28ada531d293000000000d9572528b0000000000000000009a575e28ad95714749000000000000000000000000000d9495d28b9ae70b54a000000000000000000b957264c9000000000000000000000000000da550b54bba531e4ca5ae7254c97ae72528a

def A6 : ℕ := 0xd8c9554cb79d9a528a000000000000000000d9494b54b000000000000000000000000000da529c54b0000000000000000000000000000000000000000000007a575458900000000000000000000000000000000000000000000000000000000000000000000000000000000099599d28b000000000000000000000000000ba550b58b0000000005a5b937090000000003ae95c2930000000000000000000000000000000000007a5b8b50a000000000000000000d8c95d29300000000000000000000000000096e51e28b000000000b9d51398900000000056e99c28b0000000005ae51d709000000000000000000000000000000000000000000000000000000000000000000000000000000000b9598b50b000000000d9295d709000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9d31e50a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9d71428e7669535890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae7254ca00000000000000000000000000000000000072e72e4890000000000000000000000000005ae6e5509b959932cc0000000000000000000000000000000000000000000007a576628a0000000000000000000000000000000000007ae71428d0000000009a555e28b00000000000000000000000000000000000096e71328e000000000000000000000000000000000000000000000000000000d8d94b513000000000000000000000000000ba53164cb00000000075d9a64890000000005ae94b50b000000000b9d4e458900000000000000000095d99e28a00000000000000000000000000076e98b50a000000000000000000d8d72529300000000099d99328d00000000096e98a4cb00000000079599d509000000000000000000b9c95328e000000000b9d98b294000000000000000000000000000000000000000000000000000000d9c94b295000000000000000000000000000b9395e509000000000ba531e293000000000000000000d8d9532d4000000000000000000000000000000000000000000000b9c94b58a0000000005ae9532ccd9570c54b000000000000000000000000000000000000000000000b949537890000000005a5b9c28b0000000005ae714749000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d93953949000000000000000000000000000000000000d956e528c0000000000000000009a5553789000000000000000000000000000000000000000000000000000000000000000da54cb50d000000000b8d99c293000000000000000000000000000000000000000000000d9376454900000000000000000098d99d4ca00000000000000000000000000096e31e4ca00000000000000000000000000000000000000000000000000000000000000000000000099599374900000000000000000000000000000000000000000000000000000076695e28a0000000000000000007ae4e4549000000000000000000000000000b9c51d589b9579c28c00000000000000000000000000000000000059d9a54c9000000000000000000000000000b8d9944cb000000000d949532cd99d98b54a000000000d8d71474a000000000000000000b9475c5890000000000000000000000000007a555e509000000000da53132d500000000056e9937090000000000000000000000000009ae31d293b9d51e28c0000000007ae94a4ccd9d51330d000000000d8d5254cbd9d3154cc000000000ba570a4ce9ae5132cd00000000059db9c5090000000009a5b8a4cbba54dc28e000000000dad2cb514b95714789000000000d9c94a4cd9ae31374a00000000000000000076e7145895ae75c28c0000000000000000007a695328dbae50b29cd9d70c2950000000000000000000000000005a675c54900000000000000000000000000099572e4c93ae95370a000000000d9594b29cbae30b513b8d79c50a96e98b293b9d98a4cc79d99454900000000000000000000000000056e7264c9b8c95e4ca000000000000000000da52d44cd000000000000000000d9d31d294000000000d8c95374a000000000d9574b50c0000000009ae2dc54a000000000000000000b9572628bd9551d2cc000000000000000000d956d49490000000005ae72528b00000000000000000000000000099579c54976e72628ab9551e709b9d70c58a00000000076e99328cd946e5549d9d31394a76e51e5097ae70c54a0000000007ae94b294000000000d8d6e550a9a54dd589d8d7544cc96e513789ba570b2960000000000000000000000000003a695d4ca9a5b8b293bae3132d4000000000d9395d28c56695e4c97a694b54ada52dc29500000000099d51e549000000000d9d70a50d000000000bae29c50bba531378a0000000000000000009ae70a4cd9a575328e00000000036e99c4ca000000000d9d2e454a9ae4dc28d00000000052e99d4c90000000005a695d28b0000000000000000009a574b58a000000000d9c31d54a3ae9544cb000000000da530b55300000000096e4dc5897a5b9328cd9531d50b0000000005a6953749000000000000000000d8d75c29499d71558900000000095599e4c9000000000000000000b8d99370a9ae50b54b72e99d28a56e79c5099a535e4ca000000000ba52dc58ad8d55c50b00000000000000000000000000072e993549bae2d44cc00000000099d72e28a000000000ba55132ce000000000000000000d957142cd0000000000000000007ae51d28c0000000003a5b9c4ca000000000d8b95d50ab9495e28b7ae31d50ad9d4e428ddad29c29c7a651d54900000000095d993589000000000da550b29d000000000000000000000000000d9c51d28d0000000007ae513949000000000d954e47490000000000000000003ae75c50a000000000bae4cb50c59e95d5090000000009ae70b295000000000d9451d749b8d7264ca000000000000000000d9475c28dd9d50b54c000000000d8d51d70a9ae3154cbbae2dc294d9c513b49000000000000000000d8c75c54a0000000000000000005a57664c9000000000b956e650996e70b58a000000000000000000000000000000000000

def A7 : ℕ := 0x7a555398999d71528e3ae75c294000000000000000000000000000000000000b9395e28c000000000000000000000000000000000000000000000000000000000000000000000000b9531e50b000000000000000000bae2cb514d9570a70d72e7155897a694a4cd000000000d9c31d29579572e5090000000000000000000000000000000000000000000000000000005ae7142cd000000000000000000000000000000000000000000000000000000d8d51d2d400000000096e31e293000000000d9d30b554000000000000000000d8c6e554a7a631d54a79499d549000000000000000000b9551e2cc000000000d9351d949bae29c29c3ae5254cbb9578b50c0000000007a54e55890000000000000000000000000000000000005ae6e528cb8d71478a00000000000000000076e98a4ccb8d7944cc9957157897ae3154cc5ae70c54b0000000000000000000000000000000000007a5b8a4cc000000000000000000000000000000000000d9395330d0000000003ae7252937a555e28c7a6513b490000000000000000003a675c54a00000000000000000000000000052e72e4c9000000000b9c94b296000000000d92764749000000000000000000000000000000000000d9295d2cc000000000000000000d8b9554cc0000000000000000000000000005ae4e4749000000000d9431d54b3ae7544cc9a535378a0000000000000000000000000000000000005a694b54b00000000095d51e589000000000d952e454b00000000056e9932cc00000000099579c28d0000000000000000000000000000000000000000000000000000005a5b932ccd9c3154cd0000000000000000000000000009ae50b29d000000000ba530b593000000000000000000b946e5589d952dd50c59db9c28c00000000000000000052e99374959d994749b8b95e50a96e3164cb000000000d8d6d494a000000000000000000000000000d8c55c54b3ae51d70a00000000095d98b58a59599d709000000000000000000ba53132d600000000096e4dc28e00000000000000000000000000000000000056e72628b3a57664ca00000000000000000000000000032e99d4ca000000000000000000000000000000000000000000000000000000000000000d9394b54c000000000000000000000000000b8d9932d475599e509000000000d9d50b2a50000000000000000005a5754789d9d2d450d79599394936e79c50a9ae2d44cd00000000000000000000000000000000000000000000000000000098d99d293000000000b8d5264cb0000000007a651d28d00000000000000000000000000000000000000000000096e70b296000000000000000000b9d2e458a000000000d954e42cd7ae2e454a9a55532ce00000000000000000000000000056e98b50b00000000076e4e45890000000000000000003ae9532d4000000000000000000000000000b8d72629300000000000000000039e95d50ada52cb51500000000000000000099d513b8976e70c58a000000000b9c94a4ce99395e54995d99328e000000000b956d49890000000007957a4549000000000000000000000000000000000000000000000000000000d9531394b00000000056675c58900000000000000000000000000000000000000000000000000000000000000075d994589000000000000000000000000000000000000b8c95378ada529c29d000000000000000000000000000000000000000000000000000000000000000000000000000000000d9570c29d00000000000000000000000000036e99c29376694b58ab8d98b51300000000072e72e28a0000000000000000000000000000000000003a5b9c29355d9a64c90000000000000000000000000000000000000000000000000000005ae51d2cc000000000d8a95d50bba52dc296b8d51e70a000000000d8c75c29500000000000000000098d9954cb95599378900000000000000000055e95e50900000000000000000000000000000000000000000000000000000059e95394900000000000000000000000000000000000076e71428ed8d7142d50000000003ae94b5130000000000000000009a52dd58a000000000000000000000000000000000000000000000000000000d9550b74c0000000000000000000000000004ee99d509b9d51330e0000000000000000009a53564cb0000000000000000009959932cd000000000000000000ba550b29e000000000000000000000000000000000000000000000000000000b9295e70996e70a4ce000000000d946d4b4952e79c549000000000d8d70c5535a576628b00000000000000000000000000052e99d28b76695328e0000000000000000000000000000000000000000000007ae4e428d0000000000000000000000000003ae71474ab9d50b58c0000000000000000007ae70c295d8b95394a00000000099598b54b00000000000000000000000000072e98b54a79d98c54a79d526549000000000000000000b8c95e293d8c51d74a00000000099551e7493a5b944cbd956d430dd9474b50d0000000000000000005ae6d49490000000000000000005a675c28d000000000000000000ba52d44ce000000000d9531d29cd8c7544cd72e99328d79d99428d0000000000000000000000000009ae4cb50d000000000000000000000000000000000000b9c51d28e3a695374a0000000000000000000000000007a694b2950000000005a555e7090000000000000000000000000000000000007a574c58a00000000056e6e6509d8b76454a00000000076e51e28c000000000b9d70c29695599e28b000000000d9c50b54d00000000000000000000000000099d98a4cd00000000056e79c28c000000000000000000000000000ba529c58b000000000d8d55c29c000000000000000000000000000000000000000000000000000000d9c313b4a0000000000000000003ae55c50b96e31378ab9475c28e99d70d58a00000000000000000076e98b29471d9ae489000000000000000000000000000000000000b939539890000000000000000007a5b8b294000000000d9494b29db8c75c58a00000000000000000000000000075d9a628a99475d589b9451d78959e95d28c0000000000000000000000000005ae74b50cd9d3133150000000000000000009ae3132d5000000000b954e478900000000000000000078d99d50a000000000000000000b8d6e650a000000000000000000000000000000000000000000000000000000b8d79c2940000000007ae31d2940000000000000000000000000000000000007a575428e00000000000000000000000000000000000095579c589000000000000000000000000000d8c9532d5b9d3164cc000000000b9376458900000000000000000000000000000000000000000000098d99374a3a5b9370a7a535e50a00000000000000000000000000000000000000000000000000000056e714789000000000d8b95d2949a54dd28e96e50b58b000000000000000000000000000000000000000000000000000000000000000b9494b58b000000000000000000000000000000000000000000000000000000b9570c58b0000000000000000000000000000000000000000000000000000003a695d2930000000000000000000000000000000000000000000000000000005a69532cd000000000000000000000000000000000000000000000000000000ba54cb50e00000000000000000000000000000000000000000000000000000059d9a528b000000000000000000000000000000000000000000000000000000b9d31398a000000000000000000000000000000000000000000000000000000d8d74b5140000000000000000000000000000000000000000000000000000003ae6e550a0000000000000000000000000000000000000000000000000000009a574a4ce00000000000000000000000000000000000000000000000000000036e7264ca00000000000000000000000000000000000000000000000000000096e2dc58a0000000000000000000000000000000000000000000000000000005a5b8b50b000000000000000000000000000000000000000000000000000000d8d4e54cc0000000000000000000000000000000000000000000000000000007ae70a50d00000000000000000000000000000000000000000000000000000098d79c54a000000000000000000000000000000000000000000000000000000b956e628c0000000000000000000000000000000000000000000000000000009ae30b55300000000000000000000000000000000000000000000000000000036695e4ca000000000000000000000000000000000000000000000000000000b8c9564cb000000000000000000000000000000000000000000000000000000b8d59c50b00000000000000000000000000000000000000000000000000000094d99e4ca0000000000000000000000000000000000000000000000000000007ae50b54c000000000000000000000000000000000000000000000000000000d8d31d5130000000000000000000000000000000000000000000000000000005ae31d50b00000000000000000000000000000000000000000000000000000039db9c50a00000000000000000000000000000000000000000000000000000076e51398900000000000000000000000000000000000000000000000000000098d72e4ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099d31e54a00000000000000000000000000000000000000000000000000000036e9944cb000000000000000000000000000000000000000000000000000000d8d6e52940000000000000000000000000000000000000000000000000000007ae31394a00000000000000000000000000000000000000000000000000000056695e28b0000000000000000000000000000000000000000000000000000005ae94b29c00000000000000000000000000000000000000000000000000000059d76650900000000000000000000000000000000000000000000000000000079599d28c000000000000000000000000000000000000000000000000000000b9598b29c000000000000000000000000000000000000000000000000000000d946e528d000000000000000000000000000000000000000000000000000000b949532ce000000000000000000000000000000000000000000000000000000b957142ce000000000000000000000000000000000000000000000000000000d9d29c54c000000000000000000000000000000000000000000000000000000b9c31d58a0000000000000000000000000000000000000000000000000000007ae51330d0000000000000000000000000000000000000000000000000000009a574b296000000000000000000000000000000000000000000000000000000d8d4e474a0000000000000000000000000000000000000000000000000000005a66e5549000000000000000000000000000000000000000000000000000000d956cc54c00000000000000000000000000000000000000000000000000000072e51e549000000000000000000000000000000000000000000000000000000d9451d2cd00000000000000000000000000000000000000000000000000000056695378900000000000000000000000000000000000000000000000000000096e5132ce000000000000000000000000000000000000000000000000000000d9d2e42950000000000000000000000000000000000000000000000000000009ae2dc29500000000000000000000000000000000000000000000000000000076e31e50a000000000000000000000000000000000000000000000000000000d8c94b55300000000000000000000000000000000000000000000000000000076651d589000000000000000000000000000000000000000000000000000000b9d4e428e0000000000000000000000000000000000000000000000000000009ae29c54b0000000000000000000000000000000000000000000000000000003a69554cb0000000000000000000000000000000000000000000000000000009956e6549000000000000000000000000000000000000000000000000000000b9d31e29400000000000000000000000000000000000000000000000000000056e51e709000000000000000000000000000000000000000000000000000000d8d51474b0000000000000000000000000000000000000000000000000000009a535e293000000000000000000000000000000000000000000000000000000dad28b51c00000000000000000000000000000000000000000000000000000099d51e28d00000000000000000000000000000000000000000000000000000039d9a54ca00000000000000000000000000000000000000000000000000000099d98b29500000000000000000000000000000000000000000000000000000059cb9c5490000000000000000000000000000000000000000000000000000005a651d74900000000000000000000000000000000000000000000000000000036e99370a00000000000000000000000000000000000000000000000000000099572e28b000000000000000000000000000000000000000000000000000000d9376428d000000000000000000000000000000000000000000000000000000b9d70a50e00000000000000000000000000000000000000000000000000000059e7645490000000000000000000000000000000000000000000000000000009a554b58b

def A8 : ℕ := 0x3a5b932d43a55664cb00000000000000000000000000000000000076651d28e00000000000000000000000000039e95394a5666e55890000000000000000000000000007a650b54d5ae6cc54c00000000039d99474a00000000000000000000000000000000000000000000000000000000000000000000000052e6e65490000000000000000000000000005ae6d430d0000000000000000000000000005a66d4b4900000000000000000000000000099551e2cd000000000000000000b8b76458a7557a45890000000000000000000000000003a67544cd00000000000000000000000000000000000000000000000000000076e4e428e000000000000000000000000000000000000000000000000000000000000000000000000000000000b8d6e62943a655c54b000000000000000000000000000000000000b9494b29e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e72e28b00000000000000000000000000000000000000000000000000000000000000000000000036675c58a00000000000000000000000000000000000000000000036e9932d400000000000000000000000000000000000000000000000000000000000000036e7944cc99531e54b00000000095551e789000000000000000000b8c7544ce000000000b9d30b59400000000036695378a00000000000000000000000000076694a4ce5a651d2cd00000000059d98c54b000000000b92764789000000000000000000b9c31d29600000000000000000000000000000000000000000000000000000000000000000000000000000000059e94b54c00000000000000000056e6d498900000000000000000000000000099d3164cd00000000000000000000000000000000000000000000000000000000000000059e95330d00000000000000000000000000000000000000000000000000000000000000059e76428d00000000000000000000000000000000000000000000000000000000000000000000000000000000056e70c58b00000000000000000000000000000000000000000000072e98a4cd5ae2dd50c00000000000000000000000000000000000000000000000000000000000000000000000000000000095d31e58a56651d78900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099598b29d00000000056e31e50b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056694b58b00000000000000000000000000000000000000000000000000000079572e28c0000000000000000000000000000000000000000000007a574a50e98d9932d556e98b29c5ae2e454b00000000000000000000000000000000000000000000059cb9c28dd8a95d29c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099475d28e00000000000000000000000000000000000055e9539890000000000000000009a52d54ce00000000000000000000000000036e6e650a55cb9c5890000000000000000009a52dd2960000000000000000000000000000000000004e699d54900000000000000000000000000000000000000000000000000000094d79c58a00000000000000000000000000000000000000000000039e9554cc00000000072e70d58a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079571598900000000000000000056e7142ce000000000bae28b51c00000000000000000000000000000000000000000000096e4cb50ed8b764295d952d394c00000000000000000079551e9490000000000000000000000000000000000004ee99d28c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a57542ce00000000000000000000000000000000000000000000000000000000000000000000000079d52628d76e31e29400000000079d32654a0000000000000000000000000005669532ce000000000000000000000000000000000000000000000000000000000000000b946e528ed927642cd00000000000000000039d76650a0000000000000000000000000009a54cb54e0000000000000000000000000000000000000000000000000000000000000009559932ce99d50b58d7a535e29498d72e2930000000000000000000000000000000000000000000007a63154cd0000000000000000000000000000000000000000000000000000000000000007a631d295000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000993953b8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099d70a54e00000000055e95e28c0000000003a651d74a0000000000000000000000000000000000000000000003ae4e54cc99570d58b35d9a64ca00000000000000000000000000000000000000000000039db944cc00000000036e51e70a00000000000000000000000000000000000072e51e28d00000000000000000072e31e54a4ee7a454900000000000000000096e3132d600000000000000000036e5264cb99d313b8a000000000000000000000000000000000000000000000000000000395b9c50b39599d70a0000000000000000000000000000000000000000000000000000003a5b8b5133ae4e474a00000000000000000000000000000000000000000000079598b54c00000000076e2e458a00000000000000000000000000000000000072e71528e00000000000000000076e70c29600000000076e31398a000000000b9550b78c00000000000000000056e6e628cb8c55c58b2ee99d50a00000000095598b58b00000000075599398900000000000000000000000000059db8b50cd9530b55c000000000d8b75450d3669564cb36e98b51300000000000000000000000000079499d28d9556e6589000000000000000000000000000000000000d9550b2e5b9531e29cb952de50cb9431d58b00000000000000000059d76628c58d99d50b00000000076631d58ab9376428eb9d2d450ed8a95394bd8d70a7150000000005a574c58b000000000000000000d9c30b55536e72629378d9954cc00000000098d71578ab8d4e478a00000000098d59c54b00000000076e50b58c3ae6e529400000000000000000000000000000000000000000000000000000059d526749b8d59c29c00000000000000000076e51330e0000000003a575478a56e51e2cc000000000d8d2e455375499d589d8d2dd514000000000000000000000000000d8c55c29d00000000000000000000000000059599d2cc00000000000000000075599e28c0000000000000000005ae70a70d000000000d8c6d4b4ab8a95e50b000000000d8d4e42d575d99428e55d9a628b71d9ae28a0000000005957a474955599e709b8b95398a52e98b54b000000000d8b953315000000000d9431d29dd942dd50d0000000003959a54cb5a5b8b29c000000000000000000b9c50b54e52e9932cd000000000b9451d2ce0000000009a534b593b9d31331672e98b2955ae31d29c99d51334e0000000003ae51d2d47a574c29676e3164cc7a535398a32e99374a00000000096e50b29e98d79c295000000000000000000000000000ba529c29e0000000000000000007ae2e4295b9295e2cc0000000005ae4e42cd000000000000000000000000000b8c75c2960000000000000000007957a428d39d9a529300000000000000000098b95e54a99295e74979d98a50dd8b94b55400000000032e72e4ca52675d5890000000003a675c295000000000793966549d9294b74c75d526589b952e458b3ae31d513000000000000000000000000000b8b95e29400000000000000000072e513b89000000000b8d6d498a3a5766293000000000d8d6d43150000000000000000000000000000000000000000000007a554b58c99d31e29500000000000000000000000000098d7944cd000000000b8d51478b0000000009a53532d60000000000000000007a555330eb9570a70e51d9ae4c95a555e2cc71599e549000000000000000000d8d4d474c0000000000000000000000000007ae29c54c000000000000000000000000000000000000000000000000000000000000000b8c94b59339cb9c54ab8d70c5939ae29c29d00000000000000000000000000000000000000000000052e51e74979472e549d8d5142dd000000000b8b9564ccd8d6cc554d8a76454b56e4e4789d8a75d50c4ee72e50900000000000000000000000000095d98b2967a6313b4ad952e429db9d50b2a65a535e50b3ae55c29c4ee993949000000000000000000000000000b9394b58c9957152ceb954e42ce00000000000000000076e70a50e0000000007a53564cc00000000039695d50b0000000009a554b29eb9395330e000000000d946cc54d7a52e558a78d72e50a98d98b55300000000000000000098d52e4cbb8d78b5140000000000000000007ae2d450dda528b51d78d99394a794993b490000000003a555e70a0000000003ae6d494a000000000000000000000000000d8c74b51596e29c58b00000000000000000000000000098d6e654a000000000000000000b8c9532d6d9529c74cb8d7142d63a694b5533ae51474b00000000036e59c50b5a54e57890000000009956d4b89b8c6e558a0000000000000000000000000005a674b50d3a69532d556675c28e00000000000000000032e99d29336e79c2945a694b29d59e51d949000000000d9394b2a5000000000000000000000000000000000000b9c3154ce3ae70c553b956cc58cd8b51d94a00000000000000000099395e28d000000000000000000000000000000000000ba52cb5160000000003ae7142d5b956d430e00000000000000000000000000078c99d54a5ae70c29dd8d54b51cd9c29c54d00000000000000000039e76454a35e95e50a0000000000000000000000000000000000009a529d58b7ae31331500000000098c75d58a000000000b8d4e64ccd952d470d95d98a4ce39db9c29400000000039e95d294000000000000000000794765589d8d31395300000000000000000000000000032e9954cb79599330d52e715789000000000d94313b4bb8d51e2d494d99378a59c76654900000000095395e5890000000003a66e554a00000000059d9942cdd8c6e529500000000000000000000000000059d75498979d98c29559572e709d956cc2a500000000095d51e28e00000000000000000098d51e74ab9d2e4296000000000d8d50b754000000000000000000000000000b9d29c58c7ae30b55499d70d2965a66e528d000000000000000000b8c51d78ab9351d9890000000007a54e528e5ae31394b0000000000000000009ae2cb515b8d31e51396e2dc296000000000d9351d30d94d99e29355e76458951e95e54900000000000000000099578b50d00000000095579c28e000000000d8c31d553d9450b74d36e71478ad8c4e54cd32e79c54ad8b55c54c00000000071d995589000000000000000000b9474b50e00000000079d514b890000000000000000000000000005ae50b74c75d98c58a3ae74b514b9570c29e36695e293d8c51d2d55a631d54b000000000d9531331d00000000000000000056e78b50cb9531398b52e79c28d76694b296000000000d9331d54c9956e628d59499d74978d7a454a74d99e50a000000000000000000000000000d9d29c2a500000000000000000055d9947897ae50b2a500000000096e2d44ce00000000000000000094d9964cb96e30b59378d99d294

def A9 : ℕ := 0x56e31e29c0000000000000000005947657895a535e29c00000000000000000000000000000000000095531e58b00000000052e78b50d00000000000000000000000000000000000000000000000000000000000000000000000000000000036694b59335599e70a32e72e29300000000000000000000000000000000000056e50b78c59e51d30d39db8b51400000000000000000052e51e2cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae3139533a54e578a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a6313b4b78c993b4a3a674b51500000000000000000000000000039e76429500000000000000000000000000000000000079570d58c00000000000000000000000000000000000059472e74900000000000000000035e76458a52e31e54b0000000002ae99d50b00000000039d9942d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058d7a454b00000000000000000000000000000000000000000000000000000000000000078d79450d0000000000000000000000000000000000000000000005a66cc54d0000000004e599d58978b96654a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058d72e50b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e6993b49000000000000000000b9550b2e632e52e4cb00000000000000000000000000000000000000000000059d98c29d00000000000000000000000000000000000076e30b5940000000003ae6cc554000000000000000000000000000000000000b8d2e45932ee72e50a4ee71598900000000000000000056e70a70e00000000000000000055d98c58b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058c99d54b00000000000000000039695d29c0000000000000000000000000000000000000000000000000000000000000003957a474a00000000000000000000000000032675d58a00000000055cb9c28e36e70c59300000000000000000000000000072e3164cd0000000000000000000000000000000000007a554b2a659396674900000000000000000000000000079598b2a579d314b8a00000000000000000056e2e458b000000000000000000000000000000000000b8c74b5160000000003666e558a0000000000000000003a655c29d00000000059c754b8956e4e42ce72e50b58d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095d3164ce394b9c54b00000000000000000000000000000000000039675d50c00000000099d31335600000000000000000056e31398b0000000000000000000000000005a535398b00000000055e51d989000000000d8d31351d00000000000000000099d2d454e00000000056694b29e0000000000000000000000000000000000000000000000000000000000000000000000005957a42cd00000000000000000000000000000000000000000000078d7a42950000000000000000003ae54b51c0000000000000000000000000004ee72e28c0000000000000000000000000000000000000000000000000000009ae28b51d000000000000000000000000000d8b55c2a500000000000000000000000000000000000095d31e2963ae5142dd00000000032e98b55300000000000000000000000000000000000099570d29e0000000003a555e2d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038d99d51300000000000000000056674b50e5ae6cc2a500000000000000000000000000000000000000000000098d6e629500000000000000000000000000000000000000000000051d99578900000000000000000000000000000000000000000000000000000094d6e658a00000000000000000000000000000000000000000000000000000000000000056e6cc58c00000000000000000075396658900000000000000000000000000000000000000000000000000000000000000059499d2cd00000000000000000000000000000000000000000000000000000000000000000000000035e95e29439676454bb8c6e529600000000000000000000000000000000000000000000000000000056631d58b3ae4d474c0000000000000000000000000000000000000000000000000000000000000000000000000000000003a57542d65557a478956651d2ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075d98c29600000000000000000059d5262cd000000000000000000000000000000000000b8d6d43160000000000000000000000000000000000003a535e51300000000000000000000000000000000000000000000079d50c58d0000000000000000000000000005ae50b2e52ee9954cc0000000000000000000000000000000000000000000000000000000000000000000000003a555478b0000000000000000000000000007a630b55539599d2d400000000000000000000000000056e70c29e00000000000000000000000000031d9ae4ca00000000036e59c29c00000000000000000000000000000000000000000000000000000000000000000000000054d99e50b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075551e98900000000000000000000000000032e7944cd56e6d430e0000000000000000000000000000000000000000000000000000000000000000000000000000000002ee99d29459cb8b50d00000000000000000032e51e74a59e94b2a5000000000000000000000000000000000000000000000000000000000000000000000000b8d2de51400000000000000000000000000036e4e64cc3ae4e42d5395b9c29c00000000058d79d50c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051d9ae28b00000000000000000000000000000000000000000000000000000078d98b55499531e29d00000000032e59c54b00000000000000000000000000000000000000000000000000000000000000079451eb49000000000000000000000000000d8a71d50d00000000055e94b58c39576650b79571530e98a95e54b000000000000000000000000000000000000d8d50a71d000000000d9430b55d5a574a70e79d326295000000000d9231d74c71d99528e000000000d8a55c74c3ae2dd5149956cc58d00000000098b9564cd000000000793954b89b9351d30e35695e50b98b95e29500000000058d99d29c00000000072e70a54e9956d434e00000000099d29c58d0000000007a535331636e51e2d400000000055d52678936e78b51476650b54e39572e70a00000000098d51e2d500000000000000000098d78b5155666e528e00000000000000000000000000000000000094d98b5930000000004ee51e949000000000000000000000000000000000000000000000000000000000000000000000000b8a76458b00000000000000000039d98c5530000000003a66e529500000000035d99478ad8c2dd51559571d98900000000000000000055e95330e000000000000000000b8b75450e000000000d8d29c75452675d28e000000000995313b8b39e94b55451cb9d5890000000004ee98b54c00000000032e6e654a98d4e64cd000000000000000000b8a95e29c000000000b9294b78c39e9533150000000003ae2e45534ee99330d00000000099550b78d79472e28d76e2d450e78c9954cd00000000098d51578b0000000005ae29c74c78c99d29551599e749000000000000000000b9394b2a600000000000000000096e29c29e78d51e94ad942d394d00000000055d9942ce0000000005a650b74d000000000d9294b2e555599e2cc2e699d54a00000000000000000039d52674ad8b31d5540000000000000000000000000000000000000000000000000000007ae29c2a50000000000000000003a574c59378d52e4cc35e95398a52e70d58b00000000099351db89000000000000000000000000000b8b76429600000000075d52628e00000000000000000000000000078d993315b946cc54ed8d2d471500000000000000000071599e28d00000000000000000079531e54c000000000b956cc2a600000000000000000051e953b89000000000b9c29c54e98d70d59300000000000000000076e2e4296b8d70a71600000000098c55d58b9952de50db9d29c2a60000000005a554b78c00000000032e9932d50000000005ae2d470d00000000000000000000000000000000000094d9932d600000000000000000052e6e628d99d30b5955ae2e429d3ae70a715794715b89b8d4d478c76e31331600000000074d99398a96e2cb51600000000000000000052e98b29dd8a75470d7a529d58c5ae30b55c000000000d9d28b525b8b94b59459d4e59893559a64cb36e6e629439e51d94ad8a76429d00000000039d5664cc0000000005ae31331d3957a54cc0000000004de966549000000000000000000000000000d8d4d42e536e4e478a2ee99394a4e699d28d32e71578a94d59c58b79d51434e00000000055c7665893a66d4b4a3667544ceb9450b74e36e51478b00000000000000000036675c29600000000000000000000000000000000000000000000031e95e54a78c72e54a00000000000000000000000000035cb9c58a3a631d55300000000079476528eb8c51d2d65a52e558b51d95e589000000000000000000000000000b8d6cc59439e55c54c000000000000000000000000000d8b51d31500000000000000000000000000078d72e294b8d31399300000000072e51334e5a62dd50d000000000b8d4e42d600000000095295e78952e7152ceb8d5142de000000000000000000000000000b8b953316000000000d8d2d395455499d78900000000000000000058d99394b000000000d93313b4c00000000000000000000000000000000000072e313b8a5a574c29e79551e30d00000000072e70d296b8c4e54ce7a629c54d00000000070d99e54a00000000098d7152d60000000007557a428e000000000000000000000000000d8b4e550d5ae2d394c00000000000000000095395e28e78d71598a00000000000000000078d59c54c0000000007663154ce39c76654a00000000000000000000000000076631d296b9c30b55600000000095d50b58e000000000d8c4d474d95551e2ced8a75394cb9529c78c95578b50e78c76558ad8a94b55cb8b51d98a000000000000000000b8d50b7940000000007a52d550e00000000039d76629479396628d5a631d29d51e95e28dd8a95331d00000000000000000000000000075d98a50e99295e2cd3ae6d43159a529d29e99474b54e0000000004e672e549000000000000000000d9350b94dd9529c2e535e9564cc00000000000000000000000000000000000075598b58c00000000000000000000000000000000000000000000071d98d58a39499d74a00000000000000000000000000036651d78a000000000000000000000000000b9331d58c75d32658a000000000b8b55c58cb942dd50e00000000000000000074d7a458a00000000000000000059d74c58c000000000d8c6cc55500000000075499d28e94b95e58a00000000036e6d498ad8b51c54d98d31e5530000000000000000000000000004dd9ae50939599474b98d59c29d98b953b8a0000000000000000000000000007a52e529600000000059d51cb8900000000056e2de50c2ee7a454a00000000079295e94900000000074d9964cc0000000003ae50b75459c76628d52e6d4b8974d99e29499570a74eb8a95398bd8d50b4e539cb944cd76e50b2a6b9530b59c59d98a70d00000000039cb9c29536e7142d6000000000b8d58b51c3669532d600000000000000000075599330e00000000000000000000000000000000000039e75450d4e67655893a651d2d5000000000000000000d952d332500000000000000000000000000000000000036e31e513d8c313b5300000000098d6d4b8ab9431d29e000000000000000000b8c55c29eb8a75e50c75472e58959d75430e000000000d9429c74d72e31e295000000000b952d470ed8a51d94b59d32654bb927642ced8c50b75500000000039695394b00000000074c99d58a36655c58bb952e429e00000000000000000000000000098c7554ce00000000000000000000000000000000000098c75d29635d9a629300000000099d50b2aed8c54b51d3a64e54cd55e76428e00000000000000000079d31650dd8d29d51c59399d94900000000000000000000000000059e31d54cb9531331e9556e628e00000000000000000000000000059598b74c0000000000000000000000000005a54e52ce9a52cb55671d52e5897a534b59495598b29e4ee7a428d76e29c58c00000000059572e2ccba528b51e99394b58d000000000d9331d2a500000000000000000094d51e78a79498b54d00000000039d75498a715993b8900000000000000000099395334e32e79c295b952d398c94d7944ce0000000000000000007a54cc54e00000000094d79c29600000000000000000000000000000000000059d35e50cb8c31d593

def A10 : ℕ := 0x38d79d51400000000036e6d431600000000000000000000000000000000000000000000036e2e459300000000000000000000000000000000000000000000000000000038d7a455300000000078d51578c2e599d58a54d79e50c3a574a71639d35e51400000000000000000000000000032e7152d600000000000000000000000000000000000000000000039552674b00000000000000000000000000000000000059d4e530e58d98b55c56e30b59c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9331d2a63959942dd35599478b31d99578a00000000000000000000000000000000000000000000039576629c00000000000000000000000000000000000000000000000000000000000000055d98a70e00000000000000000000000000058d72e29c79d2a458d00000000000000000035e51d98a00000000000000000000000000000000000000000000059c4e5b8900000000074d99331672e31335600000000000000000000000000000000000000000000000000000000000000074d51e98a00000000000000000052674b54e5ae2d332500000000000000000036e50b79400000000000000000032e6e629500000000000000000070d99e2952ee98b5540000000004de96628d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e698b54d00000000000000000000000000072e2d454e0000000000000000000000000000000000000000000005a535331e74d79450e00000000039575498b0000000000000000002ee72e29400000000000000000000000000000000000000000000000000000079474c54e00000000000000000000000000000000000059c35e50d0000000000000000000000000000000000000000000004e672e28d000000000000000000000000000000000000000000000793525b8956e6cc2a600000000000000000000000000000000000000000000000000000000000000000000000000000000075d32629600000000000000000000000000078a95e54c0000000005a554b2e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036e58b51c0000000000000000000000000000000000000000000009a528b55e00000000000000000000000000000000000000000000039675394c0000000000000000000000000003ae2d471500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d95e58a00000000036e31399300000000000000000095394b58e00000000000000000000000000000000000000000000074d7a429600000000099d29c2ae00000000076e29c2a600000000000000000000000000000000000000000000000000000000000000072e50b2ae00000000000000000000000000071d98a54e00000000000000000000000000000000000000000000000000000000000000000000000000000000078d7153164e6715b8900000000000000000039695331d00000000000000000035cb9c29600000000000000000000000000096e28b51e00000000000000000000000000000000000000000000075551e30e00000000000000000000000000059498b74d00000000000000000056e2d398c3a52e559335695e29c00000000000000000000000000032e6d4b8a58d79394c00000000051e95334e00000000000000000000000000036e70a7160000000000000000000000000000000000002e672e54a59d2e558cb8d2d399498a75e50d00000000000000000000000000000000000039e51c54d00000000000000000000000000000000000000000000036651d2d679471534e00000000000000000059d51c34e00000000000000000000000000095295e2ce00000000000000000000000000000000000000000000000000000039d98a71500000000000000000000000000000000000000000000000000000000000000031e9564cd00000000039476654b00000000000000000094d51e2d600000000000000000058d99331d00000000000000000059376598900000000039399d94a000000000000000000000000000000000000000000000d8a71394d0000000000000000000000000000000000004e572e58900000000000000000000000000039c754b8a00000000054d99e29c00000000000000000000000000000000000000000000000000000071599334e00000000000000000000000000000000000000000000000000000039655c74c000000000000000000000000000000000000000000000000000000b9231d78c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072e30b59500000000035d9942d60000000000000000000000000000000000000000000000000000002ee59c54c000000000000000000000000000b8a55c78c00000000039651d94b00000000036674b51600000000000000000000000000051d9952ce0000000000000000000000000000000000000000000003557a64cc70d9964cd0000000000000000000000000007a52cc556000000000000000000000000000395b8b51c0000000000000000002ae7a454b98b51db8a39579474c00000000000000000036655c29e99351d34e56e29c78c00000000078c75550e4dcba5589b8a51d98b39472e74a00000000079395434e00000000000000000000000000000000000000000000000000000000000000058d59c74c99550b2ee00000000058c993b4b000000000b8d29c79400000000000000000000000000000000000000000000000000000059d74c2a60000000000000000000000000000000000000000000000000000000000000000000000000000000002ee51e94a0000000000000000000000000000000000000000000000000000000000000000000000000000000005a54cc74e98c74b5560000000000000000000000000000000000000000000004e676528e00000000000000000000000000000000000000000000000000000000000000000000000000000000078d70d59439c5664cd36631d59300000000000000000000000000000000000000000000000000000075498b54e54d99398b00000000094d78b5160000000009952d474e00000000000000000000000000000000000000000000055e31d58c000000000000000000000000000394b9c29d00000000000000000000000000000000000000000000074c9954ce00000000000000000000000000078c76529600000000000000000035e55c58c00000000094d59c29e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ee98b2a534d99e51300000000039694b55c2e676558a4ee70d58c00000000000000000000000000000000000000000000000000000000000000094b9564ce00000000059d35398c00000000000000000000000000052e70a74e0000000000000000000000000003a66cc555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8c54b51e00000000035e95331600000000000000000000000000000000000000000000000000000035c76658a59570d78c5a62d394d59d314b8b000000000d8d2d352539d7543163ae50a71d2de96654a38c99d553000000000000000000b8c6cc55600000000000000000000000000000000000000000000059531e74c000000000b9350b94e78d51e3152ee71598ad9330b56536e4e42d6000000000d8b313b540000000009556cc58e3947a54cd0000000003a53539930000000000000000005a52e529e0000000003666e529698d2de51556e2d470e52e2de50d000000000d8d29471d00000000098d50b79575598b2a652e50b78d00000000000000000074c72e58a0000000002e6993b4a78c98b55500000000000000000071d32e58a32e4e64cd5947652ce58c76558b00000000000000000051cb9d28e98a953b8b31cb9d58a00000000000000000000000000059571d30e000000000000000000d8a4e570d000000000000000000b9d28b526d8b4d494d00000000039e55c2a500000000000000000000000000032e51e2d598d70a7560000000005a534b59c98d6cc59500000000052e6cc58d00000000000000000098c55d29e00000000000000000059d32629db8b4e550e51599e2cd79d31435659395cb89b8c4d474e51e51db8998d5152de94a95e58b5a529d78c00000000000000000000000000078c55d58c00000000000000000059598b2e500000000000000000075472e28e98d58b51d94d6e6296d8a55c2e5000000000000000000b8b51d316d8b54b525000000000d9528b7250000000003ae31351d0000000003159ae4cb9956cc2ae00000000000000000038d99395300000000000000000078c715b8a00000000035e75450e2ee7a429500000000098b94b595b8a76429e000000000b9529c2e600000000000000000079470d58d00000000078b95650d0000000000000000005557a42ce54d7a458b00000000000000000000000000000000000000000000058d71598b00000000072e29c58d3ae29d51c50d99e54b36e2de51400000000000000000079295e30d95d29c58e39d326553b9430b55e78c72e29500000000098d4d478db8d29e51c32655d58b56650b74e00000000000000000059472e2cd39396674a00000000099394b2ae2ae72e50b55598b78c00000000095d30b59600000000000000000099294b78d56631d29ed8d29c4e5000000000d8c2d395575d31650e00000000052e70d29e7ae28b525000000000d8c29c75574d59c58c000000000b8a75398c00000000000000000032e70d59375d50c58e0000000002ae79d50c00000000036e6cc5942ee993315000000000000000000b8a95331e98a95e29d5666cc54e3ae50b4e535599e2d40000000000000000000000000000000000003ae4d42e500000000000000000000000000000000000000000000055472e78994b95e29679550b98d00000000000000000000000000000000000000000000098d313b9339476578a52e313b8b98d6d435699530b59d52e6d434e58c72e54b00000000059e31d2a5000000000d9329c94d00000000000000000000000000000000000000000000000000000000000000078c59c54d00000000000000000079570d2a600000000000000000000000000000000000058d7a429db942d394e00000000000000000000000000079570a94e000000000b9429c74e3957a42d5b8c2dd51600000000000000000094d31e5930000000000000000000000000000000000009942dd54e00000000000000000051e94b58d00000000000000000076629c54e35695398b00000000032e51578b00000000000000000098b95335659c74c58d36e4d478c3a650b75500000000000000000055d5262ce0000000004ee71530e00000000079d50c2ae78d59c2a576630b55632e59c29d39572e2d471551eb89795313b8c00000000000000000039675470d35675e50c000000000000000000000000000b8b55c2a639671d50d00000000000000000000000000000000000055c76628e4d599e94939e31d5540000000000000000005ae29c2e53557a478a00000000095531e29e58c79d50d56e2e429e0000000000000000009952d398d31e953b8a00000000031599e74a98b55c58d4ee31e54c99529c78d0000000000000000000000000004dd99598975531e58cd9231d2e500000000059e50b94d0000000000000000000000000000000000000000000002ee79450d0000000000000000000000000000000000003a54e52d600000000055cb8b50e4e651eb4951d95e28e00000000039598b7542e69954cd0000000000000000000000000000000000000000000000000000005a52d570e0000000000000000000000000003a55542de00000000055d98c29e00000000000000000059399d30d4e599d28e00000000055e94b2a652e31e29db8d50a71e35d98c59355e51d30e75295e98999531335e00000000000000000059372e94900000000051c76e5893267554ce59471db8900000000079431e54d35e94b594d8c29d51d35cb944ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d5262d5d8a31d55c3a64d474d39d74c59400000000039571d98a5a630b55d78c51eb4a00000000059e313b4c0000000000000000004dc9ae54900000000059d31670d00000000038d72e51371d52e28e00000000098b75454e00000000074b96658a4dd96658900000000039c7662952ae99d29c59d50c78d59c75434e00000000074c99d29658d51e94b00000000079531e2a500000000026e99d513000000000d8a75332555499d2ce54c99d58b0000000002a699d54bd8d29395c32e31e55378b954b8a00000000000000000000000000078d31e5540000000000000000000000000000000000004de954b895662dd50e79394c58d00000000000000000035d52678a000000000b8a75470e00000000000000000000000000000000000039cb8b515b8a71d50e3a6313b5300000000039e4e550d3664e54ce00000000000000000035676458b00000000031e95e295000000000354b9c58b00000000032e78b515b8b31d5940000000004dd9ae28c31695e54b75396628e000000000b8d31351e00000000039d55478c2ae99394b00000000000000000000000000039e51d31558b99d54c2e699d29556e31331e000000000000000000000000000000000000d8a51c74d000000000d8d4ca72571d98d2960000000000000000005a629c74d0000000004ee51e30d00000000000000000000000000051d98d58b00000000000000000095d50b2b6000000000000000000000000000000000000000000000b8d2d4716000000000b8b51c54e00000000032675d29600000000035e764296000000000d8a4dd94c51d52e789393b9c54c00000000000000000000000000000000000000000000000000000078b96629500000000000000000070d993b8a00000000000000000000000000094d4e64ce5939662cd00000000058c99d29d00000000099331d58d00000000071598b58d00000000079d30c59500000000039499d2d53ae2d395471396e589000000000d8b50b95558d6ee50c0000000003ae29c7543a654b51d3a554b79400000000039d51cb8a000000000b952d332600000000036e5142de3a62dd51539d4e598a000000000b8d50b4e60000000007a529d2a600000000000000000058d79470db8d4d42e639676429db8c50b75600000000056e50b2e6d8a51d31d00000000000000000000000000055399d98900000000055d32658b9552de50e000000000000000000553966789b9294b2e678c52e4cd95550b78e31d9ae2932ee52e4cc000000000000000000000000000b8a94b59c00000000074d98b59478d4e650d2dd9ae50a58b96654b00000000000000000035499d78a

def A11 : ℕ := 0x2e6715b8a00000000078b525b8a00000000038d7947150000000000000000002dd99598a3ae29471d0000000000000000000000000000000000000000000004ee70a94e2e651eb4a75295e30e00000000000000000055d50c78e000000000000000000000000000000000000000000000000000000000000000000000000b8a51c74e0000000003937a550d00000000000000000058d71531e2ee59c2a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098d50b4ee2a679d50d00000000058c76529e74d4e650e00000000059570b94e00000000035396678a00000000054d79398c000000000d8b29c9550000000000000000000000000000000000000000000000000000000000000002ae7a429d00000000000000000000000000000000000000000000000000000032e6d435600000000000000000000000000000000000000000000000000000034d79e51431d52e78a000000000794313b8d32e58b51d00000000055c35e50e98d29e51d0000000000000000000000000000000000003666cc55600000000000000000000000000000000000000000000000000000000000000075531e2a600000000000000000000000000000000000000000000000000000039e54b52500000000059d30c59d59570d2e60000000004de95434e000000000394b8b51d00000000039d50c79500000000058b95670d00000000031c76e58a0000000000000000000000000000000000004dd52e98939395cb8a00000000000000000039574c59c0000000004d499eb4900000000000000000000000000000000000000000000000000000035d5262d600000000000000000074d59c2a600000000000000000000000000050d99e29d00000000000000000000000000000000000000000000039655c2e500000000000000000000000000039c74c595593725b8900000000000000000039535e51c00000000000000000000000000000000000000000000000000000031e75454e0000000000000000000000000002ae98b55c00000000094a95e29e00000000000000000000000000000000000000000000095530b59e3557a42d600000000000000000000000000000000000058d59c2e500000000078d58b5250000000003662dd5163a554b4e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dc9ae54a00000000000000000000000000000000000000000000000000000035e51d3160000000000000000000000000000000000000000000003a535351e00000000051d94b58e00000000038d79395400000000000000000052e30b59d71531e58d70d98b59500000000094b55c58e3a52d571600000000059398b94d00000000000000000031e51db8a38b99d554393b9c2a500000000000000000000000000078d5152e639631d55c00000000000000000000000000000000000000000000000000000070d79454e00000000000000000035676429e0000000000000000000000000003ae2d352500000000000000000000000000000000000000000000098a71d54e00000000000000000035671d50e00000000000000000000000000000000000000000000031cb954ce00000000000000000039671394d00000000000000000059394c78d00000000039571d3160000000000000000000000000000000000000000000003157a64cd35c5664ce00000000059471d34e00000000075d50c2b600000000000000000000000000058c79394d00000000000000000071d50d58e0000000000000000000000000002de954b8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071d31654e00000000078c74c55632674b55600000000000000000000000000000000000000000000000000000000000000000000000051d98d29e00000000051d52e2ce00000000035399d98a0000000000000000000000000000000000000000000003664d474e00000000058c75570e00000000051598b78d0000000005a529d2e671551e34e00000000000000000031e95335600000000075550b98e00000000055d32629e000000000000000000b8d4ca7260000000002ae79470d00000000039c75435655399d30e39651d31d000000000353b9c58c0000000000000000000000000000000000000000000000000000000000000002e672e2950000000003a629d51d2ae99331d2ae59c74c0000000002e659c54d00000000000000000000000000000000000035e4e550e0000000002de95650d00000000000000000000000000038c79d51500000000000000000000000000000000000000000000000000000000000000039575431e2e599d2960000000007942e554e00000000074a95e58c3939662d500000000000000000059c4e534e95550b2f60000000000000000000000000000000000000000000007a528b5660000000000000000000000000004de525b890000000000000000000000000003a554a71e00000000000000000000000000000000000052e31335e00000000070d99335600000000059474c74e00000000000000000000000000000000000000000000000000000000000000000000000079352534e0000000000000000000000000000000000004e572e28e56630b55e00000000000000000000000000000000000036e4d42e600000000098a51db8b00000000039d51c35600000000000000000052e50b2ee32655d29e00000000039399d31500000000000000000095d29c2b600000000031cb9d29600000000099331d2ae0000000000000000000000000000000000002ee51578c000000000000000000000000000b9231d2e60000000003559942deb9330b5660000000000000000007953133660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee71531600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074c59c54e0000000000000000000000000009552d398e00000000000000000000000000000000000099d28b52e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035675470e39372e94a00000000000000000039476629d00000000000000000000000000000000000000000000029e99d54c4d599e30d00000000000000000074d51e31698a55c78d00000000035695331e00000000099529c2ee00000000000000000000000000000000000000000000000000000000000000039299d94b00000000034d993993000000000000000000000000000b8d29471e2ae79394c00000000000000000055498b74e00000000000000000094d2de5160000000000000000000000000000000000000000000002d599e94a00000000000000000000000000054d99331e98c54b55e00000000000000000000000000000000000095331d58e59c74c2ae39376598a0000000000000000004dc9ae28d00000000000000000000000000000000000000000000000000000000000000056e29c2e600000000076e28b5260000000000000000000000000000000000000000000003947652d658b99d2a571598b2ae2a6993b4b00000000000000000000000000000000000059470d78d59376530e00000000000000000000000000000000000032e70a75636654b51e00000000000000000000000000055d31670e00000000000000000035cb8b5160000000000000000000000000000000000000000000000000000000000000000000000000000000004dcba528e0000000002e572e58a00000000058d51e31d00000000098d2d399500000000000000000000000000059d2e52a600000000000000000000000000039c35e51500000000000000000095294b78e00000000000000000000000000056629c74e00000000036e2d399400000000098b55c2ae00000000000000000000000000075431e54ed8a4dc94d00000000000000000054d7a429e00000000058d31e55c00000000036650b75639d3167150000000000000000004dd96628e32e2de51500000000058b954b8b98d50a75e78a95e2a500000000000000000055e50b94e78c70d595000000000000000000b8b4d494e58c6ee50d00000000000000000032e5152de3955262dd0000000000000000000000000000000000000000000002ae71598b39471db8a0000000000000000000000000005539662ce58c98b55d74d31e59400000000000000000079294b98d00000000000000000056e2d3326d8b29d52500000000000000000055472e2ce4e631e54d00000000000000000031d9952d659431e74d00000000000000000071d32e29600000000000000000050d993b8b00000000059c35398d36e29c794314b9d58b35499d2d600000000000000000000000000036e50a71e98d29c795b8a4dd98c0000000000000000000000000000000000000000000007952d494e78c51578d000000000000000000b8b54b52651396e7890000000000000000004e598b54e39675332558b993b4c38b9665534dd99530e52e2d398d00000000000000000099350bb4e00000000000000000000000000035d98a71600000000000000000038c72e55339d4e531670d59c58d0000000000000000009942d3b4e00000000058d4de94c00000000078d70a956000000000000000000000000000b9528b72639479474d00000000029d9ae50b000000000d8a4dd3252d695e54c26e72e51378c55d2a64de94c58d38d59c75454b96658b3547a54ce00000000000000000000000000051e51d34e00000000035675398c39296674b51d98a74e79530b5a500000000054c72e58b74c98b55600000000000000000000000000000000000000000000000000000026e99395399294b2ee39e4d494d00000000058c51eb4b00000000031675e50d00000000034c99d59379470ab4e4dc96e58900000000000000000052e6cc2ae31e94b59554d59c78c0000000002e675550e52e29c78d00000000000000000078c71535600000000000000000000000000000000000000000000000000000000000000074b95650e00000000000000000034d7a45932dd96658a32e50b79500000000000000000000000000000000000000000000000000000094d50b7960000000002ee31e5540000000009952d332ed8a50b95d0000000002a599d58b51cb8b54e00000000000000000000000000031d9564ce000000000000000000000000000b8d2d3526d8d29372526e79d5142a676558b00000000059c2e558d0000000000000000005a52cc55e00000000000000000000000000000000000000000000000000000000000000035e55c2a600000000000000000000000000000000000000000000000000000000000000051c76e28e00000000058b76558c00000000055598b2e698b31d59500000000051d32e58b39d5542e639651c74d000000000000000000000000000d9230b76500000000000000000098a75474e78d50b995d8a313b5c00000000059395c34e98a94b59d00000000038d51e95375d30c59600000000000000000000000000079d2a42ae58d4e670d0000000000000000000000000002de96629500000000000000000075470d58e00000000000000000000000000055e31d2a62a699d29d58d70d59c0000000004ee70d2a600000000038d6ee514000000000b8a51d31e99231d78d58d6d598c00000000000000000031599e2d5000000000000000000b8a4e570e2ee4e650d00000000054d51e98b00000000039598b4e500000000000000000000000000000000000000000000000000000098d31355e00000000078d313b9431599578b59d31435e59372e30d39376654c0000000009556cc2b600000000039531e7540000000003a54cc756000000000000000000000000000b8c29d51ed8c29395d39d353994316953b8b95529c78e4e670d58d00000000058c715b8b59d4cc94e71295eb8900000000000000000035e51c54e55372e98954d98b59c00000000098b4e554e59e30b56500000000000000000079394c2ae0000000000000000000000000000000000002e698b5553954e674c38c993b5331d95e29639498b75555531e78c000000000b8a55c2e600000000000000000000000000054c79d50e32e6cc59500000000000000000036e31351e00000000000000000000000000094d6cc59600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059d3533260000000003a529d79431595e58b00000000079529c98d3964dd94c00000000000000000078b94c595392b9c74c000000000b8a71394e39c55478d00000000032e313b9354d79470e0000000002dd9ae29400000000074c52e4ce3ae29c4e52ae72e29c0000000004e674c54e00000000000000000000000000098a95335e00000000000000000000000000000000000000000000035579478c00000000098c2dd55600000000000000000000000000000000000032e4d478d00000000000000000000000000000000000035655c78c00000000094d4d478e78c31e55558a95e74c38d71599355c74c58e00000000000000000000000000000000000078b56458d36e29e51c00000000071396e28e4ee50b98d00000000030d99e55335472e78a2ee51e31500000000000000000079550b32e00000000000000000000000000098d2d475600000000000000000031d98d59300000000031695e29d0000000000000000002e59954ce00000000035e31d59439d314b9370b96e58a0000000002ee70d594000000000b8b50b95600000000039d2e559400000000000000000000000000058c55d78c0000000004e671534e98a75398d000000000000000000b8c2d39560000000003ae29395c00000000000000000078d4d498d000000000394754b8b98b51d35600000000000000000038c76559372e29c2ae3a62d39554ee313b8c00000000094a75e50e3ae4ca72500000000039551cb8bb8d29c4e60000000000000000002a672e54b00000000000000000000000000000000000036e2d471658d79332500000000000000000000000000031e55c58d00000000000000000036e50b4e6000000000b8d29399c00000000059d50c2ee59531e2e500000000026e7a4553b8a75332658b96629d58b72e54c35552678b00000000039598a71d0000000000000000000000000003964e570d00000000000000000078b95435658c72e29d0000000002ae51e94b70d51eb8a0000000004cd99e54c00000000052e2d474e5ae28b7250000000000000000002dcba558a58c59c74d000000000000000000b8c29c7560000000004dd98d58c00000000075d2a458e39399c54d00000000000000000000000000051e31d58d2ae6ee50c35651d98b95394b2b63a629c75578a953b8c00000000035c76629600000000038d59d51c3954e598b00000000050d79e50d00000000035d32659300000000059e29c94d54b99d58c0000000000000000003957942e539570d79400000000094d58b51e00000000000000000000000000098d4d42ee4dc995b8935694b59c0000000005662d394e39e50b955000000000000000000b9329c94e2e652e4cd00000000035476658b354b9c29e51399db8900000000029e96654b00000000038d99351d00000000000000000039c4e5b8a00000000000000000026699d5532e676529659d2a478d2e655d58c00000000094b94b5964ee31e2a52d59ae4cc0000000005262dd54e00000000000000000000000000074b96629639472e2d500000000000000000000000000079332558d00000000000000000075394c58e00000000000000000000000000074c72e29600000000035598b794000000000000000000000000000b8a31d59c00000000051e94b2ae00000000039e313b5400000000079470d2aed8a54b72500000000000000000054c99d29e000000000000000000

def A12 : ℕ := 0x58d313b9c26e51e95371d30d5963937662a54ee31336600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054b99d2a600000000026e59c7540000000000000000000000000002e671535600000000000000000000000000000000000000000000000000000034c72e5930000000000000000000000000002ae7933250000000000000000000000000003944e5b8b0000000000000000002e552e4ce00000000000000000000000000000000000000000000036e29399c00000000000000000000000000035399c54e31579478d00000000000000000000000000039299d31d3557942e600000000000000000026e71599300000000000000000000000000000000000000000000039398b95500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055531e2e600000000000000000000000000054d4de98c00000000000000000000000000000000000000000000000000000000000000095331d2b600000000000000000038b9567150000000002a672e29d2a655d78c25e96655331d52e2d600000000000000000039372e3150000000002a66ee50d00000000000000000000000000000000000000000000000000000000000000000000000036e29c4e629d99598b00000000000000000000000000000000000000000000000000000070b95654e00000000000000000000000000000000000000000000000000000000000000050d79474e0000000000000000004d598b98d00000000000000000000000000000000000079529c32e00000000000000000000000000039474c7560000000003a529571e00000000000000000000000000000000000000000000000000000030d993b9300000000000000000000000000000000000000000000000000000079294b32e00000000000000000034b96659339279d94c26e794715000000000313b9c58d2e655d2a60000000003954e531e3ae2937250000000000000000000000000003954e62e531e51d35600000000052e2d332e0000000002d599578c00000000000000000000000000050c79d54e0000000000000000000000000000000000000000000000000000000000000002ae6d598c00000000000000000000000000000000000000000000034d59c79400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029d96658b59394c2ee00000000000000000098a4dd98d00000000031675398d98c29d55e0000000000000000000000000000000000000000000004de52534e00000000098b4d4b4e00000000000000000030d79e515b8b29d5260000000000000000000000000000000000000000000000000000000000000000000000002d695e2a50000000000000000002dd52e98a00000000000000000000000000000000000000000000000000000000000000054c98b55e00000000000000000000000000038d71551e00000000000000000000000000000000000000000000000000000000000000000000000000000000038b72e5540000000000000000000000000000000000000000000000000000000000000002e572e29635296678b00000000000000000000000000029e954b8b00000000050d79398d0000000000000000000000000002a698b55d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a95e7540000000000000000000000000002a675570e4cd99e2a500000000000000000000000000031552e78b55431e74e00000000035372e98a4d39a5b890000000004d396e98926e7939540000000000000000000000000000000000000000000000000000003927a570d71550bb8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003564e570e0000000000000000000000000002cd99e5540000000000000000000000000002ee70a95600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058c31e55d0000000000000000002dd98d5942de94c59500000000000000000031396e78a00000000000000000000000000000000000000000000038d59395c00000000000000000000000000000000000000000000000000000000000000074d50b99600000000000000000026e99351d00000000000000000032e31355e0000000000000000000000000000000000000000000000000000000000000000000000002a651eb4b00000000000000000071d50d2b638b954b9300000000000000000034d79471600000000000000000000000000000000000078a55c98d00000000000000000000000000000000000055e29c94e00000000000000000000000000000000000058b98b5650000000000000000000000000000000000000000000000000000002dcb9550e39394c79554d51e31e0000000009552d333600000000000000000000000000000000000000000000000000000000000000000000000000000000031e55c2ae38d79352500000000000000000000000000000000000035376658c0000000000000000000000000000000000000000000002dc995b8a29599e94b00000000000000000000000000000000000000000000000000000035c55478e0000000002dd9662962a6715b8b32e2d47560000000002e598b55600000000000000000000000000000000000000000000000000000000000000000000000025d9ae51300000000000000000000000000000000000038c75571600000000078d50a7660000000000000000000000000004dc99534e00000000000000000000000000000000000000000000000000000000000000051d31674e000000000000000000000000000000000000000000000000000000000000000352b9c78c000000000000000000000000000000000000392b9c2e500000000000000000000000000000000000000000000000000000059c2e52ae00000000000000000038d4e671554c79394e4ee30b5a50000000000000000000000000000000000002de9543560000000000000000000000000000000000000000000000000000000000000000000000000000000002ae71531e31476e58b0000000000000000000000000000000000000000000000000000000000000000000000000000000002e670d59500000000039272e94b0000000000000000000000000002a679394d0000000000000000000000000000000000000000000000000000000000000000000000002d6953b8c0000000004e670d2ae00000000031e4e554e00000000000000000000000000000000000039654b72500000000000000000032654b55e3964dd32500000000000000000000000000000000000000000000000000000032e4d42ee0000000000000000000000000000000000000000000002dd99531600000000000000000029c9ae54b00000000000000000000000000026672e55300000000070d31e59500000000000000000000000000000000000058b715b8c00000000055d50c2f600000000000000000000000000000000000000000000000000000000000000035655c2e600000000000000000000000000000000000031e31d59500000000000000000039551c35e00000000000000000000000000034d99351e0000000004e62e554e39379494d00000000000000000000000000058b72558d00000000058d58b72500000000000000000000000000000000000000000000078c313b95000000000000000000000000000000000000000000000000000000354b8b51e59331e94d2dc96e58a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039470d79558c71535e00000000000000000000000000000000000000000000058d6d532600000000059c4ccb4e00000000000000000000000000000000000098c2d3b5626679d51531694b59d000000000000000000000000000d8a29c95d55c74c2b60000000004dc98d58d00000000058b95435e0000000000000000000000000003a629395d31d94b596b8c29395e36e2d352634b99d59455394c78e78c54b56635476629e39376531600000000035d50c7962de56458d00000000000000000000000000035c35e51600000000098b50bb5600000000031655c78d00000000055c35398e55c2e558e0000000000000000000000000004e531e54e00000000032e50b4ee39d3535260000000004dcb8c54e59530b7a558c74c55e94d29c79638b7655942e674c55600000000000000000000000000000000000074c70d59600000000000000000000000000078b5253562ae4de94c74a95e2a600000000035598a71e26e6ee5142e651578d54d31e59c0000000000000000000000000002a579d50e00000000039c4e535639550c79d00000000000000000075294b98e353b9c2a639435e51d4dd98d2a600000000000000000000000000000000000000000000026e59d51c38c55d79451372eb8978d4d432e38c51eb5351d31d58e00000000000000000000000000000000000039d50c4ee00000000039471d35654d59c2e60000000000000000002ae59c2e500000000000000000035c74c59600000000000000000000000000000000000078d29e52500000000000000000031695335e00000000000000000098d29399d4dc52eb890000000007942d4b4e98d29c4ee58c4de94d4e570d58e2dd95650e58d50b99d0000000002dcba529675470d2b62de525b8a0000000004cd993b8c00000000054c6ee50e2ae31e55c2ee50b99500000000000000000000000000038a99d55c58b525b8b396313b5c31671d54e35e4d494e00000000078a72554e0000000000000000005a528b76600000000039d2a479532e50a75e79350cb4e00000000059372534e39474c59d51e31d2ae56e28b72698d4ca72e50d98b59d00000000000000000058d70a95e00000000000000000098a713b4e32e2d399539e29c95500000000078c70ab5654d4e670e94b55c2b64e670ab4e2ae4e670d00000000058d4dc98db8b29c95635651d31e98a55c2ee00000000000000000051598b2ee00000000000000000031c76e29600000000000000000052e29c2ee51531e78d000000000393754b8c50d59c78d00000000035479474e75332558e0000000000000000002e631e5550000000002d595e58c58b56478d75550b33694a75398e00000000000000000000000000039578a7250000000000000000000000000000000000000000000000000000003554e678c2e559c54e2ae70d59c00000000000000000000000000000000000000000000000000000000000000029e95670d3564dd98c58a95e2e5393725b8a0000000000000000005262d3b4e00000000034c79d51698d2d352e39276674c54b95670e0000000000000000000000000000000000004de32558d00000000039535399c3952e559c78b32559594a94b59e000000000266993b5359d2cc56600000000000000000071394d58e00000000034d59e51c00000000051e50bb4e39c35399539c2e559594d50b4f600000000095294b2f600000000000000000000000000000000000000000000000000000039475435e4ee50b32e00000000000000000050d99335e4dd52e30e2d57a650d00000000000000000058c70d59d94a55c78e38d4de95439d31455e00000000000000000039570b9560000000000000000000000000003662d395600000000000000000059470bb4e00000000000000000099330b56e00000000029d9ae29c00000000000000000035631d59c59470d2eeb9230b76600000000000000000000000000000000000000000000000000000055372e30e00000000000000000000000000029e993b4c35e50b9560000000000000000002a659c74d95d28b53639295cb8b54a95e78c54c59c74e3567533265942e574e0000000007933252ae31cb8b5560000000000000000000000000000000000000000000002a572e58b0000000005952dc94e35d31671654b72e58c00000000075530b5a634d79399438d51e51d00000000075d2a42b63944e674d31595e29e70d51e35600000000000000000000000000000000000032e29e51d00000000000000000074d58b52600000000038c6ee51500000000058d4de32500000000098a51d35e74b94c59600000000035299d98b39650b95d00000000029695e74c35e54b5262dc9ae29500000000000000000000000000000000000000000000000000000000000000079231d98d38c59d51d31c56e4ce000000000b8a50b95e754313b8e00000000000000000000000000039531671d39299c74d00000000038d59471d29e72e54c51399d34e94d2d399659c35332e75529c98e39276598b4dd32e58c3555262de00000000070d4e654e59374c94e55470d78e00000000000000000039395c3560000000002d499eb4a00000000000000000000000000000000000000000000035531e7940000000000000000003964dc94d54c72e29e00000000000000000074d4d498e0000000004dd94c58e0000000000000000004cc99e54d39372654d50d51eb8b78c5152ee00000000051c35e54e51d50d78eb8a4dc94e78d50b52e75394c2b64e6313b8d00000000000000000029e96629d26676559378a75494e70b96e29635671394e72e28b52e78d29c99500000000000000000000000000078a51db8c54b96629e0000000000000000000000000000000000004ee29c98d0000000000000000000000000003159952de58c55d2e655d30c59e0000000003537a550e00000000031399db8a00000000036629d51e2d49ae4cd38c79395578a94b5a500000000026599d59338c715b9358b72e2a500000000000000000000000000039c5542ee00000000000000000031575e50e54d79332650b99d58d34d51e99336e29471e31675474e4de94c2ae00000000094b31d5960000000002d599e31539531e4e500000000074b56458e38d59c4e5000000000000000000393b8b52500000000000000000000000000000000000029e76558c58c6d598d31598b7952d4b9d58c00000000000000000079431336e00000000032e29c79551c74d58e0000000003954dcb8c59d2a42ee39e29d52535651c74e00000000050b96e58b71295e34e00000000099329cb4e000000000000000000d8a29d72500000000074c51578e25e99d554000000000d8b29396535472e2d600000000000000000000000000029d99d58c00000000000000000000000000051d32e29e39431e75500000000000000000038c59c75500000000098a31d59d38b993b5499528b72e00000000000000000058b59c94d00000000000000000000000000000000000051396e2ce00000000000000000000000000000000000098a75332e31d55c58ed8a4cb9653539662d64dc96e28e00000000000000000099231d2ee00000000000000000000000000000000000000000000000000000094d29e51e00000000055e30b56695529c2f64dd98a94e00000000000000000078a95336658b94c59d35598b4e698a4e574e2ee58b5253a529d4e60000000002a676529e59332578d000000000000000000000000000000000000000000000b8d29372600000000098b54b52e2ee313b9400000000051d94b2b62ee5152e694d4d42f6000000000b8a54b726b8a4dd32629e99d2a500000000000000000071531e2ae70a95e58d00000000070d59c2ae55d2a478e00000000000000000031d32e59358b51eb4c0000000003929662dd2a599d29e78b5642ae00000000000000000000000000078d2d495636e4ca72600000000059370d98d00000000036629c75635498b7560000000002ae51e31d31d98a7564ee2d494e39570d4e600000000055398b94e00000000000000000000000000098d29475e000000000000000000000000000000000000314b9d29e58b7652a62ee4d498d00000000000000000039d54a72600000000000000000000000000031651db8b74c31e55600000000038d6d599429cba558b00000000078c2e555600000000000000000095231d78e00000000000000000000000000000000000039d4cc95678d3135660000000003262dd55635399d316000000000

def A13 : ℕ := 0x26e79352500000000000000000000000000000000000000000000000000000000000000000000000000000000031372eb8a00000000030c79d55639279d3252d495e58d0000000000000000000000000004dc98d2ae0000000000000000000000000000000000000000000003934e694d3954cc7a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000353b8b52650b99d2ae00000000000000000035394c7960000000000000000004dc52e34e58d50b72e0000000000000000000000000000000000002a598b55e0000000002a671535e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d99e55c0000000000000000000000000000000000000000000002de32559500000000039294c79d00000000000000000000000000026572e5930000000000000000000000000000000000002d579498d00000000000000000070d58b52e00000000000000000000000000000000000000000000000000000035c2e559674d50b5360000000000000000000000000000000000000000000003164e574e00000000000000000078a4e594e00000000000000000035470d7964d39a534e00000000000000000000000000000000000000000000031396e2d600000000000000000034d59c4e600000000029e56478d00000000000000000000000000026655d79431296e78b0000000000000000000000000000000000000000000000000000000000000000000000002d4b9d2a60000000000000000000000000000000000000000000000000000002a631e55d29e525b8b0000000000000000002ee29c99500000000000000000000000000031594b59e00000000000000000000000000026e71551e00000000000000000000000000000000000026659d51d3927662e500000000000000000000000000000000000050d59c2ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c6d598e00000000000000000000000000038d5937250000000003537662a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d595e2a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a95e7940000000000000000000000000000000000000000000002957a670d35c35399626679395500000000000000000000000000000000000000000000035379494e2d496e4ce0000000000000000000000000000000000002ee29e5250000000003564dc94e0000000000000000000000000000000000000000000000000000002666ee5150000000000000000000000000000000000004e570d2b60000000000000000000000000004cb96e58c00000000025699d55c00000000029c995b8b00000000000000000000000000000000000000000000000000000000000000000000000031c35e5562a579394e0000000000000000000000000000000000000000000002d476e58c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039272674d0000000000000000000000000002a56ee50e0000000000000000000000000000000000002d39a5b8a0000000003137a554e00000000000000000026e4e671500000000000000000000000000000000000000000000074d29e5260000000000000000000000000000000000000000000000000000000000000000000000003564dd32634d4de9942a572e29e000000000000000000000000000393714b8d2d672554e00000000039c4ccb560000000002ee50a76600000000000000000000000000035299d31e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b525b9300000000000000000038b72559500000000000000000000000000000000000000000000000000000029d99d2a600000000000000000000000000031531e7950000000000000000000000000000000000000000000000000000000000000000000000000000000002e670ab5600000000000000000000000000000000000000000000000000000000000000000000000000000000029e72e2a54e62d4b4e00000000000000000000000000000000000000000000000000000031598b4ee00000000000000000000000000000000000000000000000000000030d79399500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b95455e0000000000000000004cc993b8d00000000000000000038c4de9550000000000000000000000000000000000000000000000000000000000000000000000002de52535600000000035e29c95600000000035435e51e00000000000000000000000000000000000000000000000000000000000000000000000000000000029d96629e000000000266715b9300000000000000000000000000000000000000000000025e954b932ae4de32500000000038a72e55c00000000000000000000000000000000000000000000000000000000000000058d2d495e39335e52500000000000000000000000000000000000035650b95e38b59d52500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032629d55e0000000000000000003954dc3660000000000000000000000000002a559c74e00000000031476e29e0000000000000000002d3ba458d0000000004de50cb4e0000000000000000000000000000000000000000000000000000002dd94c5960000000002ae4dc98d00000000000000000000000000034c6ee51600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051d50d2f629cb9570e0000000000000000000000000000000000000000000000000000002dc9953560000000002dd52e31639295c35e00000000000000000000000000000000000000000000000000000000000000025e9567150000000000000000000000000000000000000000000000000000002ee3135660000000000000000000000000000000000004cc7a554e00000000000000000038d6d552651c353b8e00000000051531e2ee0000000000000000000000000000000000000000000000000000000000000000000000000000000003952a479d2d651db8c00000000000000000031c74d5960000000000000000000000000000000000000000000000000000000000000004cd51eb8c0000000000000000002ee2d495631555c78e000000000000000000000000000000000000000000000000000000316713b4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314b8b55e00000000054c31e55e0000000003157942ee00000000000000000054c4de94e58b74c56600000000000000000000000000000000000000000000058c54b76639275cb8c00000000000000000000000000000000000035550c79e00000000031376658d0000000000000000002ee4d432e39331e95500000000000000000034d4e671600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b59c95500000000075231d98e00000000071294bb8e00000000035531e4e634d59471e0000000003544e674e00000000031d50d79600000000058d4cb9a539272e31d25e72e55498d29372e3262d3b5678d2947660000000003952dc9562d675494e26651eb534dd32e2a600000000029499eb4b39d2a44ee35d2a479632e4ca72e4dd94c2b60000000000000000000000000002dc96e29600000000000000000000000000000000000000000000034c59c75671394d2b600000000055470d2f651e29cb4e00000000000000000035372654e98b29d52e74a55c98e000000000000000000000000000352b9c2e600000000078c2d4b560000000004cd59c98d25599e95300000000038c71555e35c5542f60000000000000000002dd56458e38a76559c58d6ca96600000000000000000035654b726000000000b8a29c95e2d694b5a530b96e59394d29399e39e29396554b98b56638a95671d00000000050d4e674e00000000039d29572658a94b7a500000000039372535698a4dd32e00000000000000000000000000000000000000000000054b72558e00000000000000000039332579500000000000000000000000000098c293b5e0000000000000000003527a570e50d51e35e75431337600000000058b31e56500000000098a54b72e2d598b99500000000000000000000000000026675571600000000000000000058a72574e32e29475e2e551578e70b94d59638c59395d50d79332e4e5313b8e3154e678d00000000039279c94d95231d2f658a75c94e31399d35671530b5ae00000000074c313b96000000000b8a4cb96631655c2ee32e2d352e0000000000000000005932e594e29d99531e94b54b53638b56479550b72e58d4de3252ae00000000074d4d433600000000058b7252ae31552e2de2e65152ee00000000000000000058b71536630d59c79526e51e51d00000000055370d98e00000000058d29e72558c2e555e4dc36654e98a4dcb4e00000000029e51eb4c39394c4ee55c35333600000000075294b3362e570d59600000000078d29c52e38a993b5c94a55c2f625695e75426e6d599400000000000000000054c70d59e0000000000000000000000000000000000004d598b32e00000000034a99d59c7533252b6000000000000000000000000000000000000b8b293966312b9c78d00000000078a51d3662dd32e59400000000058b52535e3529662de35372e3160000000000000000000000000003942e559d00000000054b72e2a600000000039374c5a500000000000000000031598a75e50b95d58e00000000099230b76e2ae58b72531631d59d30d51eb9300000000000000000035d50c4f60000000002dd98a9562d396e98a4dd31694e00000000039435399d00000000000000000000000000038a95e4e50000000002d695336674b5642b634d59399c00000000054d4de3264cc95e54e00000000029e59c94d0000000000000000000000000000000000004dc94d58e2dc52eb8a95330b57600000000000000000000000000000000000000000000000000000029c99d58d0000000002ee50b52e2e654b56630d99355e00000000029579e94c3934e5b8c94a31d59e34b95671600000000074b32559600000000000000000039629c95d00000000055331e94e00000000031e50bb5626e59471d38b715b9400000000000000000078c50a76e00000000079330c56e0000000002d552e78c2e531e5563a529376600000000029d52e98b25cba5593000000000313b9c2ae00000000039298b95d58d3137662d499578d00000000000000000000000000000000000055d2a42f62de5642ae95528b73600000000000000000000000000000000000000000000000000000000000000000000000000000000078d2939a500000000079231d32e0000000000000000002a655d2e60000000002a66d598d4cd79494e4d396e30e54d4dc98e31d31675600000000070a95e2ae29d95670e29599e31d00000000032e29c4ee7932a4b4e2e62e55563964cb9652d59952e6294b9d78c0000000000000000003953137a50000000000000000000000000000000000002a670d59d00000000000000000000000000000000000000000000094d4ca73600000000000000000035272e98b00000000000000000000000000039535372600000000035e29d52600000000036e29372678a55c32e00000000074a94b5a630d59e51d00000000029cba529e00000000054d58b72658c313b9d3937543664cd98b5a54cb9a558d30b99d5955933252ee51394d78e00000000074d29c99600000000000000000034b72e59451398bb4e00000000038c55571e00000000051d31d2b678c31356e00000000071529cb8e29e94c59d3944dcb8d3164dd98d38c6d599500000000039370d99535474c59e2ae313b9c0000000002cc99e55574c5152f600000000000000000034c59d51e0000000000000000002dc98d5955942dcb4e50d31e59d31e4d4b4e4e631336e32e29399d00000000000000000078c29d5660000000003942e575630d79475600000000000000000000000000058b5642ee2d655c98d38d51399d00000000000000000054b59c94e25d99d59426e59c4e500000000000000000000000000000000000039470d4eeb8a29d72600000000000000000094a4dd98e55394c2f6392725b8b00000000029d72e58c0000000004dc32e58d00000000000000000000000000098a50bb5e51e30b56e39c54a72e31e54b52e00000000000000000035299c74e2ae50b99d94d2d35360000000000000000002dcb8c55600000000000000000000000000000000000050c6ee54e35578a72600000000058c6d532e00000000059370d32e25d99599300000000000000000000000000000000000000000000000000000000000000035398b95651d30d59e00000000071550b37600000000031299db8b00000000025e76559431675332e26e4de9540000000000000000000000000000000000003926ee94c00000000000000000000000000000000000050c793b4e00000000078a31d5a50000000002ae6d532658b32559d0000000000000000000000000000000000002ae70a95e70d50bb962dc56e50e54a95e2e634d7935260000000002a674c55e35531671e29e715b8c39470bb5600000000000000000055530b7a655332578e00000000000000000051c74d2b694a75333600000000078a714b4e35276678c0000000000000000004cd99336600000000000000000000000000052e28b72e38c55d4e60000000002e6313b9535279d98c31d55c2b60000000000000000004ee29c32e00000000059370cb4e00000000035431e75639276531e29e95435e34d51e51e55c2e52b675529c33629e98b56525d96659329e7652a639c35352e38d4dc99500000000000000000000000000051372e34e3944e535e0000000004d531e98d39374c95626e59395c54b56478e29e72558d50b96e29e4dd32558e31d31d59600000000054b94c59e31651d35e4dd50d98e29d98d59c00000000000000000000000000050d4de98d0000000000000000003952d672500000000038b51eb5400000000000000000000000000000000000000000000025e993b5400000000034c79395600000000000000000000000000025c9ae55300000000029595e78c0000000000000000000000000002dc95654e54d50b99e0000000000000000004dc98ab4e36629395e00000000029c9ae29d58d29c99d00000000000000000026579d51600000000029c96e58b58c70ab5e38d4de52526659c75500000000000000000000000000050b95674e0000000000000000000000000002a64de94d00000000039629d72558d4dc32e0000000000000000000000000000000000003954cc95e00000000029695e2e598b29cb56000000000392b8b72570d4d4b8e59c2cc56e3554e62e600000000094d29c4f600000000000000000050a95e78d0000000002cd993b9400000000058b70d5a500000000000000000031575398e78b50cb5631c55578e000000000

def A14 : ℕ := 0x38a75672530b95d59600000000029e52535e0000000000000000000000000000000000000000000002d64e594e00000000000000000029e7252ae00000000000000000000000000000000000000000000000000000054b32559e00000000051331eb4e34c6d599631e29cb562dd5642b600000000000000000000000000034b56479600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029c99535e2d2b9c98d30c59d55e0000000000000000000000000000000000002a66d532e00000000000000000000000000000000000000000000038c55376600000000000000000000000000026671555e00000000000000000000000000000000000000000000074c31357600000000000000000000000000000000000000000000000000000054d29c99e00000000000000000039274c7a500000000000000000029d72558e0000000000000000000000000003137662ae0000000000000000000000000000000000000000000000000000000000000004d531e32e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c59395e25595e79400000000000000000000000000000000000034b72559671231db8e0000000000000000000000000000000000000000000002d598a76639232579d00000000000000000029e74c5660000000000000000002d6714b4e2cd7949560000000000000000000000000000000000000000000003926ee32500000000026e4dc9950000000000000000000000000000000000000000000000000000000000000000000000000000000002cd59e52500000000000000000000000000000000000000000000000000000054d50b73600000000000000000000000000030a99d59d0000000002a54de94e25e525b9300000000000000000038a59c95d0000000000000000000000000000000000000000000000000000002dc3665560000000002a531e55e00000000035272e31e0000000000000000000000000000000000000000000000000000000000000002ee2947660000000002dc32e5952dd50d9964cc953b8e35272674e00000000000000000000000000058b70ab6600000000029c99d2ae00000000000000000000000000000000000000000000050b72e2ae00000000000000000000000000000000000029694b7a53534e694e00000000000000000000000000000000000029c56e70e0000000000000000000000000004cb96558e00000000000000000030d59c4ee0000000000000000000000000002cd59c99500000000029c52eb8b00000000000000000000000000030d4de99538a51eb5c58b50cb5e0000000000000000002cd99356654b5642f600000000000000000054b70d5a600000000000000000000000000000000000000000000034d4dc99600000000000000000000000000000000000031299d35e2ae2d495e00000000000000000000000000000000000000000000030d4e675600000000029495e78d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd3255960000000002939a5b8b0000000000000000000000000000000000002a56d598e0000000000000000000000000004dc94d2b600000000000000000000000000000000000000000000031272eb8b35331e95600000000000000000030b9567562cb96e59400000000000000000000000000000000000000000000025d9567160000000000000000000000000000000000000000000002557a671500000000000000000000000000026e5937252d495e2ae00000000000000000000000000031c5552f630c6ee55600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025599d59c000000000265793956000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256993b5c35435399e0000000000000000000000000000000000004cd59c32e0000000000000000002ae4cb9a52d651d3660000000000000000000000000000000000002ae50b72e0000000000000000000000000002d555c98e25e59c95500000000000000000000000000000000000028d993b9c00000000025c96e59300000000000000000000000000000000000000000000059330c76e00000000000000000000000000000000000000000000029e31e56500000000000000000000000000000000000000000000000000000000000000000000000025499eb5300000000039278b96500000000000000000029476e78c000000000326293b5e00000000000000000000000000000000000000000000000000000029598b99d00000000000000000000000000000000000000000000000000000054b7252b60000000000000000000000000002d299db8c00000000030b72e59500000000000000000000000000000000000000000000058c29d76634c4de9560000000000000000000000000000000000000000000000000000000000000003564cb96630d59399d31575333631279d98d000000000000000000000000000000000000000000000000000000000000000000000000000000000254b9d79425e72559538d4d39a5294b9d2e635c35353600000000000000000000000000038d51372e0000000000000000000000000002ae31376600000000000000000000000000029d98b56600000000000000000000000000000000000000000000000000000029c96e29e0000000000000000000000000000000000000000000002ee2939a50000000000000000002a670ab5e00000000000000000034a95671e0000000000000000000000000000000000000000000000000000000000000000000000004dc32e2ae00000000000000000000000000000000000000000000050d4dcb8e00000000000000000029d56478e00000000034a95e4e658b70c56e0000000000000000000000000002dc94d59625d99551e31372e35600000000029c72e58d29d59c94e75231d33600000000000000000000000000000000000000000000000000000000000000039231e95d26659395d54d29e72600000000035370d9960000000000000000000000000000000000002a570d59e31296e2de0000000000000000000000000000000000000000000002d552e2e629d94c59e0000000000000000004cd51e36635332579638b55572651530b7ae29d72e2a600000000000000000000000000039370d52e4dc50db8e78b2a4b563934e536600000000000000000098a29cb5e2d579432e50d4de32e29e32559d00000000039235e7250000000002e629d56600000000025e51eb540000000002d54e698d2d452e78d38a59d72550b59cb4e2cc95e5563552a479e0000000000000000003527662e60000000002d598b52e39c29572e35d2a44f600000000029e5642ee0000000000000000002a654b7660000000000000000000000000000000000000000000003932e595631394d7964ca95e98d00000000094b29d53600000000000000000078c29476e0000000000000000000000000000000000000000000002e62d4b5628c99e55d00000000000000000000000000000000000000000000000000000030d59475e4dd3252b600000000000000000094d2937360000000000000000004dc316b4e0000000000000000000000000000000000003154e62ee29c95d58e0000000000000000000000000000000000000000000000000000000000000000000000000000000004cc794b4e00000000039270d99d4cb95694e00000000000000000000000000035629c95e00000000000000000058a31d7a500000000000000000050b98b56e50a95e2ee58d29c72e2d531e99500000000000000000098a4cb96e3933254ee00000000000000000025c99d5953553137a600000000000000000038a56479d38b5644ee00000000054c6d533638a715b9c0000000000000000000000000000000000000000000000000000000000000002dc55598e293ba478d00000000000000000038b59396500000000000000000030c793b5639371436e00000000054d4dc33600000000000000000000000000000000000000000000058a71cb4e00000000000000000000000000000000000000000000000000000000000000058c31376e0000000002cc993b955932e4b4e00000000050c6d5b8e29399eb4c0000000000000000000000000000000000002dd31695626559c75600000000058a6e594e00000000039275c36631550d79e4e53133760000000003944ccb5e0000000000000000002d4b8b56631d50d4f654d4cb9a631e29d52e71529c37654a94b7a60000000004dc354b8e38b52555e54c313b9e0000000002ae29e72594a54b73600000000000000000055c2cc57600000000031531e4ee0000000000000000004de2a4b4e00000000098a29d72e00000000000000000079230b96e4cc51eb8d2cc7a555600000000000000000000000000054b31e5660000000000000000002d655c32e00000000000000000000000000075330c57658c6ca96e39271cb8d00000000029d32e59c00000000000000000078a4e4b4e39272535e0000000003164dcb4e50c4deb4e32e29372e00000000000000000031c353b96000000000353714b8e94a4dd33634b59c95600000000000000000000000000031531675e31435e55e0000000000000000002d39a535635c54a7360000000002d631d5a500000000070d29e52e00000000026e6d552650d50bb9e4dd30d5a600000000026e4de5253552d672674d2939a630a95e7950000000002ae29c99d0000000000000000000000000000000000003926e5b8c2d476e2a629cb8c55e00000000000000000030d51e55e00000000000000000000000000000000000055370d3362d3ba42ae0000000004cb9a52ae00000000035374c5a629d98a95e00000000000000000026655d4e600000000034d4de5264d398cb4e00000000031d54b53638a9537a52ee29c52e00000000025676559c29579e32500000000000000000000000000058b313ba531650bb5e00000000000000000000000000026e51399d00000000035279c94e25695e4e531654b72e00000000098b29396e00000000000000000000000000051370db8e0000000002ae6ca96600000000035629d7260000000002cd51eb9425c995b9300000000000000000038a72559d2666d59950000000002e631356e3526ee98c31578a72e00000000050d58b72e4cb96e2a629675c94e31398bb5634d51399e74a55c3360000000003944dc36e00000000029396e98b29c98d59d2656ee5162cb9a55952d495578e313794b4e71294b3762e650a76e25e95455e0000000003542e559e25579e9543164dd32e313b8b52e2d396e31629672574e31474d59e2ae4dc32e00000000025d52e99325d72e59439435372e00000000000000000050b95d2b600000000025e59d5250000000003127a574e4cc99336e00000000000000000031531d59e29d52e31e70a55cb8e74d29c53600000000074a31d5a60000000004d394d98e5533252f600000000070d29cb962a6313b9d00000000026655571e26559d51e31555c2f62de50cb5658b2e556639370cb564dd50d3362664de95538c6d552e00000000000000000038a75c95658c2d4b5e00000000000000000029595e2e600000000000000000025672e55c0000000000000000003942dcb5625695671d25599e51d00000000034a72e59c00000000038d4dc52e29e71536600000000035335e5263933539a53934e4b8d38a72575600000000035298b95e50b94d59e78a50bb6634b59d52600000000000000000000000000029579c98d51394d2f60000000002dc98ab560000000003544dcb8e2d296e78c2dc52e35651d30b57651c35337600000000000000000035e29396600000000000000000000000000074c50a77634d5937260000000002d594b5a600000000025cb957164cd31e5a500000000070a94b5ae0000000000000000000000000000000000002e55152f60000000000000000000000000003932e55a535279d32678c293b66312b9c2ee2d49952ee00000000000000000000000000000000000000000000000000000095230b7760000000002a62e555e00000000029479e94d3154dd98e3554cc7a600000000000000000000000000000000000000000000031276678d35470d4f600000000000000000070d50b57629c95674e25e5647953926e694d4cd4e694e00000000025e715b9438b71556630d79352e000000000000000000000000000000000000000000000352b8b72600000000000000000000000000035394c4f629e70d5a52e5313b9600000000070d4d43764de30c56e35294c79e00000000000000000000000000000000000039274c95e

def A15 : ℕ := 0x31279cb4e25595e4e600000000000000000025656479d3926cd9a500000000000000000000000000028d79495e3922e57a500000000000000000000000000028c7a555e00000000000000000034d51373625499d59d0000000000000000000000000000000000002dd50d53638a6e55a500000000000000000000000000000000000000000000000000000038a71576600000000000000000000000000000000000050b31e56e0000000000000000002cd5947660000000002cd5939a500000000029c98b56e00000000031275d98e00000000000000000000000000000000000025675c9560000000004cc51e36e00000000058b2e456e00000000025d59d52629395e98d2a62d4b5e00000000000000000000000000000000000000000000030a95675e2e550a7760000000003127662ee00000000000000000000000000029d31e56600000000000000000000000000000000000000000000000000000000000000031629d72e0000000000000000003922de9650000000000000000000000000003934e436e3153137ae2cc99356e28d99376600000000000000000000000000000000000000000000000000000000000000028d51eb9c28c95e55e00000000000000000031374c5ae00000000000000000000000000028b99e56500000000000000000029578b9a500000000028d59e7250000000003164cb96e2ca99d5a54dc35437600000000029c59cb4e00000000038b51572e000000000254b9571e4cd50bba64d530b9ae0000000000000000000000000002d398cb562d650bb6600000000029598b72e0000000000000000000000000000000000000000000000000000000000000002d498a76e00000000025595671e30d4de52e0000000000000000002dc50db9600000000000000000000000000000000000000000000025d72559600000000029475e94e29d31695e0000000000000000000000000002e629476e0000000000000000000000000000000000000000000002654de9562567567253934ccb6629579c32e00000000000000000000000000000000000031294d79e3154cc7ae0000000002cc794b5600000000000000000000000000000000000000000000000000000030b59d52e0000000002d494b5ae00000000000000000000000000000000000000000000029c94d59e00000000031298bb5e00000000000000000000000000000000000000000000039271c36e00000000050c6d537600000000029671cb4e00000000034d4dc53600000000000000000031272e35e00000000000000000000000000000000000000000000000000000000000000026655376600000000000000000029631d7a500000000000000000000000000035235e7260000000003152d672e00000000000000000000000000035371437600000000025c72e5950000000000000000000000000000000000000000000002dc55533625672575625e52555e0000000002d276698d00000000000000000028d59c99d0000000000000000003532e55a600000000000000000000000000034a9537a60000000002cc953b9600000000038a6e595600000000000000000058a6e4b4e0000000003134e6b4e00000000025d5647960000000000000000000000000003534e4b8e0000000003533539a6314353b9e34b59396600000000000000000000000000000000000025479e95500000000000000000000000000070a31d5ae29d32559e00000000025c56e71600000000000000000000000000000000000025495e79525672559d00000000000000000000000000000000000054c3137760000000000000000000000000004dd30c5762e53135762a631376e00000000035370d53600000000034c6d55360000000000000000000000000000000000004cc9533760000000000000000002d54e632e00000000035435373628b9a559d0000000002d27a594e0000000000000000002dc316b5600000000000000000029e2e55660000000000000000000000000000000000002956e698d00000000000000000000000000000000000058b2d4b6631279d32e25c95675600000000000000000000000000025651eb5c00000000000000000031c35357600000000000000000000000000050d29e72e25d59c95634a59d72600000000000000000000000000000000000034d4d39a60000000003922e595e00000000034a59c95e30b59cb5600000000029c32e59d2d299d36639270cb5e29d5642f63126ee98d4cd4e4b8e00000000000000000030d513b9e00000000031629cb5e2d64e4b4e00000000000000000030d59372e00000000000000000030a95e4ee2569537a500000000000000000000000000000000000029476e2e62656d59962cc51eb9574c29477600000000000000000029d70d5a60000000000000000000000000000000000000000000002d435e56600000000030d4dcb9600000000030a72e59d00000000028b96e59c000000000253ba47950000000000000000000000000000000000002ca95e99500000000058b2a4b5e00000000025399eb542cc59d56600000000038b514b5e00000000039270d72e00000000070d2939ae00000000000000000000000000094b29397630c6d5b9600000000035271cb8e000000000294b8b7660000000000000000000000000004cb9652b62d455cb8e0000000003526e694e0000000003926e4b8d00000000000000000000000000000000000035270d99e0000000003154dd33600000000026559395e0000000000000000000000000000000000002d394d9960000000000000000000000000000000000000000000000000000000000000000000000004cb94d5a600000000025579e52500000000054d29c73600000000000000000000000000000000000029c36655e00000000025e7155660000000003533254f600000000029c98ab5e00000000029c95d2b600000000000000000029c52e35e0000000000000000000000000002d2b9c32e2cd51e56625396e99338a51d7a500000000031554b73600000000034b5644f600000000078a29cb6600000000026e4d39a530c593b5e0000000003932e4b5600000000025572e59c0000000002d296e2e600000000000000000029531e99d00000000000000000000000000050a94b7ae0000000000000000000000000000000000004cc51db8e00000000029594b7a600000000029495e2ee0000000000000000000000000002ae29c72e2cd4e69560000000004dc50d37600000000031d29d53600000000000000000000000000094a4cb97635231e95e0000000004d3326b4e00000000000000000000000000025e5644ee00000000000000000029d50d99e00000000038a71cb5600000000000000000000000000000000000000000000000000000000000000000000000025579c99500000000031e29396e000000000000000000000000000293ba42ee35232579e00000000025c99555e0000000002a629d76600000000000000000000000000000000000031335e52e00000000025659d72500000000028c993b9d00000000000000000000000000025c52eb9334a56479e00000000051370d3760000000000000000000000000002a56d533600000000000000000054a31d7a600000000058b31396e0000000003526ee32600000000000000000000000000026e51372e31370db960000000004cb98c56e00000000031394d4f60000000000000000000000000000000000002d531e52e0000000002939a535e00000000029e313ba500000000075230b97600000000000000000030a95d59e00000000025659c95d00000000025476e79400000000000000000000000000000000000034a72559e0000000004cc4e6b4e00000000070d29c5760000000000000000000000000000000000002cb9655960000000004cb5a4b4e00000000000000000000000000000000000000000000000000000035274c7a60000000002d555c33600000000025599399d00000000000000000000000000000000000000000000000000000025e5557260000000002d452e2ee00000000000000000000000000029c72e2ae29c55d98e00000000035278b96600000000071231d37600000000000000000000000000094a29d73600000000000000000054b313ba60000000002a5313b9e00000000000000000000000000000000000000000000000000000055330c77600000000070a55c3760000000000000000002d531676600000000031331eb5600000000029e70c56e00000000025d52e51e0000000000000000002d474d5a600000000000000000000000000050d4cb9ae00000000050b94b5760000000000000000000000000002539a5b932cd59c52e0000000002966e594e00000000031c54a77600000000054c6ca9762d531d5a62a66ca96e39331476e00000000029e50cb5e00000000029396e31e000000000312b8b72e2d550d7a600000000050b70d5ae0000000003544dc3760000000004ca95e32e0000000000000000000000000000000000004dc30d5ae00000000050d50b7760000000002d49552f60000000002666d552e0000000000000000002cb95695600000000054b70c5760000000002de2a4b56000000000254b9d4e60000000000000000002dc354b960000000003926e5366000000000256715b9c0000000002d272eb8c00000000029d7252b600000000000000000050d29cb9e0000000004d394d3360000000002e6293b6600000000026e4dc52e34a75672600000000050d4dc37600000000025e59396500000000029e70ab6600000000000000000030c4deb5600000000025c95d59600000000035c295736000000000

def A16 : ℕ := 0x28b96559e4cb94c57625579c52e2cc51db9600000000000000000000000000000000000000000000000000000028a99d7a52cc4e6b5600000000000000000000000000000000000000000000000000000000000000025395e99500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c55d9960000000000000000002656d553628c59d76600000000000000000000000000000000000000000000029e2a4b5e00000000000000000000000000025559c95e00000000000000000000000000000000000000000000028d4e695e00000000000000000000000000000000000028c99376e0000000000000000000000000002d298bb6600000000000000000025475e956000000000000000000000000000000000000000000000000000000000000000000000000252ba479d00000000000000000000000000025c59cb56000000000000000000000000000000000000000000000000000000253ba44ee00000000000000000000000000028b7a556629398cb5e0000000000000000000000000000000000000000000000000000000000000000000000002556e699500000000030b55d53600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c52e55e2d3326b560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003126ee32e2cb5a4b563126e6b4e00000000000000000000000000029e2d4b6600000000030d4dc57600000000000000000025551e99d2ca72e5a529c70d5ae0000000002566e595625399d5a525671cb5600000000000000000030a59cb5e00000000000000000000000000000000000000000000000000000000000000000000000000000000025495675e0000000000000000000000000000000000002ca95e52e0000000000000000000000000000000000002dc35457625e51572e00000000000000000000000000000000000000000000000000000000000000028d51e76629c354b9e00000000025556479e00000000000000000000000000000000000000000000000000000000000000029d50d7360000000000000000000000000000000000000000000002cd513ba60000000000000000002d431d5ae00000000000000000025599372e00000000025396e51e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d450d7ae25e514b5e00000000050b31d57600000000025d5939662d27a4b4e4cd29cba62d53139ae00000000000000000031278b96e4cd50b9763534e437625299eb5c0000000002539a555e00000000029531d7a62e529477631275d33600000000025d5644f625572559e00000000029c316b5e28b993ba500000000000000000029e2e456e31270db9e25476e4e62d272e36600000000025472e59d00000000000000000000000000000000000000000000000000000028a95e99d30c6d557625456e71e34b5157364ca94b9ae31d293976000000000253b957262557567262dc54a9760000000002559537a600000000000000000000000000000000000025495e4ee0000000003132e55ae0000000000000000002cc95357600000000025651d7a53522e57a600000000029474d7a62cc59476e00000000000000000030d51377600000000000000000025d51599e54b2e457630b59396e00000000000000000000000000050c6cab7625671576600000000000000000028b95695e00000000000000000000000000000000000038a6e4b5600000000000000000071230bb760000000000000000002dc50d5760000000002d294d7a62956e632e2d4353ba650b313bae30a75672e2566e55a529c31e56e30a9537ae0000000004cc51d37629395e32e35271c37600000000029d313ba600000000028b95e56628c794b5e2ca95d5a600000000000000000000000000025495d59e28c953b9e0000000002a56ca9764cd4e437600000000029e31396e00000000000000000050d29c77629531e72e000000000000000000254b937660000000000000000000000000000000000000000000002952de9a52d54cc9ae0000000000000000003522de96629c55d33630d4d39ae31370d57600000000025559d72600000000000000000000000000029d70c57600000000029c50db9e00000000031235e72e2a53137760000000000000000000000000000000000003154cb9760000000002557939a52d455c3760000000000000000000000000002d394d53600000000000000000054b3139762cc51e56e00000000000000000000000000029c94b57631231eb5e25c59d52e3926e436e34a51d7a629494b7ae31274c7ae00000000000000000031c2957763526e4b8e00000000031529d7360000000000000000002ca9567660000000004cb32656e0000000003926ccb660000000000000000002cc593b6630a59d72e0000000002d431676e0000000002d494a7760000000002d629cb663133539ae35270d7360000000002966e4b4e2d276632e2cd4e4b9600000000000000000029435e7663922e4b5e00000000050a31d7ae34a6e55a629394d99e31435377600000000028c51eb9d3526cd9a628d59c72e3533147764cc50bbae000000000000000000000000000

def A17 : ℕ := 0x2cc513bae0000000000000000000000000000000000000000000000000000002d270dba629c50d7760000000002cd51397625395d5a60000000000000000000000000000000000000000000002d231eb6600000000000000000000000000000000000000000000000000000000000000025356e7260000000000000000002566e4b5600000000000000000000000000000000000025475672e00000000000000000000000000028b51eba5293326b5e3126cd9ae0000000000000000002554de9a525c55d53600000000000000000000000000000000000000000000000000000025c59396e00000000000000000000000000000000000000000000028a72e7a529c31d57600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025372e5a50000000002556e652e00000000025299d7a50000000000000000000000000000000000003526e437625c515b9e00000000000000000000000000000000000000000000000000000000000000028b794b6600000000000000000025295e99d0000000002556e55a600000000000000000000000000000000000025395676600000000000000000029c313bae25455d99e00000000000000000000000000000000000000000000000000000000000000028a95d7a629d31397600000000000000000000000000028b953ba629c35477600000000029394b9ae30b55397600000000025395e52e28a75e9a50000000000000000000000000000000000002549537ae25459d72e000000000253994b5e3122de96e28c51db9e0000000004ca31d9ae00000000000000000028b5a4b5e00000000050b313b7600000000000000000029c54b9762d435397625551d7a600000000028c4e6b5e00000000000000000030a55d73600000000000000000000000000000000000031274b97625459cb5e25455e76600000000000000000000000000000000000028d4e4b9e2cc55477629d2e457625551e72e00000000028b99396e00000000000000000028a95e72e00000000030b5157760000000002956cc9ae00000000000000000000000000000000000028c9537764cb314bae2cc51d5764cc29cbae4cb3255760000000004cd29c97628b7a456e2547557a60000000002ca59cb6600000000000000000030a6e55ae0000000002dc2959762d274c9ae2d431577600000000000000000000000000025d51573600000000029431d7ae00000000000000000000000000000000000031270d7760000000004cc50bb762cd4e45760000000002ca9539ae3122e57ae30a51d7ae25399572e00000000028c51e76e29394d73625395599e000000000000000000000000000000000000

def A18 : ℕ := 0x25295d7a625352e72e28d4e47760000000000000000000000000002d22e59ae00000000000000000028b9539762cb51597625275e9a500000000025272e7a500000000000000000029c29d9760000000002539539ae253526b5e0000000000000000002556d49ae0000000000000000002539557360000000002cc513b7628c51d77600000000000000000025359cb6600000000028b7645760000000000000000004cc29cb7625451d7ae25455d73625c5157762d270d97629c313b760000000000000000000000000004cb314b7600000000000000000000000000000000000000000000000000000028b51dba60000000002546e55ae00000000000000000000000000000000000000000000000000000025355d9a60000000003122dd97600000000025c55397600000000000000000000000000000000000029331d9ae00000000000000000000000000025295e72e00000000000000000000000000000000000028b51e96e00000000028b4e6b660000000000000000000000000000000000000000000000000000002ca51d9ae000000000

def A19 : ℕ := 0x25351d9ae00000000000000000028b51d976000000000000000000

/-- The tables `(A, m1, m2)`: table `i` has `m1 + m2 + 2` slots. Beyond the last one, tables are empty. -/
def tabs : List (ℕ × ℕ × ℕ) :=
  [(A0, 1, 2),
    (A1, 6, 10),
    (A2, 19, 21),
    (A3, 45, 46),
    (A4, 88, 91),
    (A5, 157, 158),
    (A6, 257, 259),
    (A7, 538, 562),
    (A8, 486, 487),
    (A9, 564, 565),
    (A10, 621, 624),
    (A11, 659, 660),
    (A12, 672, 673),
    (A13, 646, 648),
    (A14, 534, 536),
    (A15, 386, 390),
    (A16, 226, 228),
    (A17, 110, 112),
    (A18, 44, 46),
    (A19, 2, 3)]

def T (i : ℕ) : ℕ × ℕ × ℕ := tabs.getD i (0, 0, 0)

set_option maxRecDepth 100000 in
theorem c0 : chkLayer A0 A1 6 10 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : chkLayer A1 A2 19 21 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : chkLayer A2 A3 45 46 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : chkLayer A3 A4 88 91 93 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : chkLayer A4 A5 157 158 181 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : chkLayer A5 A6 257 259 317 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : chkLayer A6 A7 538 562 518 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : chkLayer A7 A8 486 487 1102 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : chkLayer A8 A9 564 565 975 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : chkLayer A9 A10 621 624 1131 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : chkLayer A10 A11 659 660 1247 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : chkLayer A11 A12 672 673 1321 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : chkLayer A12 A13 646 648 1347 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : chkLayer A13 A14 534 536 1296 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : chkLayer A14 A15 386 390 1072 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : chkLayer A15 A16 226 228 778 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : chkLayer A16 A17 110 112 456 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : chkLayer A17 A18 44 46 224 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : chkLayer A18 A19 2 3 92 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : chkLayer A19 0 0 0 7 = true := by decide +kernel

/-- Every position in table `i` has all its filtered moves in table `i + 1`. -/
lemma step_ok : ∀ i k, k < (T i).2.1 + (T i).2.2 + 2 →
    chkX (T (i + 1)).1 (T (i + 1)).2.1 (T (i + 1)).2.2 (slot (T i).1 k) = true := by
  intro i k hk
  by_cases hi : i < 20
  · interval_cases i
    · exact chkLayer_sound _ _ _ _ _ c0 k hk
    · exact chkLayer_sound _ _ _ _ _ c1 k hk
    · exact chkLayer_sound _ _ _ _ _ c2 k hk
    · exact chkLayer_sound _ _ _ _ _ c3 k hk
    · exact chkLayer_sound _ _ _ _ _ c4 k hk
    · exact chkLayer_sound _ _ _ _ _ c5 k hk
    · exact chkLayer_sound _ _ _ _ _ c6 k hk
    · exact chkLayer_sound _ _ _ _ _ c7 k hk
    · exact chkLayer_sound _ _ _ _ _ c8 k hk
    · exact chkLayer_sound _ _ _ _ _ c9 k hk
    · exact chkLayer_sound _ _ _ _ _ c10 k hk
    · exact chkLayer_sound _ _ _ _ _ c11 k hk
    · exact chkLayer_sound _ _ _ _ _ c12 k hk
    · exact chkLayer_sound _ _ _ _ _ c13 k hk
    · exact chkLayer_sound _ _ _ _ _ c14 k hk
    · exact chkLayer_sound _ _ _ _ _ c15 k hk
    · exact chkLayer_sound _ _ _ _ _ c16 k hk
    · exact chkLayer_sound _ _ _ _ _ c17 k hk
    · exact chkLayer_sound _ _ _ _ _ c18 k hk
    · exact chkLayer_sound _ _ _ _ _ c19 k hk
  · have hT : T i = (0, 0, 0) := List.getD_eq_default _ _ (by simp [tabs]; omega)
    rw [hT]
    show chkX _ _ _ (slot 0 k) = true
    rw [slot_zero]
    exact chkX_zero _ _ _


/-! ### Correctness of the search -/

/-- The position `p` is stored in table `i`. -/
def Inv (i : ℕ) (p : Position) : Prop :=
  ∃ k, k < (T i).2.1 + (T i).2.2 + 2 ∧ toPos (digs (slot (T i).1 k)) = p

lemma inv_step {i : ℕ} {p q : Position} (hi : Inv i p) (hm : IsMove p q)
    (ht : sumSgn q + (R q : ℤ) + 6 ≤ sumSgn p + (R p : ℤ)) : Inv (i + 1) q := by
  obtain ⟨k, hk, hp⟩ := hi
  obtain ⟨pre, post, x, y, z, w, hxy, hp', hq'⟩ := hm
  subst hp' hq'
  have hf := filter_of_tight pre post x y z w hxy ht
  have hc := step_ok i k hk
  rw [chkX_eq] at hc
  obtain ⟨s', hs', hlen, hwf, hpr⟩ := chkR_complete _ _ _ post x y z w hxy pre
    (digs (slot (T i).1 k)) 0 0 hc (digs_wf _) (by simp [digs]) hp (by simpa using hf)
  obtain ⟨k', hk', hsl⟩ := probe_sound hpr
  refine ⟨k', hk', ?_⟩
  rw [hsl, digs_encR s' (by rw [hlen]; rfl) hwf]
  exact hs'

lemma toPos_digs_zero_ne : toPos (digs 0) ≠ goal 6 := by
  intro h
  have h0 : toPos (digs 0) = toPos [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := rfl
  rw [h0, goal_eq] at h
  simp only [toPos, goalL, List.map_cons, List.cons.injEq, pile] at h
  rcases pair_eq h.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

lemma no22_aux : ∀ (k : ℕ) (p g : Position), ReachIn k p g → g = goal 6 →
    ∀ i, i + k = 22 → Inv i p → (72 : ℤ) ≤ sumSgn p + (R p : ℤ) + 6 * (i : ℤ) → False := by
  intro k p g h
  induction h with
  | refl p =>
    intro hg i hi hinv _
    subst hg
    have h22 : i = 22 := by omega
    subst h22
    obtain ⟨k, _, hp⟩ := hinv
    have hT : T 22 = (0, 0, 0) := rfl
    rw [hT] at hp
    simp only [slot_zero] at hp
    exact toPos_digs_zero_ne hp
  | @step k' p' q' g' hm hr ih =>
    intro hg i hi hinv hfwd
    subst hg
    have hb := back _ _ _ hr rfl
    have hl := lipR hm
    have hik : (i : ℤ) + ((k' : ℤ) + 1) = 22 := by exact_mod_cast hi
    refine ih rfl (i + 1) (by omega) (inv_step hinv hm (by linarith)) ?_
    push_cast
    linarith

lemma inv0 : Inv 0 (start 6) := ⟨1, by decide, rfl⟩

/-- No solution with exactly 22 moves. -/
theorem no22 : ¬ ReachIn 22 (start 6) (goal 6) := fun h =>
  no22_aux 22 _ _ h rfl 0 (by norm_num) inv0 (by rw [sumSgn_start, R_start]; norm_num)


/-! ### An explicit solution with 23 moves -/

lemma pr {a b x z : ℕ} (h : (a = x ∧ b = z) ∨ (a = z ∧ b = x)) :
    ({a, b} : Multiset ℕ) = {x, z} := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Multiset.pair_comm _ _

lemma mv (pre post : Position) (a b c d a' b' c' d' x y z w : ℕ) (hxy : x ≠ y)
    (hA : (a = x ∧ b = z) ∨ (a = z ∧ b = x)) (hB : (c = y ∧ d = w) ∨ (c = w ∧ d = y))
    (hA' : (a' = y ∧ b' = z) ∨ (a' = z ∧ b' = y)) (hB' : (c' = x ∧ d' = w) ∨ (c' = w ∧ d' = x)) :
    IsMove (pre ++ ({a, b} : Multiset ℕ) :: ({c, d} : Multiset ℕ) :: post)
      (pre ++ ({a', b'} : Multiset ℕ) :: ({c', d'} : Multiset ℕ) :: post) :=
  ⟨pre, post, x, y, z, w, hxy, by rw [pr hA, pr hB], by rw [pr hA', pr hB']⟩

lemma r23 : ReachIn 0 ([{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] := ReachIn.refl _

lemma r22 : ReachIn 1 ([{1, 1}, {2, 2}, {3, 3}, {4, 5}, {4, 5}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{1, 1}, {2, 2}, {3, 3}] [{6, 6}] 4 5 4 5 4 4 5 5 5 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) r23

lemma r21 : ReachIn 2 ([{1, 1}, {2, 2}, {3, 5}, {3, 4}, {4, 5}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{1, 1}, {2, 2}] [{4, 5}, {6, 6}] 3 5 3 4 3 3 4 5 5 3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) r22

lemma r20 : ReachIn 3 ([{1, 2}, {1, 2}, {3, 5}, {3, 4}, {4, 5}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [] [{3, 5}, {3, 4}, {4, 5}, {6, 6}] 1 2 1 2 1 1 2 2 2 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)) r21

lemma r19 : ReachIn 4 ([{1, 2}, {2, 5}, {1, 3}, {3, 4}, {4, 5}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{1, 2}] [{3, 4}, {4, 5}, {6, 6}] 2 5 1 3 1 2 3 5 5 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r20

lemma r18 : ReachIn 5 ([{1, 2}, {2, 5}, {3, 4}, {1, 3}, {4, 5}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{1, 2}, {2, 5}] [{4, 5}, {6, 6}] 3 4 1 3 1 3 3 4 4 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r19

lemma r17 : ReachIn 6 ([{1, 2}, {2, 5}, {3, 4}, {3, 5}, {1, 4}, {6, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{1, 2}, {2, 5}, {3, 4}] [{6, 6}] 3 5 1 4 1 3 4 5 5 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) r18

lemma r16 : ReachIn 7 ([{1, 2}, {2, 5}, {3, 4}, {3, 5}, {4, 6}, {1, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{1, 2}, {2, 5}, {3, 4}, {3, 5}] [] 4 6 1 6 1 4 6 6 6 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)) r17

lemma r15 : ReachIn 8 ([{2, 5}, {1, 2}, {3, 4}, {3, 5}, {4, 6}, {1, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [] [{3, 4}, {3, 5}, {4, 6}, {1, 6}] 2 5 1 2 1 2 2 5 5 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)) r16

lemma r14 : ReachIn 9 ([{2, 5}, {2, 4}, {1, 3}, {3, 5}, {4, 6}, {1, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}] [{3, 5}, {4, 6}, {1, 6}] 2 4 1 3 1 2 3 4 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r15

lemma r13 : ReachIn 10 ([{2, 5}, {2, 4}, {3, 5}, {1, 3}, {4, 6}, {1, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}, {2, 4}] [{4, 6}, {1, 6}] 3 5 1 3 1 3 3 5 5 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r14

lemma r12 : ReachIn 11 ([{2, 5}, {2, 4}, {3, 5}, {3, 6}, {1, 4}, {1, 6}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}, {2, 4}, {3, 5}] [{1, 6}] 3 6 1 4 1 3 4 6 6 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) r13

lemma r11 : ReachIn 12 ([{2, 5}, {2, 4}, {3, 5}, {3, 6}, {4, 6}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}, {2, 4}, {3, 5}, {3, 6}] [] 4 6 1 1 1 4 1 6 6 1 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)) r12

lemma r10 : ReachIn 13 ([{2, 5}, {4, 5}, {2, 3}, {3, 6}, {4, 6}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}] [{3, 6}, {4, 6}, {1, 1}] 4 5 2 3 2 4 3 5 5 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r11

lemma r9 : ReachIn 14 ([{2, 5}, {4, 5}, {3, 6}, {2, 3}, {4, 6}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}, {4, 5}] [{4, 6}, {1, 1}] 3 6 2 3 2 3 3 6 6 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r10

lemma r8 : ReachIn 15 ([{2, 5}, {4, 5}, {3, 6}, {3, 6}, {2, 4}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{2, 5}, {4, 5}, {3, 6}] [{1, 1}] 3 6 2 4 2 3 4 6 6 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) r9

lemma r7 : ReachIn 16 ([{5, 5}, {2, 4}, {3, 6}, {3, 6}, {2, 4}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [] [{3, 6}, {3, 6}, {2, 4}, {1, 1}] 5 5 2 4 2 5 4 5 5 2 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)) r8

lemma r6 : ReachIn 17 ([{5, 5}, {4, 6}, {2, 3}, {3, 6}, {2, 4}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{5, 5}] [{3, 6}, {2, 4}, {1, 1}] 4 6 2 3 2 4 3 6 6 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r7

lemma r5 : ReachIn 18 ([{5, 5}, {4, 6}, {3, 6}, {2, 3}, {2, 4}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{5, 5}, {4, 6}] [{2, 4}, {1, 1}] 3 6 2 3 2 3 3 6 6 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r6

lemma r4 : ReachIn 19 ([{5, 5}, {4, 6}, {3, 6}, {3, 4}, {2, 2}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{5, 5}, {4, 6}, {3, 6}] [{1, 1}] 3 4 2 2 2 3 2 4 4 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)) r5

lemma r3 : ReachIn 20 ([{5, 5}, {4, 6}, {4, 6}, {3, 3}, {2, 2}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{5, 5}, {4, 6}] [{2, 2}, {1, 1}] 4 6 3 3 3 6 3 4 4 3 6 3 (by decide) (by decide) (by decide) (by decide) (by decide)) r4

lemma r2 : ReachIn 21 ([{5, 5}, {6, 6}, {4, 4}, {3, 3}, {2, 2}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [{5, 5}] [{3, 3}, {2, 2}, {1, 1}] 6 6 4 4 4 6 4 6 6 4 6 4 (by decide) (by decide) (by decide) (by decide) (by decide)) r3

lemma r1 : ReachIn 22 ([{5, 6}, {5, 6}, {4, 4}, {3, 3}, {2, 2}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [] [{4, 4}, {3, 3}, {2, 2}, {1, 1}] 5 6 5 6 5 5 6 6 6 5 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)) r2

lemma r0 : ReachIn 23 ([{6, 6}, {5, 5}, {4, 4}, {3, 3}, {2, 2}, {1, 1}] : Position) [{1, 1}, {2, 2}, {3, 3}, {4, 4}, {5, 5}, {6, 6}] :=
  ReachIn.step (mv [] [{4, 4}, {3, 3}, {2, 2}, {1, 1}] 6 6 5 5 5 6 5 6 6 5 6 5 (by decide) (by decide) (by decide) (by decide) (by decide)) r1

theorem path : ReachIn 23 (start 6) (goal 6) := r0

end ASix
end Strehler2026

theorem solution : Strehler2026.a 6 = 23 := by
  have hpath := Strehler2026.ASix.path
  have hmem : Strehler2026.ReachIn (Strehler2026.a 6) (Strehler2026.start 6)
      (Strehler2026.goal 6) :=
    Nat.sInf_mem (s := {k | Strehler2026.ReachIn k (Strehler2026.start 6) (Strehler2026.goal 6)})
      ⟨23, hpath⟩
  have hle : Strehler2026.a 6 ≤ 23 := Nat.sInf_le hpath
  have h22 := Strehler2026.lower_bound 6 _ (by norm_num) hmem
  have hne : Strehler2026.a 6 ≠ 22 := fun h => Strehler2026.ASix.no22 (h ▸ hmem)
  omega
