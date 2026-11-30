-- Prove2me | solution 1 for SortingCounterexamples.Optimal.LB.nlogn_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:52:56.923055+00:00
-- url     : https://prove2.me/submissions/4a0693f4-b592-40b3-b9ca-f27153c79fbe

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol
import Theorems.hex_bb.hex_98.Thm_SortingCounterexamples_Optimal_LB_bit_game
import Theorems.hex_c0.hex_b3.Thm_SortingCounterexamples_Optimal_LB_queries_measurable


namespace SortingCounterexamples.Optimal.F8

def bitAt {D : ℕ} (H : ℕ) (b : Fin D → Bool) (r g q : ℕ) : Bool :=
  if h : H * (r - 1) + (g * 2 ^ (r - 1) + q) % H < D then b ⟨_, h⟩ else false

def pos {D : ℕ} (H : ℕ) (b : Fin D → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, i => 2 * pos H b r i +
      (if bitAt H b (r + 1) (i / 2 ^ (r + 1)) (pos H b r i) = decide ((i / 2 ^ r) % 2 = 1)
        then 0 else 1)

def item {D : ℕ} (H : ℕ) (b : Fin D → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, g, _ => g
  | r + 1, g, p =>
      item H b r (2 * g + (if bitAt H b (r + 1) g (p / 2) = decide (p % 2 = 1) then 0 else 1)) (p / 2)

variable {D : ℕ} (H : ℕ) (b : Fin D → Bool)

lemma item_div (r : ℕ) : ∀ g p, item H b r g p / 2 ^ r = g := by
  induction r with
  | zero => intro g p; simp [item]
  | succ r ih =>
    intro g p
    simp only [item]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih]
    split_ifs <;> omega

lemma pos_lt (r : ℕ) : ∀ i, pos H b r i < 2 ^ r := by
  induction r with
  | zero => intro i; simp [pos]
  | succ r ih =>
    intro i
    have := ih i
    simp only [pos, pow_succ]
    split_ifs <;> omega

lemma pos_item (r : ℕ) : ∀ g p, p < 2 ^ r → pos H b r (item H b r g p) = p := by
  induction r with
  | zero => intro g p hp; simp at hp; simp [pos, hp]
  | succ r ih =>
    intro g p hp
    simp only [item]
    set c := (if bitAt H b (r + 1) g (p / 2) = decide (p % 2 = 1) then 0 else 1) with hc
    have hc1 : c ≤ 1 := by rw [hc]; split_ifs <;> omega
    have hp2 : p / 2 < 2 ^ r := by rw [pow_succ] at hp; omega
    have hdiv := item_div H b r (2 * g + c) (p / 2)
    simp only [pos]
    rw [ih _ _ hp2]
    have h1 : item H b r (2 * g + c) (p / 2) / 2 ^ (r + 1) = g := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv]; omega
    have h2 : item H b r (2 * g + c) (p / 2) / 2 ^ r % 2 = c := by rw [hdiv]; omega
    rw [h1, h2]
    have hpm := Nat.div_add_mod p 2
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;>
    · rw [hc]
      cases hb : bitAt H b (r + 1) g (p / 2) <;> simp [h] <;> omega

lemma pos_inj (r : ℕ) : ∀ i j, i / 2 ^ r = j / 2 ^ r → pos H b r i = pos H b r j → i = j := by
  induction r with
  | zero => intro i j h _; simpa using h
  | succ r ih =>
    intro i j hg hp
    simp only [pos] at hp
    have hi : i / 2 ^ r = 2 * (i / 2 ^ (r + 1)) + i / 2 ^ r % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hj : j / 2 ^ r = 2 * (j / 2 ^ (r + 1)) + j / 2 ^ r % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hpe : pos H b r i = pos H b r j := by split_ifs at hp <;> omega
    rw [hpe, hg] at hp
    apply ih i j _ hpe
    have : i / 2 ^ r % 2 = j / 2 ^ r % 2 := by
      generalize bitAt H b (r + 1) (j / 2 ^ (r + 1)) (pos H b r j) = β at hp
      rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ r) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ r) with h2 | h2 <;>
      rw [h1, h2] at hp ⊢ <;> cases β <;> simp at hp ⊢
    omega

lemma pos_mono (r : ℕ) (i j : ℕ) (h : pos H b r i < pos H b r j) :
    ∀ r', r ≤ r' → pos H b r' i < pos H b r' j := by
  intro r' hr
  induction r', hr using Nat.le_induction with
  | base => exact h
  | succ r' _ ih =>
    simp only [pos]
    split_ifs <;> omega

lemma bitAt_congr {b' : Fin D → Bool} (hH : 0 < H) (r g q : ℕ) (hr : 1 ≤ r) (R : ℕ) (hrR : r ≤ R)
    (hb : ∀ k : Fin D, k.val < H * R → b k = b' k) : bitAt H b r g q = bitAt H b' r g q := by
  unfold bitAt
  split_ifs with h
  · apply hb
    have := Nat.mod_lt (g * 2 ^ (r - 1) + q) hH
    have : H * (r - 1) + H ≤ H * R := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    simp only; omega
  · rfl

lemma pos_congr {b' : Fin D → Bool} (hH : 0 < H) (R : ℕ)
    (hb : ∀ k : Fin D, k.val < H * R → b k = b' k) :
    ∀ r, r ≤ R → ∀ i, pos H b r i = pos H b' r i := by
  intro r
  induction r with
  | zero => intro _ i; rfl
  | succ r ih =>
    intro hr i
    simp only [pos]
    rw [ih (by omega) i, bitAt_congr H b hH (r + 1) _ _ (by omega) R hr hb]

lemma item_congr {b' : Fin D → Bool} (hH : 0 < H) (R : ℕ)
    (hb : ∀ k : Fin D, k.val < H * R → b k = b' k) :
    ∀ r, r ≤ R → ∀ g p, item H b r g p = item H b' r g p := by
  intro r
  induction r with
  | zero => intro _ g p; rfl
  | succ r ih =>
    intro hr g p
    simp only [item]
    rw [ih (by omega), bitAt_congr H b hH (r + 1) _ _ (by omega) R hr hb]

end SortingCounterexamples.Optimal.F8


open SortingCounterexamples.Optimal

namespace SortingCounterexamples.Optimal.F8

abbrev HH (m : ℕ) : ℕ := 2 ^ (m - 1)
abbrev DD (m : ℕ) : ℕ := m * 2 ^ (m - 1)

def nodeR (m s : ℕ) : ℕ := s / HH m
def nodeG (m s : ℕ) : ℕ := (s % HH m) / 2 ^ (nodeR m s)
def nodeQ (m s : ℕ) : ℕ := (s % HH m) % 2 ^ (nodeR m s)

def nodeX (m : ℕ) (b : Fin (DD m) → Bool) (s : ℕ) : ℕ :=
  item (HH m) b (nodeR m s) (2 * nodeG m s) (nodeQ m s)
def nodeY (m : ℕ) (b : Fin (DD m) → Bool) (s : ℕ) : ℕ :=
  item (HH m) b (nodeR m s) (2 * nodeG m s + 1) (nodeQ m s)

lemma node_facts {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (hs : s < DD m) :
    nodeR m s < m ∧ nodeG m s < 2 ^ (m - 1 - nodeR m s) ∧ nodeQ m s < 2 ^ (nodeR m s) ∧
    HH m * nodeR m s + (nodeG m s * 2 ^ (nodeR m s) + nodeQ m s) % HH m = s ∧
    HH m * nodeR m s ≤ s := by
  have hH : 0 < HH m := by positivity
  have hr : nodeR m s < m := by
    unfold nodeR; rw [Nat.div_lt_iff_lt_mul hH]; simpa [DD] using hs
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · unfold nodeG
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have : m - 1 - nodeR m s + nodeR m s = m - 1 := by omega
    rw [this]; exact Nat.mod_lt _ hH
  · unfold nodeQ; exact Nat.mod_lt _ (by positivity)
  · unfold nodeG nodeQ
    rw [Nat.div_add_mod', Nat.mod_eq_of_lt (Nat.mod_lt _ hH)]
    unfold nodeR; exact Nat.div_add_mod s _
  · unfold nodeR; exact Nat.mul_div_le s _

lemma bitAt_node {m : ℕ} (hm : 1 ≤ m) (b : Fin (DD m) → Bool) (s : Fin (DD m)) :
    bitAt (HH m) b (nodeR m s + 1) (nodeG m s) (nodeQ m s) = b s := by
  obtain ⟨-, -, -, h4, -⟩ := node_facts hm s s.2
  unfold bitAt
  simp only [Nat.add_sub_cancel]
  rw [dif_pos (by rw [h4]; exact s.2)]
  congr 1; ext; simp [h4]

lemma nodeX_lt {m : ℕ} (hm : 1 ≤ m) (b : Fin (DD m) → Bool) (s : ℕ) (hs : s < DD m) :
    nodeX m b s < 2 ^ m ∧ nodeY m b s < 2 ^ m := by
  obtain ⟨h1, h2, -, -, -⟩ := node_facts hm s hs
  have hx := item_div (HH m) b (nodeR m s) (2 * nodeG m s) (nodeQ m s)
  have hy := item_div (HH m) b (nodeR m s) (2 * nodeG m s + 1) (nodeQ m s)
  have hpow : 2 ^ m = 2 ^ (m - 1 - nodeR m s) * 2 * 2 ^ nodeR m s := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hp : 0 < 2 ^ nodeR m s := by positivity
  constructor
  · unfold nodeX
    have := Nat.lt_mul_of_div_lt (a := item (HH m) b (nodeR m s) (2 * nodeG m s) (nodeQ m s))
      (c := 2 ^ nodeR m s) (b := 2 * nodeG m s + 1) (by omega)
    calc _ < (2 * nodeG m s + 1) * 2 ^ nodeR m s := by simpa [Nat.mul_comm] using this
      _ ≤ 2 ^ (m - 1 - nodeR m s) * 2 * 2 ^ nodeR m s := Nat.mul_le_mul_right _ (by omega)
      _ = _ := hpow.symm
  · unfold nodeY
    have := Nat.lt_mul_of_div_lt (a := item (HH m) b (nodeR m s) (2 * nodeG m s + 1) (nodeQ m s))
      (c := 2 ^ nodeR m s) (b := 2 * nodeG m s + 2) (by omega)
    calc _ < (2 * nodeG m s + 2) * 2 ^ nodeR m s := by simpa [Nat.mul_comm] using this
      _ ≤ 2 ^ (m - 1 - nodeR m s) * 2 * 2 ^ nodeR m s := Nat.mul_le_mul_right _ (by omega)
      _ = _ := hpow.symm

lemma node_pos {m : ℕ} (hm : 1 ≤ m) (b : Fin (DD m) → Bool) (s : Fin (DD m)) :
    pos (HH m) b m (nodeY m b s) < pos (HH m) b m (nodeX m b s) ↔ b s = true := by
  obtain ⟨h1, -, h3, -, -⟩ := node_facts hm s s.2
  set r := nodeR m s
  have hx := item_div (HH m) b r (2 * nodeG m s) (nodeQ m s)
  have hy := item_div (HH m) b r (2 * nodeG m s + 1) (nodeQ m s)
  have px := pos_item (HH m) b r (2 * nodeG m s) (nodeQ m s) h3
  have py := pos_item (HH m) b r (2 * nodeG m s + 1) (nodeQ m s) h3
  have hbit := bitAt_node hm b s
  have ex : pos (HH m) b (r + 1) (nodeX m b s) = 2 * nodeQ m s + (if b s = true then 1 else 0) := by
    unfold nodeX; simp only [pos]
    rw [px]
    have e1 : item (HH m) b r (2 * nodeG m s) (nodeQ m s) / 2 ^ (r + 1) = nodeG m s := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hx]; omega
    have e2 : item (HH m) b r (2 * nodeG m s) (nodeQ m s) / 2 ^ r % 2 = 0 := by rw [hx]; omega
    rw [e1, e2, hbit]; cases b s <;> simp
  have ey : pos (HH m) b (r + 1) (nodeY m b s) = 2 * nodeQ m s + (if b s = true then 0 else 1) := by
    unfold nodeY; simp only [pos]
    rw [py]
    have e1 : item (HH m) b r (2 * nodeG m s + 1) (nodeQ m s) / 2 ^ (r + 1) = nodeG m s := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hy]; omega
    have e2 : item (HH m) b r (2 * nodeG m s + 1) (nodeQ m s) / 2 ^ r % 2 = 1 := by rw [hy]; omega
    rw [e1, e2, hbit]; cases b s <;> simp
  constructor
  · intro h
    by_contra hb
    have : pos (HH m) b (r + 1) (nodeX m b s) < pos (HH m) b (r + 1) (nodeY m b s) := by
      rw [ex, ey]; simp [hb]
    have := pos_mono (HH m) b (r + 1) _ _ this m (by omega)
    omega
  · intro hb
    have : pos (HH m) b (r + 1) (nodeY m b s) < pos (HH m) b (r + 1) (nodeX m b s) := by
      rw [ex, ey]; simp [hb]
    exact pos_mono (HH m) b (r + 1) _ _ this m (by omega)

lemma nodeXY_ne {m : ℕ} (hm : 1 ≤ m) (b : Fin (DD m) → Bool) (s : ℕ) :
    nodeX m b s ≠ nodeY m b s := by
  intro h
  have hx := item_div (HH m) b (nodeR m s) (2 * nodeG m s) (nodeQ m s)
  have hy := item_div (HH m) b (nodeR m s) (2 * nodeG m s + 1) (nodeQ m s)
  unfold nodeX at h; unfold nodeY at h
  rw [h] at hx; omega

lemma nodeXY_congr {m : ℕ} (hm : 1 ≤ m) (b b' : Fin (DD m) → Bool) (s : Fin (DD m))
    (hb : ∀ i : Fin (DD m), i < s → b i = b' i) :
    nodeX m b s = nodeX m b' s ∧ nodeY m b s = nodeY m b' s := by
  obtain ⟨-, -, -, -, h5⟩ := node_facts hm s s.2
  have hb' : ∀ k : Fin (DD m), k.val < HH m * nodeR m s → b k = b' k :=
    fun k hk => hb k (by rw [Fin.lt_def]; omega)
  have := item_congr (HH m) b (by positivity) (nodeR m s) hb' (nodeR m s) le_rfl
  exact ⟨this _ _, this _ _⟩

end SortingCounterexamples.Optimal.F8


open SortingCounterexamples.Optimal

namespace SortingCounterexamples.Optimal.F8

def toFin (n : ℕ) (hn : 2 ≤ n) (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt _ (by omega)⟩

lemma toFin_val {n : ℕ} (hn : 2 ≤ n) {x : ℕ} (hx : x < n) : (toFin n hn x).val = x := by
  simp [toFin, Nat.mod_eq_of_lt hx]

def key (n m : ℕ) (b : Fin (DD m) → Bool) (i : Fin n) : ℕ :=
  if i.val < 2 ^ m then pos (HH m) b m i.val else i.val

def tgt (n m : ℕ) (b : Fin (DD m) → Bool) : Ranking n := Tuple.sort (key n m b)

def gfun (n m : ℕ) (hn : 2 ≤ n) (π : Ranking n) (s : Fin (DD m)) (b : Fin (DD m) → Bool) : Bool :=
  decide (π.Before (toFin n hn (nodeY m b s)) (toFin n hn (nodeX m b s)))

def pairAt (n m : ℕ) (hn : 2 ≤ n) (b : Fin (DD m) → Bool) (s : Fin (DD m)) : ItemPair n :=
  if h : toFin n hn (nodeX m b s) ≠ toFin n hn (nodeY m b s) then
    ⟨{toFin n hn (nodeX m b s), toFin n hn (nodeY m b s)}, Finset.card_pair h⟩
  else ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, Finset.card_pair (Fin.ne_of_val_ne (by norm_num))⟩

def badSet (n m : ℕ) (hn : 2 ≤ n) (π : Ranking n) (b : Fin (DD m) → Bool) : Finset (Fin (DD m)) :=
  Finset.univ.filter fun s => b s ≠ gfun n m hn π s b

def orc (n m : ℕ) (hn : 2 ≤ n) (b : Fin (DD m) → Bool) : Oracle n := fun _ π =>
  if h : (badSet n m hn π b).Nonempty then some (pairAt n m hn b ((badSet n m hn π b).min' h))
  else none

variable {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hN : 2 ^ m ≤ n)
include hn hm hN

lemma key_inj (b : Fin (DD m) → Bool) : Function.Injective (key n m b) := by
  intro i j h
  unfold key at h
  have pl := pos_lt (HH m) b m
  apply Fin.ext
  split_ifs at h with hi hj hj
  · apply pos_inj (HH m) b m _ _ _ h
    rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
  · have := pl i.val; omega
  · have := pl j.val; omega
  · exact h

lemma before_iff (b : Fin (DD m) → Bool) (i j : Fin n) :
    (tgt n m b).Before i j ↔ key n m b i < key n m b j := by
  unfold Ranking.Before tgt
  have hmono := Tuple.monotone_sort (key n m b)
  have hinj := key_inj hn hm hN b
  constructor
  · intro h
    have h1 := hmono h.le
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
    rcases h1.lt_or_eq with h2 | h2
    · exact h2
    · exact absurd (hinj h2) (fun e => (ne_of_lt h) (by rw [e]))
  · intro h
    by_contra h'
    have h1 := hmono (not_lt.mp h')
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
    omega

lemma key_node (b : Fin (DD m) → Bool) (s : Fin (DD m)) :
    key n m b (toFin n hn (nodeX m b s)) = pos (HH m) b m (nodeX m b s) ∧
    key n m b (toFin n hn (nodeY m b s)) = pos (HH m) b m (nodeY m b s) := by
  obtain ⟨hx, hy⟩ := nodeX_lt hm b s s.2
  unfold key
  rw [toFin_val hn (by omega), toFin_val hn (by omega)]
  simp [hx, hy]

lemma gfun_tgt (b : Fin (DD m) → Bool) (s : Fin (DD m)) :
    gfun n m hn (tgt n m b) s b = b s := by
  have hiff : (tgt n m b).Before (toFin n hn (nodeY m b s)) (toFin n hn (nodeX m b s)) ↔ b s = true := by
    rw [before_iff hn hm hN, (key_node hn hm hN b s).1, (key_node hn hm hN b s).2, node_pos hm b s]
  unfold gfun
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hiff

lemma gfun_congr (π : Ranking n) (s : Fin (DD m)) (b b' : Fin (DD m) → Bool)
    (hb : ∀ i, i < s → b i = b' i) : gfun n m hn π s b = gfun n m hn π s b' := by
  obtain ⟨e1, e2⟩ := nodeXY_congr hm b b' s hb
  simp only [gfun, e1, e2]

lemma pairAt_congr (s : Fin (DD m)) (b b' : Fin (DD m) → Bool)
    (hb : ∀ i, i < s → b i = b' i) : pairAt n m hn b s = pairAt n m hn b' s := by
  obtain ⟨e1, e2⟩ := nodeXY_congr hm b b' s hb
  simp only [pairAt, e1, e2]

lemma toFin_ne (b : Fin (DD m) → Bool) (s : Fin (DD m)) :
    toFin n hn (nodeX m b s) ≠ toFin n hn (nodeY m b s) := by
  intro h
  have := congrArg Fin.val h
  obtain ⟨hx, hy⟩ := nodeX_lt hm b s s.2
  rw [toFin_val hn (by omega), toFin_val hn (by omega)] at this
  exact nodeXY_ne hm b s this

lemma orc_none (b : Fin (DD m) → Bool) (h : Transcript n) (π : Ranking n) :
    orc n m hn b h π = none → ∀ s, b s = gfun n m hn π s b := by
  intro ho s
  unfold orc at ho
  split_ifs at ho with h1
  by_contra hs
  exact h1 ⟨s, by simp [badSet, hs]⟩

lemma min'_eq_of (F : Finset (Fin (DD m))) (hF : F.Nonempty) (s : Fin (DD m)) (hs : s ∈ F)
    (hlt : ∀ t, t < s → t ∉ F) : F.min' hF = s := by
  apply le_antisymm (F.min'_le s hs)
  by_contra h
  exact hlt _ (lt_of_not_ge h) (F.min'_mem hF)

lemma orc_eq (b : Fin (DD m) → Bool) (h : Transcript n) (π : Ranking n) (s : Fin (DD m))
    (hs : s ∈ badSet n m hn π b) (hl : ∀ t, t < s → t ∉ badSet n m hn π b) :
    orc n m hn b h π = some (pairAt n m hn b s) := by
  have hne : (badSet n m hn π b).Nonempty := ⟨s, hs⟩
  unfold orc
  rw [dif_pos hne, min'_eq_of hn hm hN _ hne s hs hl]

lemma orc_loc (b b' : Fin (DD m) → Bool) (h : Transcript n) (π : Ranking n) (s : Fin (DD m))
    (hs : b s ≠ gfun n m hn π s b) (hlt : ∀ i, i < s → b i = gfun n m hn π i b)
    (hb : ∀ i, i ≤ s → b' i = b i) : orc n m hn b' h π = orc n m hn b h π := by
  have hb2 : ∀ i, i < s → b i = b' i := fun i hi => (hb i hi.le).symm
  have hsb : s ∈ badSet n m hn π b := by simp [badSet, hs]
  have hsb' : s ∈ badSet n m hn π b' := by
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hb s le_rfl, ← gfun_congr hn hm hN π s b b' hb2]; exact hs
  have hl : ∀ t, t < s → t ∉ badSet n m hn π b := by
    intro t ht; simp [badSet, hlt t ht]
  have hl' : ∀ t, t < s → t ∉ badSet n m hn π b' := by
    intro t ht
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rw [hb t ht.le, ← gfun_congr hn hm hN π t b b' (fun i hi => hb2 i (lt_trans hi ht))]
    exact hlt t ht
  rw [orc_eq hn hm hN b' h π s hsb' hl', orc_eq hn hm hN b h π s hsb hl,
    pairAt_congr hn hm hN s b' b (fun i hi => (hb2 i hi).symm)]

omit hm hN in
lemma truthful_pair (π σ : Ranking n) (x y : Fin n) (hne : x ≠ y)
    (hs : decide (σ.Before y x) ≠ decide (π.Before y x)) :
    Truthful π σ ⟨{x, y}, Finset.card_pair hne⟩ := by
  have tot : ∀ ρ : Ranking n, ρ.Before y x ∨ ρ.Before x y := by
    intro ρ
    unfold Ranking.Before
    rcases lt_trichotomy (ρ.symm y) (ρ.symm x) with h | h | h
    · exact Or.inl h
    · exact absurd (ρ.symm.injective h).symm hne
    · exact Or.inr h
  simp only [Truthful, Finset.mem_insert, Finset.mem_singleton]
  by_cases hπ : π.Before y x
  · have hσ : ¬ σ.Before y x := by
      intro hσ; simp [hπ, hσ] at hs
    exact ⟨y, Or.inr rfl, x, Or.inl rfl, hπ, (tot _).resolve_left hσ⟩
  · have hσ : σ.Before y x := by
      by_contra hσ; simp [hπ, hσ] at hs
    exact ⟨x, Or.inl rfl, y, Or.inr rfl, (tot _).resolve_left hπ, hσ⟩

lemma pairAt_truthful (b : Fin (DD m) → Bool) (π : Ranking n) (s : Fin (DD m))
    (hs : b s ≠ gfun n m hn π s b) : Truthful π (tgt n m b) (pairAt n m hn b s) := by
  have hne := toFin_ne hn hm hN b s
  have hg := gfun_tgt hn hm hN b s
  unfold pairAt
  rw [dif_pos hne]
  unfold gfun at hs hg
  exact truthful_pair hn _ _ _ _ hne (by rw [hg]; exact hs)

lemma orc_truthful (b : Fin (DD m) → Bool) (h : Transcript n) (π : Ranking n) (p : ItemPair n)
    (ho : orc n m hn b h π = some p) : Truthful π (tgt n m b) p := by
  unfold orc at ho
  split_ifs at ho with h1
  rw [← Option.some.inj ho]
  exact pairAt_truthful hn hm hN b π _ (Finset.mem_filter.mp ((badSet n m hn π b).min'_mem h1)).2

lemma orc_admissible (b : Fin (DD m) → Bool) : Admissible (orc n m hn b) (tgt n m b) 0 := by
  intro L
  have key : ∀ t (h : Transcript n), run L (orc n m hn b) t = some h →
      ∀ e ∈ h, Truthful e.1 (tgt n m b) e.2 := by
    intro t
    induction t with
    | zero => intro h hh; simp [run] at hh; subst hh; simp
    | succ t ih =>
      intro h hh
      simp only [run] at hh
      cases hr : run L (orc n m hn b) t with
      | none => rw [hr] at hh; simp at hh
      | some h0 =>
        rw [hr] at hh
        simp only [Option.bind_some] at hh
        cases ho : orc n m hn b h0 (L h0) with
        | none => rw [ho] at hh; simp at hh
        | some p =>
          rw [ho] at hh
          simp only [Option.map_some, Option.some.injEq] at hh
          subst hh
          intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | he
          · exact ih h0 hr e he
          · subst he; exact orc_truthful hn hm hN b h0 (L h0) p ho
  intro t h hh
  unfold lieCount
  simp only [Nat.le_zero, List.countP_eq_zero]
  intro e he
  simpa using key t h hh e he

end SortingCounterexamples.Optimal.F8


open MeasureTheory
open scoped ENNReal
open SortingCounterexamples.Optimal SortingCounterexamples.Optimal.F8

lemma F8_real_bound (n m : ℕ) (hm : 1 ≤ m) (hlt : n < 2 ^ (m + 1)) (hn : 2 ≤ n) :
    (n : ℝ) * Real.log n / 16 * 2 ≤ ((m * 2 ^ (m - 1) : ℕ) : ℝ) := by
  have hlog : Real.log n ≤ (m + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
  have hl2 := Real.log_two_lt_d9
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnR : (n : ℝ) ≤ 2 * 2 * 2 ^ (m - 1) := by
    have : ((2 : ℝ) ^ (m + 1)) = 2 * 2 * 2 ^ (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
    rw [← this]; exact_mod_cast hlt.le
  have hQ : (0 : ℝ) < 2 ^ (m - 1) := by positivity
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := mul_le_mul hnR hlog hlogn (by positivity)
  push_cast at h1 ⊢
  have h2 : 2 * 2 * (2:ℝ) ^ (m - 1) * ((m + 1) * Real.log 2) ≤
      2 * 2 * (2:ℝ) ^ (m - 1) * ((m + 1) * 0.6931471808) := by
    gcongr
  nlinarith [mul_nonneg hQ.le (sub_nonneg.2 hmR)]

theorem solution : ∀ n : ℕ, 2 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (L : Ω → DetLearner n), IsRandomizedLearner L →
      ∃ (σ : Ranking n) (O : Oracle n), Admissible O σ 0 ∧
        ENNReal.ofReal (n * Real.log n / 16) ≤ ∫⁻ ω, ((queries (L ω) O : ℕ∞) : ℝ≥0∞) ∂μ := by
  intro n hn Ω _ μ _ L hL
  have hm : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hN : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  generalize Nat.log 2 n = m at hm hN hlt
  have meas : ∀ b : Fin (DD m) → Bool,
      Measurable (fun ω => ((queries (L ω) (orc n m hn b) : ℕ∞) : ℝ≥0∞)) :=
    fun b => LB.queries_measurable L hL (orc n m hn b)
  have game : ∀ ω, (2 ^ (DD m) * (DD m) : ℝ≥0∞) ≤
      2 * ∑ b, ((queries (L ω) (orc n m hn b) : ℕ∞) : ℝ≥0∞) := fun ω =>
    LB.bit_game (fun π s b => gfun n m hn π s b)
      (fun π s b b' hb => gfun_congr hn hm hN π s b b' hb) (orc n m hn)
      (fun b h π ho => orc_none hn hm hN b h π ho)
      (fun b b' h π s hs hl hb => orc_loc hn hm hN b b' h π s hs hl hb) (L ω)
  have hint : (2 ^ (DD m) * (DD m) : ℝ≥0∞) ≤
      2 * ∑ b, ∫⁻ ω, ((queries (L ω) (orc n m hn b) : ℕ∞) : ℝ≥0∞) ∂μ := by
    calc (2 ^ (DD m) * (DD m) : ℝ≥0∞) = ∫⁻ _ω, (2 ^ (DD m) * (DD m) : ℝ≥0∞) ∂μ := by
          simp [lintegral_const, measure_univ]
      _ ≤ ∫⁻ ω, 2 * ∑ b, ((queries (L ω) (orc n m hn b) : ℕ∞) : ℝ≥0∞) ∂μ := lintegral_mono game
      _ = _ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun b _ => meas b)),
            lintegral_finset_sum _ (fun b _ => meas b)]
  obtain ⟨b, hb⟩ : ∃ b : Fin (DD m) → Bool,
      ((DD m : ℕ) : ℝ≥0∞) ≤ 2 * ∫⁻ ω, ((queries (L ω) (orc n m hn b) : ℕ∞) : ℝ≥0∞) ∂μ := by
    by_contra hcon
    push Not at hcon
    have hlt2 := ENNReal.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun b _ => hcon b)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt2
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at hlt2
    exact absurd hint (not_le.mpr hlt2)
  refine ⟨tgt n m b, orc n m hn b, orc_admissible hn hm hN b, ?_⟩
  have hx : 0 ≤ (n : ℝ) * Real.log n / 16 := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have h1 : ENNReal.ofReal ((n : ℝ) * Real.log n / 16) * 2 ≤ ((DD m : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (F8_real_bound n m hm hlt hn)
  rw [mul_comm] at h1
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp (h1.trans hb)
