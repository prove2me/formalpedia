-- Prove2me | solution 1 for QuadraticPST.inverse_attained
-- status  : ACCEPTED   (prove)
-- author  : @frederico.cancado
-- created : 2026-12-19T02:06:19.002643+00:00
-- url     : https://prove2.me/submissions/6b51285c-651c-46e5-b799-f41e74c627e4

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecificLimits.Basic

-- Adapted for Lean 4.33.1 from github.com/frederico-cancado/quadraticPST (8f0e64b), Apache-2.0.
-- Frederico Cançado, Gabriel Coutinho and Thomás Jung Spier.

-- PST.Basic
section
/-! A denominator-cleared form of equation (2.4) of the quadratic manuscript.
A single positive integer weight is attached to each vertex. Only the
weights of the two distinguished vertices have to be equal. -/

namespace PST

variable {V : Type*} [Fintype V]

/-- A locally checkable Krawtchouk certificate at scale t. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (d t : ℕ) where
  rank : V → ℕ
  w : V → ℕ
  tpos : 0 < t
  pos : ∀ x, 0 < w x
  bound : ∀ x, rank x ≤ d
  left : ∀ x, rank x = 0 ↔ x = u
  right : ∀ x, rank x = d ↔ x = v
  ends : w u = w v
  step : ∀ x y, G.Adj x y → rank y + 1 = rank x ∨ rank x + 1 = rank y
  lower : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank y + 1 = rank x then w y else 0) = t * rank x * w x
  upper : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank x + 1 = rank y then w y else 0) = t * (d - rank x) * w x

end PST
end

-- PST.Budgets
section
/-!
# Row budgets for the quadratic construction

Integer version of the arithmetic in §§3.3–3.4. All inequalities have been
cleared of denominators, so e.g. “rich” at stage b means 8b ≤ βw.
Here M = 512² d and C = 8192. A pair request uses two tokens from one row.
-/

namespace PST.Budget
open Finset

/-- Lower-stage box count. First round up, then advance at most three steps
to the prescribed class modulo four. -/
def boxes (T L residue : Nat) : Nat :=
  let n := 8192 + (2*T + L - 1) / L
  n + (residue + 4 - n % 4) % 4

theorem boxes_spec {T L residue : Nat} (hL : 0 < L) :
    let n := boxes T L residue
    8192 ≤ n ∧ n % 4 = residue % 4 ∧ 8192 * L + 2*T ≤ n * L ∧
    n * L < 8196 * L + 2*T := by
  let q := (2*T + L - 1) / L
  let m := 8192 + q
  let a := (residue + 4 - m % 4) % 4
  have ha : a < 4 := by unfold a; omega
  have hq : 2*T ≤ q * L ∧ q * L < 2*T + L := by
    have h := Nat.div_add_mod' (2*T + L - 1) L
    have h' := Nat.mod_lt (2*T + L - 1) hL
    unfold q
    omega
  have hmul := Nat.mul_le_mul_right L (show a ≤ 3 by omega)
  change 8192 ≤ m+a ∧ (m+a) % 4 = residue % 4 ∧ 8192 * L + 2*T ≤ (m+a)*L ∧
    (m+a)*L < 8196*L + 2*T
  have hm : 8192 ≤ m := Nat.le_add_right _ _
  refine ⟨Nat.le_trans hm (Nat.le_add_right _ _), ?_, ?_, ?_⟩
  · unfold a; omega
  · unfold m; rw [Nat.add_mul, Nat.add_mul]; omega
  · unfold m; rw [Nat.add_mul, Nat.add_mul]; omega

/-- Compulsory weight T is less than 4 M L, by the dyadic geometric sum. -/
theorem boxes_lt {M T L residue : Nat} (hM : 8196 ≤ M) (hL : 0 < L)
    (hT : T < 4*M*L) : boxes T L residue < 9*M := by
  have h := (boxes_spec (T := T) (residue := residue) hL).2.2.2
  have h₁ := Nat.mul_le_mul_right L hM
  apply Nat.lt_of_mul_lt_mul_right (a := L)
  rw [Nat.mul_assoc] at hT ⊢
  omega

/-- Correcting the residue with y pairs below denomination u leaves the boxes
at most half full. -/
theorem half_full {T L residue y u : Nat} (hL : 0 < L) (hu : 8*u ≤ L) (hy : y < u) :
    2 * (T + 2*y) ≤ boxes T L residue * L := by
  have h := (boxes_spec (T := T) (residue := residue) hL).2.2.1
  omega

/-- If the total weight is at most half the available volume, a new item
of size at most a quarter of a box fits, provided the lightest box is used. -/
theorem fits_lightest {W L n light item : Nat} (hn : 0 < n)
    (hvol : 2*W ≤ n*L) (hlight : n*light ≤ W) (hitem : 4*item ≤ L) :
    light + item ≤ L := by
  have h : 2*light ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_left_comm]; omega
  omega

/-- Removing pairs with total coin value V % u leaves a multiple of 2u
in the compulsory-plus-selected material. Other contributions are encoded
in K multiples of 2u. -/
theorem residue_correction {V u T K : Nat} 
    (h : 2*u ∣ T + 2*V + 2*u*K) :
    2*u ∣ T + 2*(V % u) := by
  have h' : T + 2*V + 2*u*K = T + 2*(V % u) + 2*u*(V/u + K) := by
    rw [Nat.mul_add, Nat.mul_assoc]
    have hq := Nat.div_add_mod V u
    rw [Nat.mul_assoc] 
    omega
  rw [h', ← Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)] at h
  exact h

/-- Number of pairs assigned to row r by a consecutive cyclic run of P
requests starting at offset s among c rows. -/
def cyclic (c r s P : Nat) : Nat := (s + r + P) / c - (s + r) / c

theorem cyclic_add (c r s P Q : Nat) :
    cyclic c r s (P+Q) = cyclic c r s P + cyclic c r (s+P) Q := by
  have h₁ := Nat.div_le_div_right (show s+r ≤ s+r+P by omega) (c := c)
  have h₂ := Nat.div_le_div_right (show s+r+P ≤ s+r+P+Q by omega) (c := c)
  unfold cyclic
  rw [Nat.add_right_comm s P r, ← Nat.add_assoc]
  omega

/-- In c rows, no row gets more than k requests from a consecutive run
of length ≤ k c. -/
theorem cyclic_le {c P k : Nat} (r s : Nat) (hc : 0 < c) (h : P ≤ k*c) :
    cyclic c r s P ≤ k := by
  have h₁ := Nat.div_le_div_right (Nat.add_le_add_left h (s+r)) (c := c)
  rw [Nat.add_mul_div_right _ _ hc] at h₁
  unfold cyclic
  omega

/-- The per-entry bound, independent of the total row usage. -/
theorem entry_le_seven {c P forced : Nat} (r s : Nat) (hc : 0 < c)
    (hf : forced ≤ 1) (hP : P ≤ 3) :
    forced + 2 * cyclic c r s P ≤ 7 := by
  have h := cyclic_le (k := 3) (P := P) r s hc (by omega)
  omega

/-- The top row has at most one pair per box, regardless of how many
pairs it supplies over the whole stage. -/
theorem entry_le_three {M F c L P h forced : Nat} (r s : Nat) (hM : 0 < M)
    (hc : M ≤ c) (hF : 0 < F) (hh : 128*h ≤ M)
    (hL : 2*L ≤ h*F) (hP : P*(2*F) ≤ L) (hf : forced ≤ 1) :
    forced + 2 * cyclic c r s P ≤ 3 := by
  have hp : P ≤ c := by
    have h₁ := Nat.mul_le_mul_right F (show h ≤ c by omega)
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [Nat.mul_left_comm] at hP
    omega
  have h₂ := cyclic_le (k := 1) (P := P) r s (show 0 < c by omega) (by omega)
  omega

/-- Explicit cyclic allocation is lossless: summing its row counts gives
exactly P. This elementary auxiliary sum avoids requiring divisibility of P. -/
private theorem stair (c s : Nat) (hc : 0 < c) :
    (∑ r ∈ range c, (s+r) / c) = s := by
  have telescope : ∀ n a : Nat,
      (∑ r ∈ range n, (a+1+r)/c) + a / c =
        (∑ r ∈ range n, (a+r)/c) + (a+n) / c := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      rw [show a+1+n = a+(n+1) by omega]
      omega
  have init : ∀ n ≤ c, (∑ r ∈ range n, (0+r)/c) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega)]
      simp [Nat.div_eq_of_lt (show n < c by omega)]
  induction s with
  | zero => exact init c (Nat.le_refl c)
  | succ s ih =>
    have h := telescope c s
    rw [ih, Nat.add_div_right _ hc] at h
    omega

theorem cyclic_sum {c : Nat} (s P : Nat) (hc : 0 < c) :
    (∑ r ∈ range c, cyclic c r s P) = P := by
  have telescope : ∀ n : Nat,
      (∑ r ∈ range n, cyclic c r s P) +
      (∑ r ∈ range n, (s+r)/c) =
      (∑ r ∈ range n, (s+P+r)/c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h : cyclic c n s P + (s+n)/c = (s+P+n)/c := by
        rw [cyclic, Nat.add_right_comm s P n]
        exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.le_add_right _ _))
      omega
  have h := telescope c
  rw [stair c _ hc, stair c _ hc] at h
  omega

/-- For a non-maximum weight with b ≤ w the *total* stage usage, as
opposed to one entry, is at most M/128. -/
theorem early_usage {M c n P forced : Nat} (r s : Nat)
    (hM : 8196 ≤ M) (hc : 8192 ≤ c) (hn : n < 9*M) (hP : P ≤ 3*n)
    (hf : forced ≤ 1) :
    128 * (forced + 2 * cyclic c r s P) ≤ M := by
  let k := (3*n + 8191) / 8192
  have h₁ : P ≤ k*8192 := by unfold k; omega
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left k hc)
  have h₃ := cyclic_le r s (by omega) h₂
  unfold k at h₃
  omega

/-- For a maximum-weight row, use the total volume nL rather than the
number of boxes to bound the total pair count P of this denomination. -/
theorem top_usage {M c F L P h forced T residue : Nat} (r s : Nat)
    (hM : 0 < M) (hc : M ≤ c) (hF : 0 < F) (hh : 128*h ≤ M)
    (hL : 2*L ≤ h*F) (hpos : 0 < L)
    (hT : T < 32*M*F) (hP : P*(2*F) ≤ boxes T L residue * L) (hf : forced ≤ 1) :
    forced + 2 * cyclic c r s P < 100 := by
  have h₁ := (boxes_spec (T := T) (residue := residue) hpos).2.2.2
  have h₂ := Nat.mul_le_mul_right F hh
  have h₃ := Nat.mul_le_mul_right F hc
  rw [Nat.mul_assoc] at h₂ hT
  rw [Nat.mul_left_comm] at hP
  have hp : P ≤ 49*c := by
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [Nat.mul_assoc]
    omega
  have h₄ := cyclic_le r s (by omega) hp
  omega


/-- Charge for all stages strictly before j. -/
def spent (U : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => spent U j + U j * 2^j

/-- The dyadic geometric bound with denominators cleared. -/
theorem spent_bound {U : Nat → Nat} {a M j : Nat} (h : ∀ k < j, a * U k ≤ M) :
    a * spent U j ≤ M * 2^j := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    specialize ih (fun k hk => h k (by omega))
    have h' := Nat.mul_le_mul_right (2^j) (h j (by omega))
    rw [spent, Nat.mul_add, ← Nat.mul_assoc a (U j), Nat.pow_succ,
      ← Nat.mul_assoc]
    omega

/-- The per-stage usage bounds until b ≤ w imply that even *including*
the current request at least 7/8 of the initial budget remains. -/
theorem early_fits {U : Nat → Nat} {M β w j : Nat} (hb : 2^j ≤ w)
    (hβ : M ≤ 8*β) (h : ∀ k ≤ j, 128 * U k ≤ M) :
    8 * spent U (j+1) ≤ β*w := by
  have h₁ := spent_bound (j := j+1) (fun k hk => h k (by omega))
  have h₂ := Nat.mul_le_mul_left M hb
  have h₃ := Nat.mul_le_mul_right w hβ
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc] at h₃
  omega

/-- A maximum-weight row can meet the whole current request, using only
the previous stages' bound. The statement includes the last stage. -/
theorem top_available {U : Nat → Nat} {β F j P : Nat}
    (h : ∀ k < j, U k < 100) (hβ : 256 * 2^j ≤ β*F)
    (hP : P * 2^j + spent U j = β*F) :
    156 ≤ P := by
  have h₁ := spent_bound (U := U) (a := 1) (M := 100) (j := j)
    (fun k hk => show 1 * U k ≤ 100 from by have := h k hk; omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) (n := j))
  omega

/-- A row's late charges accumulate at most geometrically while it is
rich. No bound on spending after a row becomes poor is needed. -/
theorem late_charges {U : Nat → Nat} {M β w j : Nat}
    (hβ : M ≤ 8*β) (he : ∀ k < j, 2^k ≤ w → 128 * U k ≤ M)
    (hl : ∀ k < j, w < 2^k → 8 * 2^k ≤ β*w → U k ≤ 3)
    (hr : 8 * 2^j ≤ β*w) :
    8 * spent U j ≤ β*w + 24 * 2^j := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    by_cases hw : 2^j ≤ w
    · have h₁ := early_fits (U := U) hw hβ (fun k hk =>
        he k (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) hw))
      omega
    · rw [Nat.pow_succ] at hr ⊢
      have hr' : 8 * 2^j ≤ β*w := by omega
      specialize ih (fun k hk => he k (by omega)) (fun k hk => hl k (by omega)) hr'
      have h₁ := Nat.mul_le_mul_right (2^j) (hl j (by omega) (by omega) hr')
      rw [spent]
      omega

/-- §3.4 rich/poor dichotomy including the largest scale. The count P
is taken *before* any requests at j, and so are all the hypotheses on U. -/
theorem rich_poor {U : Nat → Nat} {M β w j P : Nat}
    (hβ : M ≤ 8*β) (he : ∀ k < j, 2^k ≤ w → 128 * U k ≤ M)
    (hl : ∀ k < j, w < 2^k → 8 * 2^k ≤ β*w → U k ≤ 3)
    (hP : P * 2^j + spent U j = β*w) :
    P * 2^j ≤ β*w ∧
    (8 * 2^j ≤ β*w → β*w ≤ 2 * (P * 2^j) ∧ 4 ≤ P) ∧
    (β*w < 8 * 2^j → P ≤ 7) := by
  have hpos := Nat.pow_pos (show 0 < 2 by decide) (n := j)
  refine ⟨by omega, ?_, ?_⟩
  · intro hr
    have h₁ := late_charges hβ he hl hr
    refine ⟨by omega, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hpos
    omega
  · intro hp
    have := Nat.lt_of_mul_lt_mul_right (show P * 2^j < 8 * 2^j by omega)
    omega

/-- One step of greedy residue selection at a rich denomination w:
one pair is available after setting aside the compulsory token. The new
target is strictly below w, exactly the next induction hypothesis. -/
theorem greedy_step {w P y : Nat} (hP : 4 ≤ P) (hy : y < 2*w) :
    let q := min (P / 2) (y / w)
    q ≤ 1 ∧ P % 2 + 2*q ≤ 3 ∧ P % 2 + 2*q ≤ P ∧ y - q*w < w := by
  have h' := (Nat.div_lt_iff_lt_mul (x := y) (by omega : 0 < w)).mpr hy
  have h₁ := Nat.div_add_mod' y w
  have h₂ := Nat.mod_lt y (by omega : 0 < w)
  dsimp only
  rw [Nat.min_eq_right (show y/w ≤ P/2 by omega)]
  omega

/-- An arbitrary number of available pairs from a poor row may be used.
The entire stage is then within both the token budget and entry cap. -/
theorem poor_step {P q : Nat} (hP : P ≤ 7) (hq : q ≤ P/2) :
    P % 2 + 2*q ≤ P ∧ P % 2 + 2*q ≤ 7 := by omega

/-- After parity and pairs are paid, the remaining budget passes exactly
to the next stage. -/
theorem carry {P q b : Nat} (hq : q ≤ P/2) :
    (P % 2 + 2*q) * b + (P/2-q) * (2*b) = P*b := by
  rw [← Nat.mul_assoc, ← Nat.add_mul, show P % 2 + 2*q + (P/2-q)*2 = P by omega]

/-! ## Pair requests and their allocation to rows -/

/-- The top digit is unrestricted. All lower digits are bits. -/
def digit (m a j : ℕ) : ℕ :=
  if j = m then a / 2^m else (a / 2^j) % 2

private theorem digits_telescoping (m a : ℕ) :
    (∑ j ∈ range m, (a / 2^j % 2) * 2^j) + (a/2^m)*2^m = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.div_add_mod' (a / 2^m) 2
    calc
      _ = (∑ j ∈ range m, (a / 2^j % 2) * 2^j) +
          (a / 2^m / 2 * 2 + a / 2^m % 2) * 2^m := by ring
      _ = a := by rw [h, ih]

theorem digit_expansion (m a : ℕ) :
    (∑ j ∈ range (m+1), digit m a j * 2^j) = a := by
  rw [sum_range_succ, show digit m a m = a / 2^m by simp [digit]]
  refine Eq.trans ?_ (digits_telescoping m a)
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [digit, if_neg (Nat.ne_of_lt (mem_range.mp hj))]

/-- Pair requests for residual R, where D = u * 2^m. -/
def pairs (u m R j : ℕ) := digit m (R / (2*u)) j

theorem pair_expansion {u R : ℕ} (m : ℕ) (hR : 2*u ∣ R) :
    (∑ j ∈ range (m+1), pairs u m R j * (2*(u*2^j))) = R := by
  calc
    _ = 2*u * (∑ j ∈ range (m+1), digit m (R / (2*u)) j * 2^j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by unfold pairs; ring
    _ = R := by rw [digit_expansion, Nat.mul_div_cancel' hR]

/-- If D is not the maximum weight F, maximality under D ≤ L/4
forces L < 8D. Thus each smaller weight is used at most three times
in a single residual expansion. -/
theorem pairs_le_three {u m R j : ℕ} (h : j = m → R < 8 * (u*2^j)) :
    pairs u m R j ≤ 3 := by
  unfold pairs digit
  split
  · rename_i hj
    subst j
    have h₁ := h rfl
    rw [Nat.div_div_eq_div_mul]
    have h₂ : R < 2*u*2^m*4 := by
      rw [show 2*u * 2^m * 4 = 8 * (u*2^m) by ring]
      exact h₁
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h₂)
  · omega

theorem pairs_volume (u m R j : ℕ) :
    pairs u m R j * (2 * (u*2^j)) ≤ R := by
  unfold pairs digit
  have aux : R / (2*u) / 2^j * (2 * (u*2^j)) ≤ R := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc 2 u]
    exact Nat.div_mul_le_self _ _
  split
  · rename_i h; subst j; exact aux
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) aux

/-- A request matrix for one denomination. The cyclic run continues from
one column to the next. -/
def assign {n : ℕ} (c : ℕ) (P : Fin n → ℕ) (r : Fin c) (i : Fin n) : ℕ :=
  cyclic c r.val (∑ k ∈ range i.val, if h : k < n then P ⟨k,h⟩ else 0) (P i)

theorem assign_col {c n : ℕ} (P : Fin n → ℕ) (hc : 0 < c) (i : Fin n) :
    (∑ r, assign c P r i) = P i := by
  unfold assign
  exact Eq.trans (Fin.sum_univ_eq_sum_range (fun r => cyclic c r _ (P i)) c)
    (cyclic_sum _ _ hc)

theorem assign_row {c n : ℕ} (P : Fin n → ℕ) (r : Fin c) :
    (∑ i, assign c P r i) = cyclic c r.val 0 (∑ i, P i) := by
  let f : ℕ → ℕ := fun k => if h : k < n then P ⟨k,h⟩ else 0
  have tel : ∀ m : ℕ, (∑ i ∈ range m, cyclic c r.val (∑ k ∈ range i, f k) (f i)) =
      cyclic c r.val 0 (∑ i ∈ range m, f i) := by
    intro m
    induction m with
    | zero => simp [cyclic]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ f, ih, cyclic_add, Nat.zero_add]
  have h := tel n
  rw [Finset.sum_range, Finset.sum_range f] at h
  simp only [f, dif_pos (Fin.isLt _)] at h
  exact h

section
variable {V : Type*} [Fintype V] {n : ℕ}

/-- Multiplicity of a weight in the incoming layer. -/
def mult (f : V → ℕ) (w : ℕ) := Fintype.card {v // f v = w}

/-- Extend a matrix for a denomination by zero to the full row set. -/
noncomputable def fromClass (f : V → ℕ) (w : ℕ) (P : Fin n → ℕ) (v : V)
    (i : Fin n) : ℕ :=
  if h : f v = w then assign (mult f w) P
      ((Fintype.equivFin {v // f v = w}) ⟨v,h⟩) i else 0

theorem fromClass_column {f : V → ℕ} {w : ℕ} (P : Fin n → ℕ)
    (hc : 0 < mult f w) (i : Fin n) :
    (∑ v, 2 * fromClass f w P v i * f v) = P i * (2*w) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => f v = w)]
  have hz : (∑ v : {v // ¬f v = w}, 2 * fromClass f w P v.val i * f v.val) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp only [fromClass, dif_neg v.property, Nat.mul_zero, Nat.zero_mul]
  rw [hz, Nat.add_zero]
  calc
    _ = (∑ v : {v // f v = w}, assign (mult f w) P
      ((Fintype.equivFin {v // f v = w}) v) i) * (2*w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [fromClass, dif_pos v.property, v.property]
      ring
    _ = P i * (2*w) := by
      rw [Equiv.sum_comp (Fintype.equivFin {v // f v = w})
        (fun r => assign (mult f w) P r i)]
      exact congrArg (fun x => x * (2*w)) (assign_col P hc i)

/-- Pair matrix (counts of pairs, not tokens) for all residual columns. -/
noncomputable def fill (f : V → ℕ) (u m : ℕ) (R : Fin n → ℕ) (v : V) (i : Fin n) : ℕ :=
  ∑ j ∈ range (m+1), fromClass f (u*2^j) (fun k => pairs u m (R k) j) v i

/-- Every column is filled to the exact residual capacity. -/
theorem fill_volume {f : V → ℕ} {u m : ℕ} {R : Fin n → ℕ}
    (hc : ∀ j ≤ m, 0 < mult f (u*2^j)) (hR : ∀ i, 2*u ∣ R i) (i : Fin n) :
    (∑ v, 2 * fill f u m R v i * f v) = R i := by
  unfold fill
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← pair_expansion m (hR i)]
  exact Finset.sum_congr rfl (fun j hj =>
    fromClass_column (fun k => pairs u m (R k) j) (hc j (by simpa [Nat.lt_succ_iff] using hj)) i)

/-- Every row belongs to at most one active denomination. -/
theorem fill_row {f : V → ℕ} {u m : ℕ} (R : Fin n → ℕ) (v : V) (hu : 0 < u) :
    (∀ i, fill f u m R v i = 0) ∨
    ∃ (j : ℕ) (_ : j ≤ m) (r : Fin (mult f (f v))),
      f v = u*2^j ∧
      ∀ i, fill f u m R v i = assign (mult f (f v)) (fun k => pairs u m (R k) j) r i := by
  by_cases h : ∃ j ≤ m, f v = u*2^j
  · obtain ⟨j, hj, he⟩ := h
    refine Or.inr ⟨j, hj, (Fintype.equivFin {a // f a = f v}) ⟨v,rfl⟩, he, ?_⟩
    intro i
    unfold fill
    rw [Finset.sum_eq_single_of_mem j (by simpa [Nat.lt_succ_iff] using hj)]
    · rw [← he, fromClass, dif_pos rfl]
    · intro j' _ hne
      have h' : f v ≠ u*2^j' := by
        intro hq
        exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2)
          (Nat.eq_of_mul_eq_mul_left hu (hq.symm.trans he)))
      rw [fromClass, dif_neg h']
  · left
    intro i
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [fromClass, dif_neg (show f v ≠ u*2^j from fun he => h ⟨j, by simpa [Nat.lt_succ_iff] using hj, he⟩)]

/-- Data needed to complete the residual columns by binary expansion.
The bounds involving h have been combined as 256L ≤ MF. -/
structure FillSetup (f : V → ℕ) (u m F L M T res : ℕ) (R : Fin n → ℕ) : Prop where
  base : 0 < u
  max : u * 2^m ≤ F
  maximal : u * 2^m < F → L < 8*(u*2^m)
  size : n = boxes T L res
  cap : ∀ i, R i ≤ L
  dvd : ∀ i, 2*u ∣ R i
  low : ∀ j ≤ m, 8192 ≤ mult f (u*2^j)
  high : M ≤ mult f F
  large : 8196 ≤ M
  pos : 0 < L
  limit : 256*L ≤ M*F
  small : n < 9*M
  mass : T < 32*M*F

namespace FillSetup
variable {f : V → ℕ} {u m F L M T res : ℕ} {R : Fin n → ℕ}
    (S : FillSetup f u m F L M T res R)
include S

theorem exact_fill (i : Fin n) :
    (∑ v, 2 * fill f u m R v i * f v) = R i :=
  fill_volume (fun j hj => Nat.lt_of_lt_of_le (by decide) (S.low j hj)) S.dvd i

theorem below_base (v : V) (hv : f v < u) (i : Fin n) :
    fill f u m R v i = 0 := by
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, _, _, h, _⟩
  · exact hz i
  · have h' := Nat.le_mul_of_pos_right u (Nat.pow_pos (n := j) (by decide : 0 < 2))
    omega

theorem minor (v : V) (hv : f v < F) :
    (∀ i, 1 + 2 * fill f u m R v i ≤ 7) ∧
    128 * (1 + 2 * (∑ i, fill f u m R v i)) ≤ M := by
  have hM := S.large
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, hj, r, h, a⟩
  · simp only [hz, sum_const_zero]
    exact ⟨fun _ => by decide, by omega⟩
  have c := S.low j hj
  rw [← h] at c
  have hq (i : Fin n) : pairs u m (R i) j ≤ 3 := by
    apply pairs_le_three
    intro hm
    subst j
    exact Nat.lt_of_le_of_lt (S.cap i) (S.maximal (by omega))
  constructor
  · intro i
    rw [a]
    unfold assign
    exact entry_le_seven _ _ (by omega) (by decide) (hq i)
  · simp only [a]
    rw [assign_row]
    refine early_usage (n := n) _ _ hM c ?_ ?_ (by decide)
    · exact S.small
    · have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
      simpa [Nat.mul_comm 3 n] using h'

theorem major (v : V) (hv : f v = F) :
    (∀ i, 1 + 2 * fill f u m R v i ≤ 3) ∧
    1 + 2 * (∑ i, fill f u m R v i) < 100 := by
  have hM := S.large
  have hF : 0 < F := Nat.lt_of_lt_of_le
    (Nat.mul_pos S.base (Nat.pow_pos (by decide))) S.max
  have c := S.high
  rw [← hv] at c
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, hj, r, h, a⟩
  · simp only [hz, sum_const_zero]
    exact ⟨fun _ => by decide, by decide⟩
  have hq (i : Fin n) : pairs u m (R i) j * (2*F) ≤ L := by
    have hh := pairs_volume u m (R i) j
    rw [← h, hv] at hh
    exact Nat.le_trans hh (S.cap i)
  have lim := S.limit
  constructor
  · intro i
    rw [a]
    unfold assign
    have hp : pairs u m (R i) j ≤ mult f (f v) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have h₁ := Nat.mul_le_mul_right F c
      have h₂ := hq i
      rw [Nat.mul_left_comm] at h₂
      omega
    have h₁ := cyclic_le (P := pairs u m (R i) j) (k := 1) (c := mult f (f v))
      r.val (∑ k ∈ range i.val, if h : k < n then pairs u m (R ⟨k,h⟩) j else 0)
      (by omega) (by omega)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h₁) 1) (by decide)
  · simp only [a]
    rw [assign_row]
    have h₁ := (boxes_spec (T := T) (residue := res) S.pos).2.2.2
    rw [← S.size] at h₁
    have h₂ := S.mass
    rw [Nat.mul_assoc] at h₂
    have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
    rw [← Finset.sum_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₃
    rw [Nat.mul_left_comm] at h₃
    have hp : (∑ i, pairs u m (R i) j) ≤ 49*mult f (f v) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have h₄ := Nat.mul_le_mul_right F c
      rw [Nat.mul_assoc]
      omega
    have h₄ := cyclic_le r.val 0 (by omega) hp
    omega

end FillSetup
end
end PST.Budget
end

-- PST.Geometry
section
/-!
# Geometry forced by a certificate

The two weighted neighbour identities are positive in every nonterminal
direction. They supply walks to both ends. Since an edge changes rank by
exactly one, these walks are shortest and their lengths sum to d.
-/

namespace PST.Certificate

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A rank which decreases at some neighbour of each non-root vertex yields
walks to its unique root. This is used in both directions. -/
private theorem descend (r : V → ℕ) {a : V} (unique : ∀ x, r x = 0 ↔ x = a)
    (down : ∀ x, 0 < r x → ∃ y, G.Adj x y ∧ r y + 1 = r x) (x : V) :
    ∃ p : G.Walk x a, p.length = r x := by
  induction h : r x generalizing x with
  | zero =>
    have := (unique x).mp h
    subst x
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hr⟩ := down x (by omega)
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨.cons hy p, by simp [hp]⟩

variable [Fintype V] [DecidableRel G.Adj] {u v : V} {d t : ℕ} (C : Certificate G u v d t)

theorem lowerNeighbor (x : V) (h : 0 < C.rank x) :
    ∃ y, G.Adj x y ∧ C.rank y + 1 = C.rank x := by
  by_contra! no
  have hz : t * C.rank x * C.w x = 0 := by
    rw [← C.lower]
    exact Finset.sum_eq_zero fun y hy => if_neg (no y ((G.mem_neighborFinset x y).mp hy))
  exact (Nat.mul_pos (Nat.mul_pos C.tpos h) (C.pos x)).ne' hz

theorem upperNeighbor (x : V) (h : C.rank x < d) :
    ∃ y, G.Adj x y ∧ C.rank x + 1 = C.rank y := by
  by_contra! no
  have hz : t * (d - C.rank x) * C.w x = 0 := by
    rw [← C.upper]
    exact Finset.sum_eq_zero fun y hy => if_neg (no y ((G.mem_neighborFinset x y).mp hy))
  exact (Nat.mul_pos (Nat.mul_pos C.tpos (Nat.sub_pos_of_lt h)) (C.pos x)).ne' hz

theorem walkLeft (x : V) : ∃ p : G.Walk x u, p.length = C.rank x :=
  descend C.rank C.left C.lowerNeighbor x

theorem walkRight (x : V) : ∃ p : G.Walk x v, p.length = d - C.rank x := by
  apply descend (fun y => d - C.rank y)
  · intro y
    rw [← C.right y]
    have := C.bound y
    omega
  · intro y hy
    obtain ⟨z, hz, hstep⟩ := C.upperNeighbor y (by omega)
    exact ⟨z, hz, by omega⟩

theorem walkBound {x y : V} (p : G.Walk x y) : C.rank x ≤ C.rank y + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.length_cons]
    have := C.step _ _ h
    omega

include C

theorem connected : G.Connected := by
  letI : Nonempty V := ⟨u⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, _⟩ := C.walkLeft x
  obtain ⟨q, _⟩ := C.walkLeft y
  exact ⟨p.append q.reverse⟩

/-- Layers agree with distance from the transmitting vertex. -/
theorem distLeft (x : V) : G.dist u x = C.rank x := by
  rw [dist_comm]
  obtain ⟨p, hp⟩ := C.walkLeft x
  obtain ⟨q, hq⟩ := C.connected.exists_walk_length_eq_dist x u
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  simpa only [hq, (C.left u).mpr rfl, zero_add] using C.walkBound q

/-- Layers also determine distance from the receiving vertex. -/
theorem distRight (x : V) : G.dist x v = d - C.rank x := by
  obtain ⟨p, hp⟩ := C.walkRight x
  obtain ⟨q, hq⟩ := C.connected.exists_walk_length_eq_dist v x
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  have h := C.walkBound q
  rw [(C.right v).mpr rfl, hq, dist_comm] at h
  omega

theorem distance : G.dist u v = d :=
  (C.distLeft v).trans ((C.right v).mpr rfl)

/-- For any two vertices, the shorter route through a common end costs at most d. -/
theorem distBound (x y : V) : G.dist x y ≤ d := by
  have hl : G.dist x y ≤ G.dist x u + G.dist u y := C.connected.dist_triangle
  have hr : G.dist x y ≤ G.dist x v + G.dist v y := C.connected.dist_triangle
  rw [dist_comm (u := x) (v := u), C.distLeft, C.distLeft] at hl
  rw [dist_comm (u := v) (v := y), C.distRight, C.distRight] at hr
  have := C.bound x
  have := C.bound y
  omega

theorem diameter : G.diam = d := by
  letI : Nonempty V := ⟨u⟩
  obtain ⟨x, y, h⟩ := exists_dist_eq_diam (G := G)
  refine le_antisymm (h ▸ C.distBound x y) ?_
  rw [← C.distance]
  exact dist_le_diam (connected_iff_ediam_ne_top.mp C.connected)

theorem bipartite : G.IsBipartite := by
  refine ⟨fun x => ⟨C.rank x % 2, by omega⟩, fun {x y} h => ?_⟩
  change (⟨C.rank x % 2, _⟩ : Fin 2) ≠ ⟨C.rank y % 2, _⟩
  intro heq
  have := C.step _ _ h
  have hv : C.rank x % 2 = C.rank y % 2 := congrArg Fin.val heq
  omega

end PST.Certificate
end

-- PST.Recovery
section
/-!
# Recovery and minimality

A certificate is determined by the graph and the source up to a single
overall factor. The Krylov vectors through degree d are independent, so
every invariant subspace containing the initial state has dimension ≥ d+1.
-/

namespace PST.Certificate
open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {d t : ℕ} (C : Certificate G u v d t)

/-- No layer is empty, including in the degenerate diameter-zero case. -/
theorem occupied (k : ℕ) (hk : k ≤ d) : ∃ x, C.rank x = k := by
  induction k with
  | zero => exact ⟨u, (C.left u).mpr rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    obtain ⟨y, _, hy⟩ := C.upperNeighbor x (by omega)
    exact ⟨y, by omega⟩

variable [DecidableEq V]

theorem no_arrival (R : Type*) [Semiring R] {k : ℕ} {x : V} (hk : k < C.rank x) :
    (G.adjMatrix R ^ k) x u = 0 := by
  rw [adjMatrix_pow_apply_eq_card_walk]
  haveI : IsEmpty {p : G.Walk x u | p.length = k} := by
    constructor
    rintro ⟨p, hp⟩
    have h := C.walkBound p
    rw [(C.left u).mpr rfl, zero_add, hp] at h
    exact (not_le_of_gt hk) h
  rw [Fintype.card_eq_zero, Nat.cast_zero]

/-- Count shortest walks directly from the positive weights. -/
theorem arrival {k : ℕ} {x : V} (hk : C.rank x = k) :
    (G.adjMatrix ℕ ^ k) x u * C.w u = t^k * k.factorial * C.w x := by
  induction k generalizing x with
  | zero =>
    have hx := (C.left x).mp hk
    subst x
    simp
  | succ k ih =>
    rw [pow_succ', adjMatrix_mul_apply, sum_mul]
    calc
      _ = ∑ y ∈ G.neighborFinset x, t^k * k.factorial *
          (if C.rank y + 1 = C.rank x then C.w y else 0) := by
        refine sum_congr rfl fun y hy => ?_
        rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
        · rw [if_pos h]
          exact ih (by omega)
        · rw [if_neg (by omega), C.no_arrival ℕ (k := k) (x := y) (by omega)]
          simp
      _ = _ := by
        rw [← mul_sum, C.lower, hk, pow_succ, Nat.factorial_succ]
        ring

/-- Count shortest paths from the source, including the endpoint factor
that clears the rational denominators. -/
theorem recovery (x : V) :
    Fintype.card {p : G.Walk u x | p.length = G.dist u x} * C.w u =
      t ^ (G.dist u x) * (G.dist u x).factorial * C.w x := by
  have h := C.arrival (C.distLeft x).symm
  have sym : (G.adjMatrix ℕ ^ G.dist u x) x u =
      (G.adjMatrix ℕ ^ G.dist u x) u x := by
    change (G.adjMatrix ℕ ^ G.dist u x)ᵀ u x = _
    rw [Matrix.transpose_pow, transpose_adjMatrix]
  rw [sym, adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] at h
  exact h

variable (R : Type*) [Field R] [CharZero R]

/-- The diagonal term in the triangular independence argument is nonzero
over an arbitrary field of characteristic zero. -/
theorem arrival_ne {k : ℕ} {x : V} (hk : C.rank x = k) :
    (G.adjMatrix R ^ k) x u ≠ 0 := by
  have h := C.arrival hk
  have hp : 0 < t^k * k.factorial * C.w x :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos C.tpos) (Nat.factorial_pos _)) (C.pos x)
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] at h
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_ne_zero]
  intro he
  rw [he, zero_mul] at h
  exact hp.ne h

include C

/-- The first d+1 Krylov vectors are linearly independent. -/
theorem krylov :
    LinearIndependent R (fun k : Fin (d+1) => fun x => (G.adjMatrix R ^ k.val) x u) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  by_contra h
  let S := univ.filter (fun j => g j ≠ 0)
  have hs : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let m := S.max' hs
  have hm : g m ≠ 0 := (mem_filter.mp (S.max'_mem hs)).2
  obtain ⟨x, hx⟩ := C.occupied m.val (by omega)
  have hy := congrFun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
  rw [sum_eq_single_of_mem m (mem_univ _)] at hy
  · exact (mul_ne_zero hm (C.arrival_ne R hx)) hy
  · intro j hj hne
    by_cases he : g j = 0
    · rw [he, zero_mul]
    · have hjm : j ≤ m := le_max' S _ (mem_filter.mpr ⟨hj, he⟩)
      rw [C.no_arrival R (k := j.val) (x := x) (by omega), mul_zero]


/-- Every invariant reduction containing the initial state must have at
least d+1 dimensions. No assumption about its partition is needed. -/
theorem minimal (S : Submodule R (V → R)) (hu : Pi.single u (1:R) ∈ S)
    (inv : ∀ z ∈ S, G.adjMatrix R *ᵥ z ∈ S) : d+1 ≤ Module.finrank R S := by
  let orbit := fun k : ℕ => fun x => (G.adjMatrix R ^ k) x u
  have mem (k : ℕ) : orbit k ∈ S := by
    induction k with
    | zero =>
      have h : orbit 0 = Pi.single u 1 := by
        ext x
        simp only [orbit, pow_zero, Matrix.one_apply, Pi.single_apply]
      exact h.symm ▸ hu
    | succ k ih =>
      have step : orbit (k+1) = G.adjMatrix R *ᵥ orbit k := by
        ext x
        simp only [orbit, pow_succ', adjMatrix_mul_apply, adjMatrix_mulVec_apply]
      rw [step]
      exact inv _ ih
  let seq : Fin (d+1) → V → R := fun k => orbit k.val
  have lle : Submodule.span R (Set.range seq) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem _
  have hli : LinearIndependent R seq := C.krylov R
  simpa only [finrank_span_eq_card hli, Fintype.card_fin] using Submodule.finrank_mono lle


/-- Zero extension at the right boundary of the path. -/
def extendPath (f : Fin (d+1) → R) (k : ℕ) : R :=
  if h : k ≤ d then f ⟨k, Nat.lt_succ_of_le h⟩ else 0

/-- Unnormalized Krawtchouk recurrence acting on coordinates. -/
def pathAction (t : ℕ) (f : Fin (d+1) → R) (k : Fin (d+1)) : R :=
  ((t * k.val : ℕ) : R) * extendPath R f (k.val - 1) +
  ((t * (d - k.val) : ℕ) : R) * extendPath R f (k.val + 1)

/-- The positive column on each layer gives a linear inclusion of the
weighted path coordinates into graph coordinates. -/
def liftPath : (Fin (d+1) → R) →ₗ[R] V → R where
  toFun f x := (C.w x : R) * f ⟨C.rank x, Nat.lt_succ_of_le (C.bound x)⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' a f := by ext x; simp [mul_left_comm]

omit [DecidableEq V] [CharZero R] in
theorem lift_apply (f : Fin (d+1) → R) (x : V) :
    C.liftPath R f x = (C.w x : R) * extendPath R f (C.rank x) := by
  simp [extendPath, C.bound, liftPath]

omit [DecidableEq V] [CharZero R] in
/-- Equation (2.4), seen as an intertwining identity. -/
theorem intertwine (f : Fin (d+1) → R) :
    G.adjMatrix R *ᵥ (C.liftPath R f) = C.liftPath R (pathAction R t f) := by
  ext x
  rw [adjMatrix_mulVec_apply]
  let l := extendPath R f (C.rank x - 1)
  let r := extendPath R f (C.rank x + 1)
  calc
    _ = ((t * C.rank x * C.w x : ℕ) : R) * l +
        ((t * (d - C.rank x) * C.w x : ℕ) : R) * r := by
      rw [← C.lower x, ← C.upper x, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [C.lift_apply]
      rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
      · rw [if_pos h, if_neg (show C.rank x + 1 ≠ C.rank y by omega), Nat.cast_zero,
          zero_mul, add_zero]
        unfold l
        rw [show C.rank x - 1 = C.rank y by omega]
      · rw [if_pos h, if_neg (show C.rank y + 1 ≠ C.rank x by omega), Nat.cast_zero,
          zero_mul, zero_add]
        unfold r
        rw [h]
    _ = _ := by
      simp only [liftPath, pathAction, l, r, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_mul]
      ring

/-- The lower bound is attained by the path reduction. -/
theorem minimal_attained : Module.finrank R (LinearMap.range (C.liftPath R)) = d+1 := by
  apply le_antisymm
  · simpa using LinearMap.finrank_range_le (C.liftPath R)
  apply C.minimal
  · refine ⟨Pi.single 0 ((C.w u : R)⁻¹), ?_⟩
    funext x
    by_cases hx : x = u
    · subst x
      have hw : (C.w u : R) ≠ 0 := Nat.cast_ne_zero.mpr (C.pos u).ne'
      simp [liftPath, (C.left u).mpr rfl, Pi.single_apply, hw]
    · have hr := mt (C.left x).mp hx
      simp [liftPath, Fin.ext_iff, hr, hx]
  · rintro _ ⟨f, rfl⟩
    exact ⟨pathAction R t f, (C.intertwine R f).symm⟩

end PST.Certificate
end

-- PST.Krawtchouk
section
/-!
# The symmetric weighted quotient of the simple graph

Start with the integer weights on each layer. Their Gram matrix is diagonal
and the symmetry of the original graph enforces detailed balance. Rescaling
the columns gives the symmetric Krawtchouk path.
-/

namespace PST

noncomputable section

open SimpleGraph Matrix Finset Real

/-- The integer recurrence matrix. -/
def directedPath (d t : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => if j.val+1 = i.val then (t * i.val : ℕ)
    else if i.val+1 = j.val then (t * (d-i.val) : ℕ) else 0

/-- The symmetrized quotient. -/
def krawtchouk (d t : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => √(directedPath d t i j * directedPath d t j i)

variable {d t : ℕ}

theorem krawtchouk_symm : (krawtchouk d t).IsSymm := by
  ext i j
  simp [krawtchouk, mul_comm]

theorem krawtchouk_off {i j : Fin (d+1)} (h : i.val+1 ≠ j.val) (h' : j.val+1 ≠ i.val) :
    krawtchouk d t i j = 0 := by
  simp [krawtchouk, directedPath, h, h']

theorem krawtchouk_edge {i j : Fin (d+1)} (h : i.val+1 = j.val) :
    krawtchouk d t i j = t * √((j.val * (d+1-j.val) : ℕ) : ℝ) := by
  have h' : j.val+1 ≠ i.val := by omega
  have sub : d+1-j.val = d-i.val := by omega
  simp only [krawtchouk, directedPath, Matrix.of_apply, if_pos h, if_neg h', sub]
  rw [← Real.sqrt_sq (x := (t : ℝ)) (by positivity)] -- only on the RHS
  simp only [Nat.cast_mul]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

namespace Certificate

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (C : Certificate G u v d t)

/-- One integer column per rank. -/
def raw : Matrix V (Fin (d+1)) ℝ :=
  Matrix.of fun x i => if C.rank x = i.val then (C.w x : ℝ) else 0

/-- Squared norm of the i-th column. -/
def mass (i : Fin (d+1)) : ℝ := ∑ x, C.raw x i ^ 2

theorem mass_pos (i : Fin (d+1)) : 0 < C.mass i := by
  obtain ⟨x,hx⟩ := C.occupied i.val (by omega)
  refine Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, mem_univ _, ?_⟩
  simp only [raw, Matrix.of_apply, if_pos hx]
  exact sq_pos_of_pos (Nat.cast_pos.mpr (C.pos x))

theorem gram : C.rawᵀ * C.raw = Matrix.diagonal C.mass := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    simp [mass, sq]
  · apply Finset.sum_eq_zero
    intro x _
    simp only [Matrix.transpose_apply, raw, Matrix.of_apply]
    split_ifs <;> first | omega | simp

theorem raw_eq (j : Fin (d+1)) :
    (fun x => C.raw x j) = C.liftPath ℝ (Pi.single j 1) := by
  funext x
  simp [raw, liftPath, Pi.single_apply, Fin.ext_iff, mul_ite]

private theorem step_single (i j : Fin (d+1)) :
    pathAction ℝ t (Pi.single j 1) i = directedPath d t i j := by
  simp only [pathAction, extendPath, directedPath, Matrix.of_apply]
  split_ifs <;> simp only [Pi.single_apply, Fin.ext_iff, mul_zero, zero_add, add_zero] <;>
    (try split_ifs) <;> simp only [mul_one, mul_zero, zero_add, add_zero, Nat.cast_mul] <;>
    first | omega | rfl | simp [show i.val = 0 by omega]

theorem raw_action : G.adjMatrix ℝ * C.raw = C.raw * directedPath d t := by
  ext x j
  have h := congrFun (C.intertwine ℝ (Pi.single j 1)) x
  rw [← C.raw_eq j, adjMatrix_mulVec_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change G.adjMatrix ℝ x ⬝ᵥ (fun y => C.raw y j) = _
  rw [adjMatrix_dotProduct, h]
  let i : Fin (d+1) := ⟨C.rank x, Nat.lt_succ_of_le (C.bound x)⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · change (C.w x : ℝ) * pathAction ℝ t (Pi.single j 1) i = _
    rw [step_single]
    simp [raw, i]
  · intro k _ hk
    have hne : C.rank x ≠ k.val := fun he => hk (Fin.ext he.symm)
    simp [raw, hne]


/-- The weights of successive levels obey a detailed-balance identity. -/
theorem balance (i j : Fin (d+1)) :
    C.mass i * directedPath d t i j = directedPath d t j i * C.mass j := by
  have h : C.rawᵀ * C.raw * directedPath d t = (directedPath d t)ᵀ * (C.rawᵀ * C.raw) := by
    calc
      _ = C.rawᵀ * (G.adjMatrix ℝ * C.raw) := by rw [C.raw_action, Matrix.mul_assoc]
      _ = (G.adjMatrix ℝ * C.raw)ᵀ * C.raw := by
        rw [Matrix.transpose_mul, transpose_adjMatrix, Matrix.mul_assoc]
      _ = _ := by rw [C.raw_action, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [C.gram] at h
  have hij := congrArg (fun A : Matrix _ _ ℝ => A i j) h
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] using hij

/-- Normalize the disjoint layer columns individually. -/
def norms : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.diagonal (fun i => (√(C.mass i))⁻¹)

def columns : Matrix V (Fin (d+1)) ℝ := C.raw * C.norms

theorem isometry : C.columnsᵀ * C.columns = 1 := by
  unfold columns
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C.rawᵀ, C.gram]
  unfold norms
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · have hp := C.mass_pos i
    have hs := Real.sqrt_pos.mpr hp
    have hs' := Real.sq_sqrt hp.le
    field_simp
    nlinarith
  · rfl

theorem normalization : directedPath d t * C.norms = C.norms * krawtchouk d t := by
  ext i j
  unfold norms
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, krawtchouk, Matrix.of_apply]
  have hp := C.mass_pos i
  have hq := C.mass_pos j
  have hs := Real.sqrt_pos.mpr hp
  have ht := Real.sqrt_pos.mpr hq
  have pos (a b : Fin (d+1)) : 0 ≤ directedPath d t a b := by
    unfold directedPath
    simp only [Matrix.of_apply]
    split_ifs <;> positivity
  have hp₁ := pos i j
  have hp₂ := pos j i
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le,
    Real.sq_sqrt (mul_nonneg hp₁ hp₂)]
  field_simp
  nlinarith only [congrArg (fun z => directedPath d t i j * z) (C.balance i j)]

/-- The *symmetric* path is the actual quotient, not just a matrix similar
to the compression. -/
theorem quotient : G.adjMatrix ℝ * C.columns = C.columns * krawtchouk d t := by
  unfold columns
  rw [← Matrix.mul_assoc, C.raw_action, Matrix.mul_assoc, C.normalization, Matrix.mul_assoc]

theorem compression : C.columnsᵀ * (G.adjMatrix ℝ * C.columns) = krawtchouk d t := by
  rw [C.quotient, ← Matrix.mul_assoc, C.isometry, Matrix.one_mul]


theorem columns_apply (x : V) (j : Fin (d+1)) :
    C.columns x j = if C.rank x = j.val then (C.w x : ℝ) / √(C.mass j) else 0 := by
  rw [columns, norms, Matrix.mul_diagonal]
  simp [raw, ite_mul, div_eq_mul_inv]

theorem columns_support (x : V) (j : Fin (d+1)) :
    0 < C.columns x j ↔ C.rank x = j.val := by
  rw [C.columns_apply]
  split_ifs with h
  · exact iff_of_true (div_pos (Nat.cast_pos.mpr (C.pos x)) (Real.sqrt_pos.mpr (C.mass_pos j))) h
  · simp [h]

/-- Each singleton layer yields the corresponding coordinate vector. -/
theorem singleton_column [DecidableEq V] (j : Fin (d+1)) (a : V)
    (h : ∀ x, C.rank x = j.val ↔ x = a) :
    (fun x => C.columns x j) = Pi.single a 1 := by
  have hm : C.mass j = (C.w a : ℝ)^2 := by
    unfold mass
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [raw, h]
    · intro x _ hx
      simp [raw, h, hx]
  funext x
  rw [C.columns_apply, hm, Real.sqrt_sq (by positivity), Pi.single_apply]
  simp only [h]
  split_ifs with hxa
  · subst x
    exact div_self (Nat.cast_ne_zero.mpr (C.pos a).ne')
  · rfl

theorem initial_column [DecidableEq V] :
    (fun x => C.columns x 0) = Pi.single u 1 :=
  C.singleton_column 0 u C.left

theorem final_column [DecidableEq V] :
    (fun x => C.columns x (Fin.last d)) = Pi.single v 1 :=
  C.singleton_column (Fin.last d) v C.right

end Certificate
end
end PST
end

-- PST.Converse
section
/-!
# Equivalence with real pseudo-equitable realizations

The weighted quotient definition only requires real entries.  For this
particular path, multiplying the entry in layer i by √(d choose i) and
then by a common denominator t^d d! gives integral weights.
-/

namespace PST

open Matrix Finset SimpleGraph Real

variable {V : Type*} [Fintype V]

/-- A pseudo-equitable partition with singleton endpoints. No integrality
or condition on the internal edges of the graph is imposed. -/
structure Pseudo (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (d t : ℕ) where
  rank : V → Fin (d+1)
  S : Matrix V (Fin (d+1)) ℝ
  tpos : 0 < t
  left : ∀ x, (rank x).val = 0 ↔ x = u
  right : ∀ x, (rank x).val = d ↔ x = v
  pos : ∀ x, 0 < S x (rank x)
  zero : ∀ x j, rank x ≠ j → S x j = 0
  iso : Sᵀ * S = 1
  act : G.adjMatrix ℝ * S = S * krawtchouk d t

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}

namespace Pseudo
variable (D : Pseudo G u v d t)

theorem on_layer (x : V) (j : Fin (d+1)) :
    (∑ y ∈ G.neighborFinset x, D.S y j) =
      D.S x (D.rank x) * krawtchouk d t (D.rank x) j := by
  have h := congrArg (fun A : Matrix V (Fin (d+1)) ℝ => A x j) D.act
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  change G.adjMatrix ℝ x ⬝ᵥ (fun y => D.S y j) = _ at h
  rw [adjMatrix_dotProduct, sum_eq_single_of_mem (D.rank x) (mem_univ _)] at h
  · exact h
  · intro y _ hy
    rw [D.zero _ _ (Ne.symm hy), zero_mul]

theorem step (x y : V) (ha : G.Adj x y) :
    (D.rank y).val+1 = (D.rank x).val ∨ (D.rank x).val+1 = (D.rank y).val := by
  by_contra! bad
  have hp : 0 < ∑ z ∈ G.neighborFinset x, D.S z (D.rank y) := by
    apply sum_pos' _ ⟨y, (G.mem_neighborFinset x y).mpr ha, D.pos y⟩
    intro z _
    by_cases he : D.rank z = D.rank y
    · rw [← he]
      exact (D.pos z).le
    · rw [D.zero _ _ he]
  rw [D.on_layer, krawtchouk_off bad.2 bad.1, mul_zero] at hp
  exact (lt_irrefl _ hp)

theorem singleton (a : V) (h : ∀ x, D.rank x = D.rank a → x = a) :
    D.S a (D.rank a) = 1 := by
  have e := congrArg (fun A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ =>
      A (D.rank a) (D.rank a)) D.iso
  rw [Matrix.mul_apply, Matrix.one_apply_eq, sum_eq_single_of_mem a (mem_univ _)] at e
  · rw [Matrix.transpose_apply] at e
    nlinarith only [e, D.pos a]
  · intro x _ hx
    have hn : D.rank x ≠ D.rank a := fun h' => hx (h x h')
    rw [Matrix.transpose_apply, D.zero _ _ hn, zero_mul]

noncomputable def w (x : V) : ℝ := D.S x (D.rank x) * √(d.choose (D.rank x).val : ℝ)

theorem w_pos (x : V) : 0 < D.w x := by
  exact mul_pos (D.pos x)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))

theorem w_left : D.w u = 1 := by
  have hx := (D.left u).mpr rfl
  have hs := D.singleton u fun x h => (D.left x).mp ((congrArg Fin.val h).trans hx)
  simp [w, hs, hx]

theorem w_right : D.w v = 1 := by
  have hx := (D.right v).mpr rfl
  have hs := D.singleton v fun x h => (D.right x).mp ((congrArg Fin.val h).trans hx)
  simp [w, hs, hx]

private theorem convert_lower {i j : Fin (d+1)} (h : j.val+1 = i.val) :
    krawtchouk d t i j * √(d.choose j.val : ℝ) =
      (t * i.val : ℕ) * √(d.choose i.val : ℝ) := by
  have e : krawtchouk d t i j = krawtchouk d t j i := by simp [krawtchouk, mul_comm]
  have hc : d.choose i.val * i.val = d.choose j.val * (d + 1 - i.val) := by
    rw [← h, Nat.add_sub_add_right]
    exact Nat.choose_succ_right_eq d j.val
  rw [e, krawtchouk_edge h]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((d.choose j.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((d.choose i.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((i.val * (d+1-i.val) : ℕ) : ℝ))]
  norm_cast
  linarith only [congrArg (fun z => t^2*i.val*z) hc]

private theorem convert_upper {i j : Fin (d+1)} (h : i.val+1 = j.val) :
    krawtchouk d t i j * √(d.choose j.val : ℝ) =
      (t * (d-i.val) : ℕ) * √(d.choose i.val : ℝ) := by
  have hc : d.choose j.val * j.val = d.choose i.val * (d - i.val) := by
    rw [← h]
    exact Nat.choose_succ_right_eq d i.val
  rw [krawtchouk_edge h, show d+1-j.val = d-i.val by omega]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((d.choose j.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((d.choose i.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((j.val * (d-i.val) : ℕ) : ℝ))]
  norm_cast
  linarith only [congrArg (fun z => t^2*(d-i.val)*z) hc]


private theorem rescale (x : V) (j : Fin (d+1))
    (p : V → Prop) [DecidablePred p] (hp : ∀ y, p y ↔ D.rank y = j) (a : ℕ)
    (hc : krawtchouk d t (D.rank x) j * √(d.choose j.val : ℝ) =
      a * √(d.choose (D.rank x).val : ℝ)) :
    (∑ y ∈ G.neighborFinset x, if p y then D.w y else 0) = a * D.w x := by
  calc
    _ = (∑ y ∈ G.neighborFinset x, D.S y j) * √(d.choose j.val : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : p y
      · rw [if_pos h, w, (hp y).mp h]
      · rw [if_neg h, D.zero y j (mt (hp y).mpr h), zero_mul]
    _ = _ := by rw [D.on_layer, mul_assoc, hc, w]; ring

theorem lower (x : V) :
    (∑ y ∈ G.neighborFinset x,
      if (D.rank y).val + 1 = (D.rank x).val then D.w y else 0) =
        (t * (D.rank x).val : ℕ) * D.w x := by
  by_cases hx : (D.rank x).val = 0
  · simp [hx]
  let j : Fin (d+1) := ⟨(D.rank x).val - 1, by omega⟩
  refine D.rescale x j _ ?_ _ ?_
  · intro y; rw [Fin.ext_iff]; dsimp [j]; omega
  · exact convert_lower (by dsimp [j]; omega)

theorem upper (x : V) :
    (∑ y ∈ G.neighborFinset x,
      if (D.rank x).val + 1 = (D.rank y).val then D.w y else 0) =
        (t * (d-(D.rank x).val) : ℕ) * D.w x := by
  by_cases hx : (D.rank x).val = d
  · have hno (y : V) : d+1 ≠ (D.rank y).val := by omega
    simp [hx, hno]
  let j : Fin (d+1) := ⟨(D.rank x).val + 1, by omega⟩
  refine D.rescale x j _ ?_ _ ?_
  · intro y; rw [Fin.ext_iff]; dsimp [j]; omega
  · exact convert_upper rfl

private theorem integral_at {x : V} {i : ℕ} (hx : (D.rank x).val = i) :
    ∃ m : ℕ, (m : ℝ) = ((t^i * i.factorial : ℕ) : ℝ) * D.w x := by
  induction i generalizing x with
  | zero =>
    obtain rfl := (D.left x).mp hx
    exact ⟨1, by simp [D.w_left]⟩
  | succ i ih =>
    have h (y : V) : ∃ m : ℕ, (m : ℝ) = ((t^i * i.factorial : ℕ) : ℝ) *
        (if (D.rank y).val + 1 = (D.rank x).val then D.w y else 0) := by
      split_ifs with he
      · exact ih (by omega)
      · exact ⟨0, by simp⟩
    choose m hm using h
    refine ⟨∑ y ∈ G.neighborFinset x, m y, ?_⟩
    rw [Nat.cast_sum]
    simp only [hm, ← Finset.mul_sum]
    rw [D.lower, hx, pow_succ, Nat.factorial_succ]
    push_cast
    ring

def common (d t : ℕ) := t^d * d.factorial

theorem integral (x : V) : ∃ m : ℕ, (m : ℝ) = (common d t : ℝ) * D.w x := by
  have h : (D.rank x).val ≤ d := by omega
  obtain ⟨m, hm⟩ := D.integral_at (x := x) rfl
  have hd : t^(D.rank x).val * (D.rank x).val.factorial ∣ common d t :=
    mul_dvd_mul (pow_dvd_pow _ h) (Nat.factorial_dvd_factorial h)
  obtain ⟨a, ha⟩ := hd
  refine ⟨a*m, ?_⟩
  rw [ha, Nat.cast_mul, hm, Nat.cast_mul _ a]
  ring

noncomputable def weights (x : V) := (D.integral x).choose

theorem weights_eq (x : V) :
    (D.weights x : ℝ) = (common d t : ℝ) * D.w x := (D.integral x).choose_spec

noncomputable def cert : Certificate G u v d t where
  rank x := (D.rank x).val
  w := D.weights
  tpos := D.tpos
  pos x := by
    have hp : 0 < common d t := Nat.mul_pos (Nat.pow_pos D.tpos) (Nat.factorial_pos _)
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [D.weights_eq]
    exact mul_pos (Nat.cast_pos.mpr hp) (D.w_pos x)
  bound x := by omega
  left := D.left
  right := D.right
  ends := by
    apply (Nat.cast_injective (R := ℝ))
    rw [D.weights_eq, D.weights_eq, D.w_left, D.w_right]
  step := D.step
  lower x := by
    apply (Nat.cast_injective (R := ℝ))
    rw [Nat.cast_sum, Nat.cast_mul]
    simp only [apply_ite Nat.cast, Nat.cast_zero, D.weights_eq, ← mul_ite_zero, ← Finset.mul_sum]
    rw [D.lower]
    ring
  upper x := by
    apply (Nat.cast_injective (R := ℝ))
    rw [Nat.cast_sum, Nat.cast_mul]
    simp only [apply_ite Nat.cast, Nat.cast_zero, D.weights_eq, ← mul_ite_zero, ← Finset.mul_sum]
    rw [D.upper]
    ring

end Pseudo


noncomputable def Certificate.pseudo (C : Certificate G u v d t) :
    Pseudo G u v d t where
  rank x := ⟨C.rank x, Nat.lt_succ_of_le (C.bound x)⟩
  S := C.columns
  tpos := C.tpos
  left := C.left
  right := C.right
  pos x := (C.columns_support x _).mpr rfl
  zero x j h := by
    rw [C.columns_apply, if_neg]
    exact fun he => h (Fin.ext he)
  iso := C.isometry
  act := C.quotient

/-- The real partition formulation and the integer certificate are
equivalent, on the same graph with the very same endpoints and scale. -/
theorem pseudo_iff :
    Nonempty (Pseudo G u v d t) ↔ Nonempty (Certificate G u v d t) :=
  ⟨fun ⟨D⟩ => ⟨D.cert⟩, fun ⟨C⟩ => ⟨C.pseudo⟩⟩

end PST
end

-- PST.Ordinary
section
/-!
# The square-class obstruction to ordinary equitable partitions

For any positive integer scale t, an ordinary equitable path quotient tJ_d
with a singleton first cell has order at least 2^(d - 8⌊√d⌋). We prove a
sharper finite inequality with the lcm in place of the error exponent.
-/
namespace PST.Ordinary
open Finset

/-- LCM of 1 through m. In particular, H 0 = 1. -/
def H (m : ℕ) := (Icc 1 m).lcm id

theorem H_pos (m : ℕ) : 0 < H m := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro k hk
  change k ≠ 0
  have := (mem_Icc.mp hk).1
  omega

theorem dvd_H {m a : ℕ} (ha : 0 < a) (ham : a ≤ m) : a ∣ H m :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨ha, ham⟩)

theorem H_mono {m n : ℕ} (h : m ≤ n) : H m ≤ H n := by
  apply Nat.le_of_dvd (H_pos n)
  apply Finset.lcm_dvd
  intro k hk
  exact dvd_H (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans h)

/-- If p^k lies just above m and at most 2m, it contributes one carry
to the addition m + m in base p. -/
theorem divides_middle {p k m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hl : m < p^k) (hr : p^k ≤ 2*m) : p ∣ (2*m).choose m := by
  have hbin : (2*m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hlog := (Nat.le_log_iff_pow_le hp.one_lt (show 2*m ≠ 0 by omega)).mpr hr
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hl; omega
  have hcarry : 1 ≤ ((2*m).choose m).factorization p := by
    rw [Nat.factorization_choose hp (show m ≤ 2*m by omega) (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨hk, by omega⟩, ?_⟩⟩
    rw [show 2*m-m = m by omega, Nat.mod_eq_of_lt hl]
    omega
  simpa using (hp.pow_dvd_iff_le_factorization hbin).mpr hcarry

theorem H_double_dvd {m : ℕ} (hm : 0 < m) :
    H (2*m) ∣ H m * (2*m).choose m := by
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).mpr
  intro p k hp hpka
  have hr : p^k ≤ 2*m := (Nat.le_of_dvd ha₁ hpka).trans ha₂
  by_cases h : p^k ≤ m
  · exact dvd_mul_of_dvd_left (dvd_H (pow_pos hp.pos _) h) _
  · have hpdiv := divides_middle hp hm (by omega) hr
    cases k with
    | zero => simp at h; omega
    | succ k =>
      rw [pow_succ] at hr ⊢
      have h₁ := Nat.mul_le_mul_left (p^k) hp.two_le
      exact mul_dvd_mul (dvd_H (pow_pos hp.pos _) (by omega)) hpdiv

theorem H_pow_two (k : ℕ) : H (2^k) ≤ 4^(2^k) := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm (2^k), two_mul, pow_add]
    have h := Nat.le_of_dvd
      (Nat.mul_pos (H_pos (2^k)) (Nat.choose_pos (by omega : 2^k ≤ 2*(2^k))))
      (H_double_dvd (Nat.pow_pos (by decide)))
    rw [two_mul] at h
    refine h.trans (Nat.mul_le_mul ih ?_)
    have hb := Nat.choose_le_two_pow (2^k + 2^k) (2^k)
    rwa [pow_add, ← mul_pow, show 2*2 = 4 by decide] at hb

theorem H_bound (m : ℕ) : H m ≤ 4^(2*m) := by
  by_cases hm : m = 0
  · simp [hm, H]
  let k := Nat.log 2 m
  have hu : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  have hl : 2^k ≤ m := Nat.pow_log_le_self _ hm
  refine (H_mono hu.le).trans ((H_pow_two (k+1)).trans ?_)
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega)

/-- Positive integral forward/backward degrees at each interface force
the size of every cell into the square class of its binomial coefficient. -/
theorem square_class {d t : ℕ} {n b c : ℕ → ℕ}
    (ht : 0 < t) (h₀ : n 0 = 1)
    (bal : ∀ k < d, n k * b k = n (k+1) * c k)
    (quot : ∀ k < d, b k * c k = t^2 * (k+1) * (d-k))
    {k : ℕ} (hk : k ≤ d) :
    ∃ a z : ℕ, 0 < a ∧ 0 < z ∧ n k * a^2 = d.choose k * z^2 := by
  induction k with
  | zero => exact ⟨1, 1, Nat.one_pos, Nat.one_pos, by simp [h₀]⟩
  | succ k ih =>
    obtain ⟨a,z,ha,hz,he⟩ := ih (by omega)
    have hq := quot k hk
    have hc : 0 < c k := by
      have hprod : 0 < b k * c k := by
        rw [hq]
        exact Nat.mul_pos (Nat.mul_pos (pow_pos ht _) (by omega)) (by omega)
      by_contra! h
      rw [show c k = 0 by omega, mul_zero] at hprod
      omega
    refine ⟨a*c k,z*t*(k+1),Nat.mul_pos ha hc,Nat.mul_pos (Nat.mul_pos hz ht) (by omega),?_⟩
    calc
      _ = n (k+1) * c k * (a^2 * c k) := by ring
      _ = n k * a^2 * (b k * c k) := by rw [← bal k hk]; ring
      _ = d.choose k * (d-k) * (z^2 * t^2 * (k+1)) := by rw [he, hq]; ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

/-- Divisibility, not merely an inequality: the saving in any binomial
coefficient is controlled by the *same* H(√d)², independent of the rank. -/
theorem binomial_dvd {d k n a z : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (ha : 0 < a) (hz : 0 < z) (he : n * a^2 = d.choose k * z^2) :
    d.choose k ∣ n * (H d.sqrt)^2 := by
  have hb := Nat.choose_pos hk
  have hn : 0 < n := by
    have h : 0 < n*a^2 := he.symm ▸ Nat.mul_pos hb (pow_pos hz _)
    exact Nat.pos_of_mul_pos_right h
  refine (Nat.factorization_le_iff_dvd hb.ne'
    (Nat.mul_pos hn (pow_pos (H_pos _) _)).ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · let q := (d.choose k).factorization p / 2
    have hq : p^q ≤ d.sqrt := by
      rw [Nat.le_sqrt', ← pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right hp.pos (by unfold q; omega))
        (Nat.pow_factorization_choose_le (k := k) (p := p) hd)
    have hH := (hp.pow_dvd_iff_le_factorization (H_pos d.sqrt).ne').mp
      (dvd_H (pow_pos hp.pos _) hq)
    have hv := congrArg (fun r : ℕ => r.factorization p) he
    simp only [Nat.factorization_mul hn.ne' (pow_pos ha 2).ne',
      Nat.factorization_mul hb.ne' (pow_pos hz 2).ne',
      Nat.factorization_mul hn.ne' (pow_pos (H_pos _) 2).ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv ⊢
    unfold q at hH
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem total_bound {d t : ℕ} {n b c : ℕ → ℕ}
    (hd : 0 < d) (ht : 0 < t) (h₀ : n 0 = 1)
    (bal : ∀ k < d, n k * b k = n (k+1) * c k)
    (quot : ∀ k < d, b k * c k = t^2 * (k+1) * (d-k)) :
    2^d ≤ (∑ k ∈ range (d+1), n k) * (H d.sqrt)^2 := by
  rw [← Nat.sum_range_choose, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨a,z,ha,hz,he⟩ := square_class ht h₀ bal quot hkd
  have hn : 0 < n k := by
    have h : 0 < n k*a^2 := he.symm ▸ Nat.mul_pos (Nat.choose_pos hkd) (pow_pos hz _)
    exact Nat.pos_of_mul_pos_right h
  exact Nat.le_of_dvd (Nat.mul_pos hn (pow_pos (H_pos _) _)) (binomial_dvd hd hkd ha hz he)

/-- A completely explicit form of the exponential lower bound. -/
theorem exponential {d t : ℕ} {n b c : ℕ → ℕ}
    (hd : 0 < d) (ht : 0 < t) (h₀ : n 0 = 1)
    (bal : ∀ k < d, n k * b k = n (k+1) * c k)
    (quot : ∀ k < d, b k * c k = t^2 * (k+1) * (d-k)) :
    2^(d - 8*d.sqrt) ≤ ∑ k ∈ range (d+1), n k := by
  have h := total_bound hd ht h₀ bal quot
  have hH : H d.sqrt ^ 2 ≤ 2^(8*d.sqrt) := by
    have h₁ := Nat.pow_le_pow_left (H_bound d.sqrt) 2
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul,
      show 2*(2*d.sqrt*2) = 8*d.sqrt by ring] at h₁
    exact h₁
  have h' := h.trans (Nat.mul_le_mul_left _ hH)
  by_cases hbig : 8*d.sqrt ≤ d
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) (n := 8*d.sqrt))
    rw [← Nat.pow_add, Nat.sub_add_cancel hbig]
    exact h'
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    have h₁ := Finset.single_le_sum (f := n) (fun x _ => Nat.zero_le _)
      (show 0 ∈ range (d+1) by simp)
    rwa [h₀] at h₁

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cell (rank : V → ℕ) (k : ℕ) := univ.filter (fun v => rank v = k)

/-- These are the necessary local data for an ordinary equitable quotient.
We even allow extra edges within a cell or between nonconsecutive cells:
the obstruction only needs the displayed conditions. -/
structure Data (d t : ℕ) where
  rank : V → ℕ
  forward : ℕ → ℕ
  backward : ℕ → ℕ
  bound : ∀ v, rank v ≤ d
  singleton : (cell rank 0).card = 1
  out_deg : ∀ k < d, ∀ x ∈ cell rank k,
    ((cell rank (k+1)).filter (G.Adj x)).card = forward k
  in_deg : ∀ k < d, ∀ x ∈ cell rank (k+1),
    ((cell rank k).filter (G.Adj x)).card = backward k
  weights : ∀ k < d, forward k * backward k = t^2 * (k+1) * (d-k)

namespace Data
variable {G} {d t : ℕ} (A : Data G d t)

theorem balance (k : ℕ) (hk : k < d) :
    (cell A.rank k).card * A.forward k =
      (cell A.rank (k+1)).card * A.backward k := by
  have hs (x y : V) : (if G.Adj x y then 1 else (0:ℕ)) =
      (if G.Adj y x then 1 else (0:ℕ)) := by
    by_cases hxy : G.Adj x y
    · rw [if_pos hxy, if_pos hxy.symm]
    · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]
  rw [← Finset.sum_const_nat (A.out_deg k hk), ← Finset.sum_const_nat (A.in_deg k hk)]
  have cnt (x : V) (S : Finset V) : (S.filter (G.Adj x)).card =
      ∑ y ∈ S, if G.Adj x y then 1 else (0 : ℕ) := by simp
  simp only [cnt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hs x y

theorem order :
    (∑ k ∈ range (d+1), (cell A.rank k).card) = Fintype.card V := by
  have hm : ∀ x ∈ univ, A.rank x ∈ range (d+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (A.bound x))
  simpa [cell] using Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))

include A

/-- The order obstruction for any finite simple graph carrying the
ordinary equitable data for t J_d. -/
theorem graph_bound (hd : 0 < d) (ht : 0 < t) :
    2^(d - 8*d.sqrt) ≤ Fintype.card V := by
  rw [← A.order]
  exact exponential (n := fun k => (cell A.rank k).card) hd ht A.singleton A.balance A.weights

theorem graph_bound_lcm (hd : 0 < d) (ht : 0 < t) :
    2^d ≤ Fintype.card V * (H d.sqrt)^2 := by
  rw [← A.order]
  exact total_bound (n := fun k => (cell A.rank k).card) hd ht A.singleton A.balance A.weights

end Data
end
end PST.Ordinary
end

-- PST.Cube
section
/-!
# Realizing the ordinary upper bound

The graph is specified directly from the sizes of its layers by wrapping
successive rows cyclically around the next layer. The same cyclic-allocation
lemmas used in the quadratic construction give a simple biregular block.
-/
namespace PST.Ordinary.Cube
open Finset Budget

def width (d t k : ℕ) := if k = 0 ∨ k = d then 1 else t^2 * d.choose k
def forward (d t k : ℕ) := if k = 0 then t^2*d else if k+1 = d then 1 else t*(d-k)
def backward (d t k : ℕ) := if k = 0 then 1 else if k+1 = d then t^2*d else t*(k+1)
def wt (d t k : ℕ) := if k = 0 ∨ k = d then t else 1

variable {d t k : ℕ}

theorem equations (hd : 2 ≤ d) (hk : k < d) :
    width d t k * forward d t k = backward d t k * width d t (k+1) ∧
    forward d t k * backward d t k = t^2 * (k+1) * (d-k) ∧
    forward d t k * wt d t (k+1) = t*(d-k)*wt d t k ∧
    backward d t k * wt d t k = t*(k+1)*wt d t (k+1) := by
  by_cases hzero : k = 0
  · subst k
    simp [width, forward, backward, wt, show 1 ≠ d by omega, show 0 ≠ d by omega]
    all_goals ring
  by_cases hlast : k+1 = d
  · subst d
    simp [width, forward, backward, wt, hzero, Nat.choose_succ_self_right]
    all_goals ring
  · simp only [width, forward, backward, wt, hzero, hlast, show k ≠ d by omega,
      show k+1 ≠ 0 by omega, or_self, if_false]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hn := congrArg (fun a : ℕ => a*t^3) (Nat.choose_succ_right_eq d k)
      linarith only [hn]
    · ring
    · trivial
    · trivial

theorem width_pos (ht : 0 < t) (hk : k ≤ d) : 0 < width d t k := by
  unfold width
  split
  · decide
  · exact Nat.mul_pos (pow_pos ht _) (Nat.choose_pos hk)

theorem fit (ht : 0 < t) (hd : 2 ≤ d) (hk : k < d) :
    forward d t k ≤ width d t (k+1) := by
  by_cases hzero : k = 0
  · subst k
    simp [forward, width, show 1 ≠ d by omega]
  by_cases hlast : k+1 = d
  · simp [forward, width, hzero, hlast]
  · simp only [forward, width, hzero, hlast, show k+1 ≠ 0 by omega, or_self, if_false]
    have h₁ : d-k ≤ d.choose (k+1) := by
      rw [← Nat.choose_symm (show k+1 ≤ d by omega)]
      have h₂ := Nat.choose_le_choose (d-(k+1)) (show d-(k+1)+1 ≤ d by omega)
      rw [Nat.choose_succ_self_right, show d-(k+1)+1 = d-k by omega] at h₂
      exact h₂
    exact Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_right t ht) h₁

private theorem cyc_rows {a b w c : ℕ} (hw : a*w = b*c) (hc : 0 < c) (r : Fin c) :
    (∑ x : Fin a, cyclic c r.val (x.val * w) w) = b := by
  have tel (m : ℕ) : (∑ x ∈ range m, cyclic c r.val (x*w) w) = cyclic c r.val 0 (m*w) := by
    induction m with
    | zero => simp [cyclic]
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, cyclic_add, zero_add]
  rw [← Finset.sum_range (fun x => cyclic c r.val (x*w) w), tel, hw, cyclic,
    Nat.add_mul_div_right _ _ hc]
  omega

abbrev Vertex (d t : ℕ) := Σ j : Fin (d+1), Fin (width d t j.val)
def rank (x : Vertex d t) := x.1.val

def up (x y : Vertex d t) : Prop :=
  rank x + 1 = rank y ∧
    cyclic (width d t (rank y)) y.2.val (x.2.val * forward d t (rank x)) (forward d t (rank x)) = 1

def graph (d t : ℕ) : SimpleGraph (Vertex d t) where
  Adj x y := up x y ∨ up y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with h | h <;> have := h.1 <;> omega

instance : DecidableRel (@up d t) := fun _ _ => by unfold up; infer_instance

instance : DecidableRel (graph d t).Adj :=
  fun x y => by change Decidable (up x y ∨ up y x); unfold up; infer_instance

private def vertex {k : ℕ} (hk : k ≤ d) (x : Fin (width d t k)) : Vertex d t :=
  ⟨⟨k, Nat.lt_succ_of_le hk⟩, x⟩

private theorem sum_cell (hk : k ≤ d) (g : Vertex d t → ℕ) :
    (∑ v ∈ cell rank k, g v) = ∑ x : Fin (width d t k), g (vertex hk x) := by
  symm
  refine Finset.sum_bij (fun x _ => vertex hk x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro x hx y hy h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨⟨j,hj⟩,y⟩ hy
    have h := (mem_filter.mp hy).2
    change j = k at h
    subst j
    exact ⟨y, mem_univ _, rfl⟩

theorem card_cell (hk : k ≤ d) :
    (cell (@rank d t) k).card = width d t k := by
  simpa using sum_cell hk (fun _ : Vertex d t => 1)

private theorem adj_num (hd : 2 ≤ d) (ht : 0 < t) (x y : Vertex d t)
    (h : rank x + 1 = rank y) :
    (if (graph d t).Adj x y then 1 else 0 : ℕ) =
      cyclic (width d t (rank y)) y.2.val (x.2.val * forward d t (rank x))
        (forward d t (rank x)) := by
  have hy : rank y ≤ d := Nat.le_of_lt_succ y.1.isLt
  have hcyc := cyclic_le (k := 1) (P := forward d t (rank x)) y.2.val
    (x.2.val * forward d t (rank x)) (width_pos ht hy)
    (by rw [← h, one_mul]; exact fit ht hd (by omega))
  change (if up x y ∨ up y x then _ else _) = _
  simp only [up, h, true_and]
  split <;> omega

theorem out_count (hd : 2 ≤ d) (ht : 0 < t) (hk : k < d) (x : Vertex d t)
    (hx : x ∈ cell rank k) : ((cell rank (k+1)).filter ((graph d t).Adj x)).card =
      forward d t k := by
  have h := (mem_filter.mp hx).2
  have hc := width_pos ht hk
  have hb : (∑ y ∈ cell rank (k+1), if (graph d t).Adj x y then 1 else (0 : ℕ)) =
      ((cell rank (k+1)).filter ((graph d t).Adj x)).card := by simp
  rw [← hb, sum_cell hk]
  calc
    _ = ∑ y : Fin (width d t (k+1)), cyclic (width d t (k+1)) y.val
          (x.2.val * forward d t k) (forward d t k) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [adj_num hd ht _ _ (show rank x + 1 = k + 1 from congrArg Nat.succ h), h]
      rfl
    _ = _ := by
      rw [← Finset.sum_range (fun y =>
        cyclic (width d t (k+1)) y (x.2.val * forward d t k) (forward d t k))]
      exact cyclic_sum _ _ hc

theorem in_count (hd : 2 ≤ d) (ht : 0 < t) (hk : k < d) (x : Vertex d t)
    (hx : x ∈ cell rank (k+1)) : ((cell rank k).filter ((graph d t).Adj x)).card =
      backward d t k := by
  have h := (mem_filter.mp hx).2
  have hc := width_pos ht hk
  have hb : (∑ y ∈ cell rank k, if (graph d t).Adj y x then 1 else (0 : ℕ)) =
      ((cell rank k).filter ((graph d t).Adj x)).card := by
    have he (y : Vertex d t) : (if (graph d t).Adj y x then 1 else (0 : ℕ)) =
        (if (graph d t).Adj x y then 1 else (0 : ℕ)) := by
      by_cases hxy : (graph d t).Adj x y
      · rw [if_pos hxy.symm, if_pos hxy]
      · rw [if_neg (fun he => hxy he.symm), if_neg hxy]
    simp only [he]
    simp
  rw [← hb, sum_cell hk.le]
  let r : Fin (width d t (k+1)) := ⟨x.2.val, by rw [← h]; exact x.2.isLt⟩
  calc
    _ = ∑ y : Fin (width d t k), cyclic (width d t (k+1)) r.val
          (y.val * forward d t k) (forward d t k) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [adj_num hd ht (vertex hk.le y) x h.symm, h]
      rfl
    _ = _ := cyc_rows (equations (t := t) hd hk).1 hc r

def data (hd : 2 ≤ d) (ht : 0 < t) : Data (graph d t) d t where
  rank := rank
  forward := forward d t
  backward := backward d t
  bound x := Nat.le_of_lt_succ x.1.isLt
  singleton := by rw [card_cell (Nat.zero_le d)]; simp [width]
  out_deg _ := out_count hd ht
  in_deg _ := in_count hd ht
  weights _ hk := (equations hd hk).2.1

theorem order (hd : 2 ≤ d) (ht : 0 < t) :
    Fintype.card (Vertex d t) = 2 + t^2 * (2^d - 2) := by
  have h (k : ℕ) :
      width d t k + (if k = 0 then t^2 else 0) + (if k = d then t^2 else 0) =
      t^2 * d.choose k + (if k = 0 then 1 else 0) + (if k = d then 1 else 0) := by
    by_cases h₀ : k = 0
    · subst k; simp [width, show 0 ≠ d by omega, Nat.add_comm]
    by_cases h₁ : k = d
    · subst k; simp [width, show d ≠ 0 by omega, Nat.add_comm]
    simp [width, h₀, h₁]
  have hh := Finset.sum_congr (s₁ := range (d+1)) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.sum_range_choose,
    Finset.sum_ite_eq', mem_range, Nat.zero_lt_succ, Nat.lt_succ_self, if_true] at hh
  have hpow : 2 ≤ 2^d := Nat.le_trans (by decide : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) hd)
  have hsub := Nat.mul_sub_left_distrib (t^2) (2^d) 2
  rw [← (data hd ht).order]
  have hw : (∑ k ∈ range (d+1), (cell (@rank d t) k).card) =
      ∑ k ∈ range (d+1), width d t k := by
    exact Finset.sum_congr rfl fun k hk => card_cell (Nat.le_of_lt_succ (mem_range.mp hk))
  change (∑ k ∈ range (d+1), (cell (@rank d t) k).card) = _
  rw [hw, hsub]
  have hmul := Nat.mul_le_mul_left (t^2) hpow
  omega

private theorem neighbor_count (x : Vertex d t) (g : ℕ → Prop) [DecidablePred g]
    (k : ℕ) (he : ∀ j, g j ↔ j = k) :
    (∑ y ∈ (graph d t).neighborFinset x, if g (rank y) then wt d t (rank y) else 0) =
    ((cell rank k).filter ((graph d t).Adj x)).card * wt d t k := by
  rw [← sum_filter, SimpleGraph.neighborFinset_eq_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr ?_ ?_
  · ext y
    simp [cell, he, and_comm]
  · intro y hy
    rw [(mem_filter.mp (mem_filter.mp hy).1).2]

private theorem rank_mem (x : Vertex d t) : x ∈ cell rank (rank x) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

private def endpoint (hk : k ≤ d) (h : k = 0 ∨ k = d) (t : ℕ) : Vertex d t :=
  vertex hk ⟨0, by rw [width, if_pos h]; decide⟩

private theorem only (hk : k ≤ d) (h : k = 0 ∨ k = d) (x : Vertex d t) :
    rank x = k ↔ x = endpoint hk h t := by
  constructor
  · intro he
    have hm : x ∈ cell rank k := mem_filter.mpr ⟨mem_univ _, he⟩
    have hh : endpoint hk h t ∈ cell rank k := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hc := card_cell (t := t) hk
    rw [width, if_pos h] at hc
    exact Finset.card_le_one.mp hc.le x hm (endpoint hk h t) hh
  · rintro rfl
    rfl

/-- The same graph and the same ranks satisfy the full transfer certificate.
Its weights are constant on each layer. -/
def certificate (hd : 2 ≤ d) (ht : 0 < t) :
    Certificate (graph d t) (endpoint (Nat.zero_le d) (Or.inl rfl) t)
      (endpoint (Nat.le_refl d) (Or.inr rfl) t) d t where
  rank := rank
  w x := wt d t (rank x)
  tpos := ht
  pos _ := by unfold wt; split <;> omega
  bound x := Nat.le_of_lt_succ x.1.isLt
  left := only _ _
  right := only _ _
  ends := by
    change wt d t 0 = wt d t d
    simp [wt]
  step x y ha := by
    rcases ha with ha | ha
    · exact Or.inr ha.1
    · exact Or.inl ha.1
  lower x := by
    by_cases hx : rank x = 0
    · simp [hx]
    let k := rank x - 1
    have hk : k+1 = rank x := by unfold k; omega
    have hkd : k < d := by
      have := (data hd ht).bound x
      change rank x ≤ d at this
      omega
    have hmem : x ∈ cell rank (k+1) := by rw [hk]; exact rank_mem x
    rw [neighbor_count x (fun j => j+1 = rank x) k (fun j => by omega),
      in_count hd ht hkd x hmem, ← hk]
    exact (equations hd hkd).2.2.2
  upper x := by
    have hxd : rank x ≤ d := Nat.le_of_lt_succ x.1.isLt
    by_cases hx : rank x = d
    · have hy (y : Vertex d t) : d+1 ≠ rank y := by
        have : rank y ≤ d := Nat.le_of_lt_succ y.1.isLt
        omega
      simp [hx, hy]
    have hxd' : rank x < d := by omega
    rw [neighbor_count x (fun j => rank x+1 = j) (rank x+1) (fun _ => eq_comm),
      out_count hd ht hxd' x (rank_mem x)]
    exact (equations hd hxd').2.2.1

/-- Matching construction for the ordinary-equitable obstruction at
every positive integer scale, with both endpoints singletons. -/
theorem ordinary_upper (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v : V) (A : Data G d t) (C : Certificate G u v d t),
      Fintype.card V = 2 + t^2 * (2^d - 2) ∧ C.rank = A.rank ∧
      (∀ x y, A.rank x = A.rank y → C.w x = C.w y) :=
  ⟨Vertex d t, inferInstance, graph d t, inferInstance, _, _, data hd ht,
    certificate hd ht, order hd ht, rfl, fun _ _ e => congrArg (wt d t) e⟩

end PST.Ordinary.Cube
end

-- PST.OrdinaryCertificate
section
/-! # Comparing ordinary and pseudo-equitable certificates at the same scale

The degree data in the square-class argument are forced by the certificate
equations when weights are constant in each layer.
-/

namespace PST.Certificate
open Finset Ordinary

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {d t : ℕ} (C : Certificate G u v d t)

/-- Constancy within cells, i.e. ordinary equitability in this setting. -/
def Uniform : Prop := ∀ x y, C.rank x = C.rank y → C.w x = C.w y

private theorem local_count (x : V) (p : ℕ → Prop) [DecidablePred p] (k : ℕ)
    (he : ∀ j, p j ↔ j = k) (z : ℕ) (hz : ∀ y, C.rank y = k → C.w y = z) :
    (∑ y ∈ G.neighborFinset x, if p (C.rank y) then C.w y else 0) =
    ((cell C.rank k).filter (G.Adj x)).card * z := by
  rw [← sum_filter, SimpleGraph.neighborFinset_eq_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr ?_ ?_
  · ext y
    simp [cell, he, and_comm]
  · intro y hy
    exact hz y (mem_filter.mp (mem_filter.mp hy).1).2

theorem uniform_data (h : C.Uniform) : ∃ A : Data G d t, A.rank = C.rank := by
  classical
  have occ : ∀ k : ℕ, ∃ x : V, k ≤ d → C.rank x = k := by
    intro k
    by_cases hk : k ≤ d
    · obtain ⟨x,hx⟩ := C.occupied k hk
      exact ⟨x, fun _ => hx⟩
    · exact ⟨u,fun he => False.elim (hk he)⟩
  choose x hx using occ
  let z := fun k => C.w (x k)
  let b := fun k => ((cell C.rank (k+1)).filter (G.Adj (x k))).card
  let c := fun k => ((cell C.rank k).filter (G.Adj (x (k+1)))).card
  have eq (k : ℕ) (hk : k ≤ d) (y : V) (hy : C.rank y = k) : C.w y = z k :=
    h _ _ (hy.trans (hx k hk).symm)
  have hu (k : ℕ) (hk : k < d) (y : V) (hy : C.rank y = k) :
      ((cell C.rank (k+1)).filter (G.Adj y)).card * z (k+1) = t*(d-k)*z k := by
    have h₁ := C.upper y
    rw [C.local_count y (fun j => C.rank y + 1 = j) (k+1) (fun _ => by omega)
      (z (k+1)) (eq (k+1) hk), hy, eq k hk.le y hy] at h₁
    exact h₁
  have hl (k : ℕ) (hk : k < d) (y : V) (hy : C.rank y = k+1) :
      ((cell C.rank k).filter (G.Adj y)).card * z k = t*(k+1)*z (k+1) := by
    have h₁ := C.lower y
    rw [C.local_count y (fun j => j + 1 = C.rank y) k (fun _ => by omega)
      (z k) (eq k hk.le), hy, eq (k+1) hk y hy] at h₁
    exact h₁
  have hb (k : ℕ) (hk : k < d) : b k * z (k+1) = t*(d-k)*z k :=
    hu k hk _ (hx k hk.le)
  have hc (k : ℕ) (hk : k < d) : c k * z k = t*(k+1)*z (k+1) :=
    hl k hk _ (hx _ hk)
  refine ⟨⟨C.rank, b, c, C.bound, ?_, ?_, ?_, ?_⟩, rfl⟩
  · have h₀ : cell C.rank 0 = {u} := by ext y; simp [cell, C.left]
    rw [h₀, card_singleton]
  · intro k hk y hy
    exact Nat.eq_of_mul_eq_mul_right (C.pos (x (k+1)))
      ((hu k hk y (mem_filter.mp hy).2).trans (hb k hk).symm)
  · intro k hk y hy
    exact Nat.eq_of_mul_eq_mul_right (C.pos (x k))
      ((hl k hk y (mem_filter.mp hy).2).trans (hc k hk).symm)
  · intro k hk
    apply Nat.eq_of_mul_eq_mul_right (C.pos (x k))
    change b k * c k * z k = _ * z k
    calc
      _ = b k * (c k * z k) := by ring
      _ = t*(k+1)*(b k * z (k+1)) := by rw [hc k hk]; ring
      _ = _ := by rw [hb k hk]; ring

include C in
/-- Any ordinary certificate pays at least exponentially in d. -/
theorem ordinary_lower (hd : 0 < d) (h : C.Uniform) :
    2^(d - 8*d.sqrt) ≤ Fintype.card V := by
  obtain ⟨A, _⟩ := C.uniform_data h
  exact A.graph_bound hd C.tpos

/-- Every positive integer scale admits an ordinary certificate with
at most a t² overhead over the cube. -/
theorem ordinary_upper (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (a b : W) (D : Certificate H a b d t),
      Fintype.card W = 2 + t^2 * (2^d - 2) ∧ D.Uniform := by
  obtain ⟨W, hW, H, hH, a, b, A, D, he, hr, hw⟩ := Cube.ordinary_upper hd ht
  exact ⟨W, hW, H, hH, a, b, D, he, fun x y e => hw x y (hr ▸ e)⟩

end PST.Certificate
end

-- PST.Extrema
section
/-! # Realizing one and the same scaled path
The only distinction between these two minima is whether weights must be
constant within any given rank. -/

namespace PST

open Filter Asymptotics Topology

/-- Admissible orders; `uniform` selects the ordinary version. -/
def realizes (uniform : Bool) (t d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v : V) (C : Certificate G u v d t),
        Fintype.card V = n ∧ (uniform = true → C.Uniform)

noncomputable def leastOrder (uniform : Bool) (t d : ℕ) : ℕ :=
  sInf { n | realizes uniform t d n }

theorem leastOrder_spec {d t : ℕ} (b : Bool) (hd : 2 ≤ d) (ht : 0 < t) :
    realizes b t d (leastOrder b t d) ∧ leastOrder b t d ≤ 2 + t^2 * (2^d - 2) := by
  obtain ⟨V, f, G, a, u, v, C, he, hu⟩ := Certificate.ordinary_upper hd ht
  have h : realizes b t d (2 + t^2 * (2^d - 2)) := ⟨V, f, G, a, u, v, C, he, fun _ => hu⟩
  exact ⟨Nat.sInf_mem (s := { n | realizes b t d n }) ⟨_, h⟩, Nat.sInf_le h⟩
end PST
end

-- PST.Realization
section
/-! The two predicates for the inverse problem can be phrased entirely
in terms of the usual real, normalized partition matrix. -/

namespace PST

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {d t : ℕ}

def Pseudo.Uniform (D : Pseudo G u v d t) : Prop :=
  ∀ x y, D.rank x = D.rank y → D.S x (D.rank x) = D.S y (D.rank y)

theorem Pseudo.uniform_cert (D : Pseudo G u v d t) (h : D.Uniform) : D.cert.Uniform := by
  intro x y he
  have hr : D.rank x = D.rank y := Fin.ext he
  apply Nat.cast_injective (R := ℝ)
  change (D.weights x : ℝ) = (D.weights y : ℝ)
  rw [D.weights_eq, D.weights_eq, Pseudo.w, Pseudo.w, h x y hr, hr]

theorem Certificate.uniform_pseudo (C : Certificate G u v d t) (h : C.Uniform) :
    C.pseudo.Uniform := by
  intro x y he
  change C.columns x _ = C.columns y _
  rw [C.columns_apply, C.columns_apply, if_pos (show C.rank x = (C.pseudo.rank x).val from rfl),
    if_pos (show C.rank y = (C.pseudo.rank y).val from rfl), he]
  exact congrArg (fun n : ℕ => (n : ℝ) / Real.sqrt (C.mass (C.pseudo.rank y)))
    (h x y (congrArg Fin.val he))

/-- No discrete restriction is hidden in the definitions of the minima.
With b = true the positive entry of a row is constant on its cell. -/
theorem realizes_iff {b : Bool} {n : ℕ} :
    realizes b t d n ↔
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (x y : W) (D : Pseudo H x y d t), Fintype.card W = n ∧ (b = true → D.Uniform) := by
  constructor
  · rintro ⟨W, fw, H, a, x, y, C, he, hu⟩
    exact ⟨W, fw, H, a, x, y, C.pseudo, he, fun h => C.uniform_pseudo (hu h)⟩
  · rintro ⟨W, fw, H, a, x, y, D, he, hu⟩
    exact ⟨W, fw, H, a, x, y, D.cert, he, fun h => D.uniform_cert (hu h)⟩

end PST
end

-- Paper
section
/-!
# The statements of the quadratic manuscript in matrix notation

Run: lake build Paper; then inspect the main declarations in Audit.lean.
The definitions below use mathlib directly. The proofs, but not the
statements of the main theorems, refer to the PST project.
-/
open Matrix Finset Asymptotics Filter Topology
noncomputable section
namespace Paper

/-- Formula (1.1): d edges, coordinates 0,...,d. -/
def J (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then Real.sqrt ((j.val * (d + 1 - j.val) : ℕ) : ℝ)
    else if j.val + 1 = i.val then Real.sqrt ((i.val * (d + 1 - i.val) : ℕ) : ℝ)
    else 0

variable {V : Type*} [Fintype V]

/-- A real partition matrix as in (2.1). No distances or rationality
assumed. "ordinary" requires the positive entries to be constant per cell.
An empty cell is impossible because the columns are orthonormal. -/
def Realizes (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (d t : ℕ) (ordinary : Bool) : Prop :=
  ∃ (r : V → Fin (d+1)) (S : Matrix V (Fin (d+1)) ℝ),
    (∀ x, (r x).val = 0 ↔ x = u) ∧ (∀ x, (r x).val = d ↔ x = v) ∧
    (∀ x, 0 < S x (r x)) ∧ (∀ x j, r x ≠ j → S x j = 0) ∧
    Sᵀ * S = 1 ∧ G.adjMatrix ℝ * S = S * ((t : ℝ) • J d) ∧
    (ordinary = true → ∀ x y, r x = r y → S x (r x) = S y (r y))

/-- Actual minimum order for the inverse problem, with singleton ends. -/
def least (ordinary : Bool) (t d : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W)
    (_ : DecidableRel G.Adj) (u v : W), Fintype.card W = n ∧ Realizes G u v d t ordinary}









variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}

theorem path_eq (d t : ℕ) : PST.krawtchouk d t = (t : ℝ) • J d := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply]
  by_cases h : i.val + 1 = j.val
  · rw [if_pos h, PST.krawtchouk_edge h]
  rw [if_neg h]
  by_cases h' : j.val + 1 = i.val
  · rw [if_pos h']
    have he : PST.krawtchouk d t i j = PST.krawtchouk d t j i := by
      simp [PST.krawtchouk, mul_comm]
    rw [he, PST.krawtchouk_edge h']
  rw [if_neg h', PST.krawtchouk_off h h', mul_zero]

theorem bridge {b : Bool} (ht : 0 < t) :
    Realizes G u v d t b ↔ ∃ D : PST.Pseudo G u v d t, b = true → D.Uniform := by
  constructor
  · rintro ⟨r,S,l,h,p,z,i,a,c⟩
    rw [← path_eq] at a
    exact ⟨⟨r,S,ht,l,h,p,z,i,a⟩, c⟩
  · rintro ⟨D,h⟩
    exact ⟨D.rank,D.S,D.left,D.right,D.pos,D.zero,D.iso,by rw [← path_eq, D.act],h⟩

theorem least_eq (b : Bool) (ht : 0 < t) (d : ℕ) :
    least b t d = PST.leastOrder b t d := by
  unfold least PST.leastOrder
  apply congrArg sInf
  ext n
  simp only [Set.mem_setOf_eq, PST.realizes_iff]
  constructor
  · rintro ⟨W,f,H,a,x,y,e,h⟩
    obtain ⟨D,c⟩ := (bridge ht).mp h
    exact ⟨W,f,H,a,x,y,D,e,c⟩
  · rintro ⟨W,f,H,a,x,y,D,e,c⟩
    exact ⟨W,f,H,a,x,y,e,(bridge ht).mpr ⟨D,c⟩⟩

/-- The inverse minimum is attained; the infimum cannot be over an empty set. -/
theorem inverse_attained (b : Bool) (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (x y : W), Fintype.card W = least b t d ∧ Realizes H x y d t b := by
  obtain ⟨W,f,H,a,x,y,D,e,c⟩ :=
    PST.realizes_iff.mp (PST.leastOrder_spec b hd ht).1
  rw [least_eq b ht]
  exact ⟨W,f,H,a,x,y,e,(bridge ht).mpr ⟨D,c⟩⟩





















end Paper
end
end

open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
variable {d t : ℕ}
theorem solution (b : Bool) (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (x y : W), Fintype.card W = least b t d ∧ Realizes H x y d t b := Paper.inverse_attained b hd ht
