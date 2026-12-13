-- Prove2me | solution 1 for MagicSquares.TypeP.off_diagonal_magic_of_complementary_pblock
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:32:39.811668+00:00
-- url     : https://prove2.me/submissions/a6111983-68a5-4693-9c6d-8659f12d9800

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

set_option autoImplicit false

/-!
# Lorch Proposition 2.2, off-diagonal part

For a natural square `M` of order `n` with `p ^ 2 ∣ n` that satisfies the complementary
property and the `p × p` block property, every broken anti-diagonal sums to `n (n² - 1) / 2`.

The proof is the reconstruction of Lorch's argument.  The two hypotheses are turned into
(i) constancy of all `p × p` window sums, whence `p`-periodicity of the "row-window" sums
`y ↦ ∑_{b<p} M (x) (y+b)`, and (ii) a mixed-difference (corner) relation
`M x y + M (x+i) (y+j) = M x (y+j) + M (x+i) y` for `p ∣ i`, `p ∣ j`.  Applying the corner
relation to entries spaced `n/p` apart re-indexes a *main*-diagonal complementary sum into an
*off*-diagonal one; every broken anti-diagonal then splits into `n/p` such complementary
`p`-tuples.
-/

open MagicSquares MagicSquares.TypeP

open Finset

variable {n p : ℕ}

/-- `Ec M x y` is the entry of `M` in row `x mod n` and column `y mod n`. -/
private def Ec [NeZero n] (M : Square n ℕ) (x y : ℕ) : ℕ := M (cyc x) (cyc y)

section Basic

variable [NeZero n]

private lemma cyc_cyc (x : ℕ) : cyc (n := n) (cyc (n := n) x : ℕ) = cyc (n := n) x := by
  apply Fin.ext
  simp only [cyc_val]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_neZero n))

private lemma Ec_add_row (M : Square n ℕ) (x y : ℕ) : Ec M (x + n) y = Ec M x y := by
  simp [Ec, cyc, Nat.add_mod_right]

private lemma Ec_add_col (M : Square n ℕ) (x y : ℕ) : Ec M x (y + n) = Ec M x y := by
  simp [Ec, cyc, Nat.add_mod_right]

private lemma Ec_add_row' (M : Square n ℕ) (x y k : ℕ) : Ec M (x + k * n) y = Ec M x y := by
  induction k with
  | zero => simp
  | succ k ih =>
      have : x + (k + 1) * n = (x + k * n) + n := by ring
      rw [this, Ec_add_row, ih]

private lemma Ec_add_col' (M : Square n ℕ) (x y k : ℕ) : Ec M x (y + k * n) = Ec M x y := by
  induction k with
  | zero => simp
  | succ k ih =>
      have : y + (k + 1) * n = (y + k * n) + n := by ring
      rw [this, Ec_add_col, ih]

end Basic
section Window

variable [NeZero n]

/-- In a square with constant `p × p` window sums, all `p × p` window sums coincide. -/
private lemma window_eq (M : Square n ℕ) {p : ℕ} {K : ℕ}
    (h : ∀ i j : ℕ, 2 * (∑ a ∈ range p, ∑ b ∈ range p, Ec M (i + a) (j + b)) = K)
    (i j i' j' : ℕ) :
    (∑ a ∈ range p, ∑ b ∈ range p, Ec M (i + a) (j + b))
      = ∑ a ∈ range p, ∑ b ∈ range p, Ec M (i' + a) (j' + b) := by
  have h1 := h i j
  have h2 := h i' j'
  omega

/-- shift of the summation index inside a sum over `range m`. -/
private lemma sum_shift (F : ℕ → ℕ) (m x : ℕ) :
    (∑ a ∈ range m, F (x + (a + 1))) = ∑ a ∈ range m, F (x + 1 + a) := by
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  omega

/-- `p`-periodicity of the "window sums of one row": the sum of `p` consecutive entries of
row `x + p` equals the corresponding sum in row `x`. -/
private lemma rho_period (M : Square n ℕ) {p : ℕ} (hp : 1 ≤ p) {K : ℕ}
    (h : ∀ i j : ℕ, 2 * (∑ a ∈ range p, ∑ b ∈ range p, Ec M (i + a) (j + b)) = K) :
    ∀ x y : ℕ, (∑ b ∈ range p, Ec M (x + p) (y + b)) = ∑ b ∈ range p, Ec M x (y + b) := by
  intro x y
  have hw := window_eq M h x y (x + 1) y
  have e1 : (∑ a ∈ range p, ∑ b ∈ range p, Ec M (x + a) (y + b))
      = (∑ b ∈ range p, Ec M x (y + b))
        + ∑ a ∈ range (p - 1), ∑ b ∈ range p, Ec M (x + 1 + a) (y + b) := by
    have hs := Finset.sum_range_succ' (fun a => ∑ b ∈ range p, Ec M (x + a) (y + b)) (p - 1)
    rw [show p - 1 + 1 = p from by omega] at hs
    rw [hs, sum_shift (fun z => ∑ b ∈ range p, Ec M z (y + b)) (p - 1) x]
    simp only [Nat.add_zero]
    omega
  have e2 : (∑ a ∈ range p, ∑ b ∈ range p, Ec M (x + 1 + a) (y + b))
      = (∑ a ∈ range (p - 1), ∑ b ∈ range p, Ec M (x + 1 + a) (y + b))
        + ∑ b ∈ range p, Ec M (x + 1 + (p - 1)) (y + b) := by
    have hs := Finset.sum_range_succ (fun a => ∑ b ∈ range p, Ec M (x + 1 + a) (y + b)) (p - 1)
    rwa [show p - 1 + 1 = p from by omega] at hs
  have hkey : (∑ b ∈ range p, Ec M (x + 1 + (p - 1)) (y + b)) = ∑ b ∈ range p, Ec M x (y + b) := by
    rw [e1, e2] at hw
    omega
  rw [← hkey]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  omega

/-- Key one-dimensional cancellation step: if two sequences have equal `p`-term window sums
everywhere, then the differences of consecutive window positions agree. -/
private lemma one_dim {u w : ℕ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (h : ∀ y, (∑ b ∈ range p, u (y + b)) = ∑ b ∈ range p, w (y + b)) :
    ∀ y, u y + w (y + p) = w y + u (y + p) := by
  intro y
  have h1 := h y
  have h2 := h (y + 1)
  have e1 : (∑ b ∈ range p, u (y + b)) = u y + ∑ b ∈ range (p - 1), u (y + 1 + b) := by
    have hs := Finset.sum_range_succ' (fun b => u (y + b)) (p - 1)
    rw [show p - 1 + 1 = p from by omega] at hs
    rw [hs, sum_shift u (p - 1) y]
    simp only [Nat.add_zero]
    omega
  have e2 : (∑ b ∈ range p, u (y + 1 + b)) = (∑ b ∈ range (p - 1), u (y + 1 + b)) + u (y + p) := by
    have hs := Finset.sum_range_succ (fun b => u (y + 1 + b)) (p - 1)
    rw [show p - 1 + 1 = p from by omega] at hs
    rw [hs]
    congr 2
    omega
  have f1 : (∑ b ∈ range p, w (y + b)) = w y + ∑ b ∈ range (p - 1), w (y + 1 + b) := by
    have hs := Finset.sum_range_succ' (fun b => w (y + b)) (p - 1)
    rw [show p - 1 + 1 = p from by omega] at hs
    rw [hs, sum_shift w (p - 1) y]
    simp only [Nat.add_zero]
    omega
  have f2 : (∑ b ∈ range p, w (y + 1 + b)) = (∑ b ∈ range (p - 1), w (y + 1 + b)) + w (y + p) := by
    have hs := Finset.sum_range_succ (fun b => w (y + 1 + b)) (p - 1)
    rw [show p - 1 + 1 = p from by omega] at hs
    rw [hs]
    congr 2
    omega
  rw [e1, f1] at h1
  rw [e2, f2] at h2
  omega

end Window
section Additive

variable [NeZero n]

/-- The corner (mixed-difference) relation for entries of a square with constant `p × p`
window sums: entries are additively separable for shifts divisible by `p`. -/
private lemma additive (M : Square n ℕ) {p : ℕ} (hp : 1 ≤ p) {K : ℕ}
    (h : ∀ i j : ℕ, 2 * (∑ a ∈ range p, ∑ b ∈ range p, Ec M (i + a) (j + b)) = K)
    (x y : ℕ) (ki kj : ℕ) :
    Ec M x y + Ec M (x + ki * p) (y + kj * p)
      = Ec M x (y + kj * p) + Ec M (x + ki * p) y := by
  have hstep : ∀ k y, (∑ b ∈ range p, Ec M (x + k * p) (y + b))
      = ∑ b ∈ range p, Ec M x (y + b) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
        intro y
        have h1 : x + (k + 1) * p = (x + k * p) + p := by ring
        rw [h1, rho_period M hp h (x + k * p) y, ih y]
  have hbase : ∀ y, Ec M (x + ki * p) y + Ec M x (y + p)
      = Ec M x y + Ec M (x + ki * p) (y + p) := by
    intro y
    exact one_dim (p := p) hp (u := fun z => Ec M (x + ki * p) z) (w := fun z => Ec M x z)
      (fun y => hstep ki y) y
  have hfin : ∀ kj y, Ec M x y + Ec M (x + ki * p) (y + kj * p)
      = Ec M x (y + kj * p) + Ec M (x + ki * p) y := by
    intro kj
    induction kj with
    | zero => intro y; simp
    | succ kj ih =>
        intro y
        have hB := hbase (y + kj * p)
        have hI := ih y
        rw [show y + (kj + 1) * p = y + kj * p + p from by ring]
        omega
  exact hfin kj y

end Additive
section Assembly

variable [NeZero n]

/-- Splitting a sum over `range (q * p)` into the `q` progressions of step `q`. -/
private lemma sum_range_split (F : ℕ → ℕ) (q p : ℕ) :
    (∑ i ∈ range (q * p), F i) = ∑ a ∈ range q, ∑ t ∈ range p, F (a + t * q) := by
  induction p with
  | zero => simp
  | succ p ih =>
      have hmul : q * (p + 1) = q * p + q := Nat.mul_succ q p
      rw [hmul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_range_succ]
      rw [show q * p + a = a + p * q from by rw [Nat.mul_comm q p]; omega]

/-- `sum_range_split` with the length given by an equation (avoids rewriting `n`). -/
private lemma sum_range_split' (F : ℕ → ℕ) {q p N : ℕ} (h : N = q * p) :
    (∑ i ∈ range N, F i) = ∑ a ∈ range q, ∑ t ∈ range p, F (a + t * q) := by
  subst h
  exact sum_range_split F q p

/-- `brokenAntiDiagSum` as a sum over `range n` of cyclic entries. -/
private lemma brokenAntiDiag_range (M : Square n ℕ) (k : Fin n) :
    brokenAntiDiagSum M k = ∑ i ∈ range n, Ec M i (n - 1 - i + (k : ℕ)) := by
  rw [brokenAntiDiagSum]
  have hstep : (∑ i : Fin n, M i (Fin.rev i + k))
      = ∑ i : Fin n, Ec M (i : ℕ) (n - 1 - (i : ℕ) + (k : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (i : Fin n) = cyc (i : ℕ) := (cyc_eq_self i.isLt).symm
    have h2 : (Fin.rev i + k : Fin n) = cyc (n - 1 - (i : ℕ) + (k : ℕ)) := by
      ext
      rw [Fin.val_add, Fin.val_rev, cyc_val]
      congr 1
      omega
    rw [h2, h1]
    simp only [Ec, cyc_cyc, cyc_val, Nat.mod_eq_of_lt i.isLt]
  rw [hstep, Fin.sum_univ_eq_sum_range (fun i => Ec M i (n - 1 - i + (k : ℕ))) n]

end Assembly
section Main

variable [NeZero n]

set_option maxHeartbeats 1000000 in
theorem solution (hp : 2 ≤ p) (hdvd : p ^ 2 ∣ n) (M : Square n ℕ)
    (hnat : IsNaturalSq M) (hcomp : HasComplementaryProperty p M)
    (hblk : HasPBlockProperty p M) :
    ∀ k : Fin n, brokenAntiDiagSum M k = n * (n ^ 2 - 1) / 2 := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have hnpos : 0 < n := Nat.pos_of_neZero n
  obtain ⟨s, hs⟩ := hdvd
  have hpdvd : p ∣ n := ⟨p * s, by rw [hs]; ring⟩
  set q : ℕ := n / p with hq
  have hqmul : q * p = n := by rw [hq]; exact Nat.div_mul_cancel hpdvd
  have hqs : q = p * s := by
    rw [hq, hs]
    have h : p ^ 2 * s = p * (p * s) := by ring
    rw [h, Nat.mul_div_cancel_left (p * s) hp0]
  have hpq : p ∣ q := ⟨s, hqs⟩
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hqmul; simp at hqmul; omega
    · exact h
  have hnq : n = q * p := hqmul.symm
  have hblkK : ∀ i j : ℕ,
      2 * (∑ a ∈ range p, ∑ b ∈ range p, Ec M (i + a) (j + b)) = p ^ 2 * (n ^ 2 - 1) := hblk
  -- the complementary constant
  set C : ℕ := ∑ t ∈ range p, Ec M (t * q) (t * q) with hC
  have hCval : 2 * C = p * (n ^ 2 - 1) := by
    have hc : 2 * (∑ t ∈ range p, Ec M (t * q) (t * q)) = p * (n ^ 2 - 1) := by
      have hc0 := hcomp 0 0
      rw [← hq] at hc0
      simpa [Ec] using hc0
    rw [hC]
    exact hc
  have hcompC : ∀ i j : ℕ, (∑ t ∈ range p, Ec M (i + t * q) (j + t * q)) = C := by
    intro i j
    have h1 : 2 * (∑ t ∈ range p, Ec M (i + t * q) (j + t * q)) = p * (n ^ 2 - 1) := by
      have hc := hcomp i j
      rw [← hq] at hc
      simpa [Ec] using hc
    omega
  -- off-diagonal complementary sums
  have main_aux : ∀ i₀ j₀ u v : ℕ,
      (∑ t ∈ range p, Ec M ((u + t) * q + i₀) ((v + p - t) * q + j₀)) = C := by
    intro i₀ j₀
    have hcompA : ∀ u v : ℕ,
        (∑ t ∈ range p, Ec M ((u + t) * q + i₀) ((v + t) * q + j₀)) = C := by
      intro u v
      have h1 := hcompC (u * q + i₀) (v * q + j₀)
      refine Eq.trans ?_ h1
      apply Finset.sum_congr rfl
      intro t _
      rw [show (u + t) * q + i₀ = u * q + i₀ + t * q from by ring,
        show (v + t) * q + j₀ = v * q + j₀ + t * q from by ring]
    have hshift : ∀ m : ℕ, m * s * p = m * q := by
      intro m; rw [hqs]; ring
    have hAadd : ∀ a1 a2 b1 b2 : ℕ,
        Ec M (a1 * q + i₀) (b1 * q + j₀) + Ec M (a2 * q + i₀) (b2 * q + j₀)
          = Ec M (a1 * q + i₀) (b2 * q + j₀) + Ec M (a2 * q + i₀) (b1 * q + j₀) := by
      have hmul1 : ∀ m1 m2 : ℕ, m1 ≤ m2 → m1 * q + (m2 - m1) * q = m2 * q := by
        intro m1 m2 hle
        rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
      intro a1 a2 b1 b2
      have KEY : ∀ c1 c2 d1 d2 : ℕ, c1 ≤ c2 → d1 ≤ d2 →
          Ec M (c1 * q + i₀) (d1 * q + j₀) + Ec M (c2 * q + i₀) (d2 * q + j₀)
            = Ec M (c1 * q + i₀) (d2 * q + j₀) + Ec M (c2 * q + i₀) (d1 * q + j₀) := by
        intro c1 c2 d1 d2 hc hd
        have hk := additive M hp1 hblkK (c1 * q + i₀) (d1 * q + j₀) ((c2 - c1) * s) ((d2 - d1) * s)
        have ea : c1 * q + i₀ + (c2 - c1) * s * p = c2 * q + i₀ := by
          rw [hshift (c2 - c1), Nat.add_right_comm, hmul1 c1 c2 hc]
        have eb : d1 * q + j₀ + (d2 - d1) * s * p = d2 * q + j₀ := by
          rw [hshift (d2 - d1), Nat.add_right_comm, hmul1 d1 d2 hd]
        rw [ea, eb] at hk
        exact hk
      rcases le_total a1 a2 with h1 | h1
      · rcases le_total b1 b2 with h2 | h2
        · exact KEY a1 a2 b1 b2 h1 h2
        · have h := (KEY a1 a2 b2 b1 h1 h2).symm
          omega
      · rcases le_total b1 b2 with h2 | h2
        · have h := (KEY a2 a1 b1 b2 h1 h2).symm
          omega
        · have h := KEY a2 a1 b2 b1 h1 h2
          omega
    have hAdec : ∀ u v : ℕ, Ec M (u * q + i₀) (v * q + j₀) + Ec M i₀ j₀
        = Ec M (u * q + i₀) j₀ + Ec M i₀ (v * q + j₀) := by
      intro u
      induction u with
      | zero => intro v; simp only [Nat.zero_mul, Nat.zero_add]; omega
      | succ u ih =>
          intro v
          have h1 := hAadd (u + 1) u v 0
          have h2 := ih v
          simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h1 h2 ⊢
          omega
    have hAper : ∀ v : ℕ, Ec M i₀ ((v + p) * q + j₀) = Ec M i₀ (v * q + j₀) := by
      intro v
      have h1 : (v + p) * q + j₀ = (v * q + j₀) + 1 * n := by
        rw [show n = q * p from hqmul.symm]; ring
      rw [h1]
      exact Ec_add_col' M i₀ (v * q + j₀) 1
    intro u v
    have key : (∑ t ∈ range p, Ec M i₀ ((v + p - t) * q + j₀))
        = ∑ t ∈ range p, Ec M i₀ ((v + t) * q + j₀) := by
      have r1 : (∑ t ∈ range p, Ec M i₀ ((v + p - t) * q + j₀))
          = ∑ t ∈ range p, Ec M i₀ ((v + 1 + t) * q + j₀) := by
        have e : (∑ t ∈ range p, Ec M i₀ ((v + 1 + (p - 1 - t)) * q + j₀))
            = ∑ t ∈ range p, Ec M i₀ ((v + p - t) * q + j₀) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mem_range] at ht
          rw [show v + 1 + (p - 1 - t) = v + p - t from by omega]
        rw [← e]
        exact Finset.sum_range_reflect (fun i => Ec M i₀ ((v + 1 + i) * q + j₀)) p
      have r2 : (∑ t ∈ range p, Ec M i₀ ((v + 1 + t) * q + j₀))
          = (∑ t ∈ range (p - 1), Ec M i₀ ((v + 1 + t) * q + j₀))
            + Ec M i₀ ((v + p) * q + j₀) := by
        have hs' := Finset.sum_range_succ (fun t => Ec M i₀ ((v + 1 + t) * q + j₀)) (p - 1)
        rw [show p - 1 + 1 = p from by omega] at hs'
        rw [hs', show v + 1 + (p - 1) = v + p from by omega]
      have r3 : (∑ t ∈ range p, Ec M i₀ ((v + t) * q + j₀))
          = Ec M i₀ ((v + 0) * q + j₀)
            + ∑ t ∈ range (p - 1), Ec M i₀ ((v + 1 + t) * q + j₀) := by
        have hs' := Finset.sum_range_succ' (fun t => Ec M i₀ ((v + t) * q + j₀)) (p - 1)
        rw [show p - 1 + 1 = p from by omega] at hs'
        rw [hs']
        have e : (∑ t ∈ range (p - 1), Ec M i₀ ((v + (t + 1)) * q + j₀))
            = ∑ t ∈ range (p - 1), Ec M i₀ ((v + 1 + t) * q + j₀) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [show v + (t + 1) = v + 1 + t from by omega]
        rw [e]
        omega
      have r4 : Ec M i₀ ((v + p) * q + j₀) = Ec M i₀ ((v + 0) * q + j₀) := hAper v
      rw [r1, r2, r3, r4]
      omega
    have hS1 : (∑ t ∈ range p, Ec M ((u + t) * q + i₀) ((v + p - t) * q + j₀))
          + p * Ec M i₀ j₀
        = (∑ t ∈ range p, Ec M ((u + t) * q + i₀) j₀)
          + ∑ t ∈ range p, Ec M i₀ ((v + p - t) * q + j₀) := by
      have h : (∑ t ∈ range p,
            (Ec M ((u + t) * q + i₀) ((v + p - t) * q + j₀) + Ec M i₀ j₀))
          = ∑ t ∈ range p,
            (Ec M ((u + t) * q + i₀) j₀ + Ec M i₀ ((v + p - t) * q + j₀)) :=
        Finset.sum_congr rfl (fun t _ => hAdec (u + t) (v + p - t))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul] at h
      omega
    have hS2 : (∑ t ∈ range p, Ec M ((u + t) * q + i₀) ((v + t) * q + j₀))
          + p * Ec M i₀ j₀
        = (∑ t ∈ range p, Ec M ((u + t) * q + i₀) j₀)
          + ∑ t ∈ range p, Ec M i₀ ((v + t) * q + j₀) := by
      have h : (∑ t ∈ range p,
            (Ec M ((u + t) * q + i₀) ((v + t) * q + j₀) + Ec M i₀ j₀))
          = ∑ t ∈ range p,
            (Ec M ((u + t) * q + i₀) j₀ + Ec M i₀ ((v + t) * q + j₀)) :=
        Finset.sum_congr rfl (fun t _ => hAdec (u + t) (v + t))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul] at h
      omega
    have hm := hcompA u v
    omega
  -- final assembly
  intro k
  rw [brokenAntiDiag_range]
  rw [sum_range_split' (fun i => Ec M i (n - 1 - i + (k : ℕ))) hnq]
  have hinner : ∀ a ∈ range q,
      (∑ t ∈ range p, Ec M (a + t * q) (n - 1 - (a + t * q) + (k : ℕ))) = C := by
    intro a ha
    rw [Finset.mem_range] at ha
    set c0 : ℕ := n - 1 - a + (k : ℕ) with hc0
    set v : ℕ := c0 / q with hv
    set j0 : ℕ := c0 % q with hj0
    have hvj : v * q + j0 = c0 := by rw [hv, hj0, Nat.mul_comm]; exact Nat.div_add_mod c0 q
    have hj0lt : j0 < q := by rw [hj0]; exact Nat.mod_lt _ hqpos
    rw [← main_aux a j0 0 v]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hat : a + t * q ≤ n - 1 := by
      have h1 : a ≤ q - 1 := by omega
      have h2 : t * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
      have h3 : t ≤ p - 1 := by omega
      have h3' : t * q ≤ (p - 1) * q := Nat.mul_le_mul_right q h3
      have h4 : (q - 1) + (p - 1) * q = n - 1 := by
        have h5 : (p - 1) * q = p * q - q := by rw [Nat.sub_mul, one_mul]
        have h6 : p * q = n := by rw [Nat.mul_comm]; exact hqmul
        have h7 : q ≤ p * q := by
          have := Nat.mul_le_mul_right q hp1
          simpa using this
        omega
      omega
    have htq : t * q ≤ c0 := by rw [hc0]; omega
    have htv : t ≤ v := by
      by_contra hcon
      push_neg at hcon
      have h1 : (v + 1) * q ≤ t * q := Nat.mul_le_mul_right q (by omega)
      have h2 : (v + 1) * q = v * q + q := by ring
      omega
    have hcol1 : n - 1 - (a + t * q) + (k : ℕ) = c0 - t * q := by rw [hc0]; omega
    have hcol2 : c0 - t * q = (v - t) * q + j0 := by
      have h1 : t * q ≤ v * q := Nat.mul_le_mul_right q htv
      have h2 : (v - t) * q = v * q - t * q := Nat.sub_mul v t q
      omega
    have hcol3 : (v + p - t) = (v - t) + p := by omega
    have hcol4 : Ec M (t * q + a) (((v - t) + p) * q + j0)
        = Ec M (t * q + a) ((v - t) * q + j0) := by
      have h5 : ((v - t) + p) * q + j0 = ((v - t) * q + j0) + 1 * n := by
        rw [show n = q * p from hqmul.symm]; ring
      rw [h5]
      exact Ec_add_col' M (t * q + a) ((v - t) * q + j0) 1
    calc Ec M (a + t * q) (n - 1 - (a + t * q) + (k : ℕ))
        = Ec M (a + t * q) (c0 - t * q) := by rw [hcol1]
      _ = Ec M (a + t * q) ((v - t) * q + j0) := by rw [hcol2]
      _ = Ec M (t * q + a) ((v - t) * q + j0) := by
            rw [show a + t * q = t * q + a from by omega]
      _ = Ec M (t * q + a) (((v - t) + p) * q + j0) := hcol4.symm
      _ = Ec M ((0 + t) * q + a) ((v + p - t) * q + j0) := by rw [hcol3]; ring_nf
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2q : 2 * (q * C) = n * (n ^ 2 - 1) := by
    have h1 : 2 * (q * C) = q * (p * (n ^ 2 - 1)) := by
      rw [← hCval]; ring
    have h2 : q * (p * (n ^ 2 - 1)) = n * (n ^ 2 - 1) := by
      rw [← hqmul]; ring
    rw [h1, h2]
  have hgoal : n * (n ^ 2 - 1) / 2 = q * C := by
    rw [← h2q, Nat.mul_comm 2 (q * C), Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  omega

end Main
