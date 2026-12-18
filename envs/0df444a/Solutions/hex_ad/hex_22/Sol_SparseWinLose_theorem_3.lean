-- Prove2me | solution 1 for SparseWinLose.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:18:15.665667+00:00
-- url     : https://prove2.me/submissions/ae24d2a3-16ee-487f-8f27-e2c750189a92

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false


open Finset

namespace SparseWinLose.T3Pf

open TypeOne

lemma sum3 (f : ℕ → ℝ) (k t : ℕ) : ∑ c ∈ range (3*k+t), f c =
    ∑ j ∈ range k, (f (3*j) + f (3*j+1) + f (3*j+2)) + ∑ s ∈ range t, f (3*k+s) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    rw [show 3*k+1+1 = 3*k+2 by ring]; ring

lemma sum2 (f : ℕ → ℝ) (k n : ℕ) : ∑ r ∈ range (2*k+n), f r =
    ∑ j ∈ range k, (f (2*j) + f (2*j+1)) + ∑ i ∈ range n, f (2*k+i) := by
  rw [sum_range_add]; congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

lemma pigeon (f : ℕ → ℝ) (k : ℕ) (c : ℝ) (hc : 0 < c) (hs : c ≤ ∑ j ∈ range k, f j) :
    ∃ j < k, c ≤ k * f j := by
  by_contra hcon; push Not at hcon
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hs; linarith
    · exact h0
  have : ∑ j ∈ range k, (k:ℝ) * f j < ∑ j ∈ range k, c :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun j hj => hcon j (mem_range.1 hj)
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  nlinarith

lemma exists_pos_of_sum (f : ℕ → ℝ) (n : ℕ) (h : 0 < ∑ i ∈ range n, f i) : ∃ i < n, 0 < f i := by
  by_contra hc; push Not at hc
  have : ∑ i ∈ range n, f i ≤ 0 := sum_nonpos fun i hi => hc i (mem_range.1 hi)
  linarith

lemma enc_bd (K x : ℝ) (hK : 4 ≤ K) :
    0 ≤ enc K x 0 ∧ enc K x 0 ≤ 1 ∧ 0 ≤ enc K x 1 ∧ enc K x 1 ≤ K / 2 := by
  unfold enc; split_ifs <;> norm_num <;> first | contradiction | linarith

lemma enc_0 (K : ℝ) (hK : 4 ≤ K) (p : ℕ) : enc K 0 p = 0 := by
  unfold enc
  rw [if_neg (by intro h; linarith), if_neg (by norm_num), if_neg (by norm_num)]

lemma enc_1 (K : ℝ) (hK : 4 ≤ K) (p : ℕ) : enc K 1 p = if p = 0 then 1 else 0 := by
  unfold enc
  rw [if_neg (by intro h; linarith), if_neg (by norm_num), if_pos rfl]

lemma enc_2 (K : ℝ) (hK : 4 ≤ K) (p : ℕ) : enc K 2 p = if p = 1 then 1 else 0 := by
  unfold enc
  rw [if_neg (by intro h; linarith), if_pos rfl]

lemma enc_K (K : ℝ) (p : ℕ) : enc K K p = if p = 1 then K / 2 else 0 := by
  unfold enc; rw [if_pos rfl]

/-- the hypotheses of the core argument (Appendix D), all indices natural numbers -/
structure Hyp (n k t N : ℕ) (K ε : ℝ) (a b : ℕ → ℕ → ℝ) (X Y u v : ℕ → ℝ) : Prop where
  hN : n ≤ N
  hN2 : k + t ≤ N
  hK4 : 4 ≤ K
  hK8 : K ≤ 8
  ha : ∀ i < n, ∀ j < k + t, a i j = 0 ∨ a i j = 1 ∨ a i j = 2 ∨ a i j = K
  haK : ∀ i < n, ∀ s < t, a i (k + s) ≠ K
  hacol : ∀ j < k, ∃ i < n, a i j = K
  hb0 : ∀ i < n, ∀ j < k + t, 0 ≤ b i j
  hb8 : ∀ i < n, ∀ j < k + t, b i j ≤ 8
  hbrow : ∀ i < n, 1 ≤ ∑ j ∈ range (k + t), b i j
  hX0 : ∀ r, 0 ≤ X r
  hY0 : ∀ c, 0 ≤ Y c
  hXs : ∑ j ∈ range k, (X (2*j) + X (2*j+1)) + ∑ i ∈ range n, X (2*k+i) = 1
  hYs : ∑ j ∈ range k, (Y (3*j) + Y (3*j+1) + Y (3*j+2)) + ∑ s ∈ range t, Y (3*k+s) = 1
  hε0 : 0 ≤ ε
  hε : ε * (N:ℝ) ^ 2 * 240 < 1
  hu0 : ∀ j < k, u (2*j) = 2 * Y (3*j) + Y (3*j+2)
  hu1 : ∀ j < k, u (2*j+1) = Y (3*j+1) + Y (3*j+2)
  hue : ∀ i < n, u (2*k+i) = ∑ j ∈ range k, (enc K (a i j) 0 * Y (3*j) +
      enc K (a i j) 1 * Y (3*j+1)) + ∑ s ∈ range t, a i (k+s) * Y (3*k+s)
  hv0 : ∀ j < k, v (3*j) = X (2*j+1)
  hv1 : ∀ j < k, v (3*j+1) = X (2*j)
  hv2 : ∀ j < k, v (3*j+2) = ∑ i ∈ range n, X (2*k+i) * b i j
  hve : ∀ s < t, v (3*k+s) = ∑ i ∈ range n, X (2*k+i) * b i (k+s)
  hR : ∀ r < 2*k+n, 0 < X r → ∀ r' < 2*k+n, u r' ≤ u r + ε
  hC : ∀ c < 3*k+t, 0 < Y c → ∀ c' < 3*k+t, v c' ≤ v c + ε

/-- the kept part of `y′` (blocks with `P(CB^j_1) ≥ 11ε`) -/
noncomputable def yp (ε : ℝ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 11 * ε ≤ Y (3*j) + Y (3*j+1) then Y (3*j) else 0

/-- `y′` as a function of a natural index -/
noncomputable def ypre (ε : ℝ) (k : ℕ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < k then yp ε Y j else Y (3*k + (j - k))

namespace Hyp

variable {n k t N : ℕ} {K ε : ℝ} {a b : ℕ → ℕ → ℝ} {X Y u v : ℕ → ℝ}
variable (h : Hyp n k t N K ε a b X Y u v)
include h

lemma kt_pos : 1 ≤ k + t := by
  by_contra hc; push Not at hc
  have hk : k = 0 := by omega
  have ht : t = 0 := by omega
  have := h.hYs; simp [hk, ht] at this

lemma one_le_N : (1:ℝ) ≤ N := by
  have := h.kt_pos; have := h.hN2
  exact_mod_cast (show 1 ≤ N by omega)

lemma epsN : ε * N * 240 < 1 := by
  have h1 := h.one_le_N; have := h.hε; have := h.hε0
  nlinarith

lemma eps_le : ε ≤ ε * N := by
  have h1 := h.one_le_N; have := h.hε0; nlinarith

lemma sum_v : 1 ≤ ∑ c ∈ range (3*k+t), v c := by
  rw [sum3]
  have e1 : ∑ j ∈ range k, (v (3*j) + v (3*j+1) + v (3*j+2)) = ∑ j ∈ range k, (X (2*j) + X (2*j+1))
      + ∑ j ∈ range k, ∑ i ∈ range n, X (2*k+i) * b i j := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj; rw [h.hv0 j hj, h.hv1 j hj, h.hv2 j hj]; ring
  have e2 : ∑ s ∈ range t, v (3*k+s) = ∑ s ∈ range t, ∑ i ∈ range n, X (2*k+i) * b i (k+s) :=
    sum_congr rfl fun s hs => h.hve s (mem_range.1 hs)
  have e3 : ∑ j ∈ range k, ∑ i ∈ range n, X (2*k+i) * b i j +
      ∑ s ∈ range t, ∑ i ∈ range n, X (2*k+i) * b i (k+s) =
      ∑ i ∈ range n, X (2*k+i) * ∑ j ∈ range (k+t), b i j := by
    rw [Finset.sum_comm (s := range k), Finset.sum_comm (s := range t), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_add, mul_add, mul_sum, mul_sum]
  have e4 : ∑ i ∈ range n, X (2*k+i) ≤ ∑ i ∈ range n, X (2*k+i) * ∑ j ∈ range (k+t), b i j :=
    sum_le_sum fun i hi => by
      have := h.hbrow i (mem_range.1 hi); have := h.hX0 (2*k+i); nlinarith
  rw [e1, e2]; linarith [h.hXs]

lemma vlow : ∃ c < 3*k+t, 1 ≤ 3 * N * v c := by
  by_contra hc; push Not at hc
  have hkt := h.kt_pos
  have hL : ((3*k+t : ℕ) : ℝ) ≤ 3 * N := by
    have := h.hN2; exact_mod_cast (show 3*k+t ≤ 3*N by omega)
  have : ∑ c ∈ range (3*k+t), 3 * (N:ℝ) * v c < ∑ c ∈ range (3*k+t), 1 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun c hc' => hc c (mem_range.1 hc')
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  have := h.sum_v; have := h.one_le_N
  nlinarith

lemma vsupp (c : ℕ) (hc : c < 3*k+t) (hY : 0 < Y c) : 1 ≤ 3 * N * v c + 3 * (ε * N) := by
  obtain ⟨c0, hc0, h0⟩ := h.vlow
  have := h.hC c hc hY c0 hc0
  have := h.one_le_N
  nlinarith

lemma L12 {j : ℕ} (hj : j < k) (hP : 0 < Y (3*j) + Y (3*j+1)) : 0 < X (2*j) + X (2*j+1) := by
  by_contra hc; push Not at hc
  have h0 := h.hX0 (2*j); have h1 := h.hX0 (2*j+1)
  have hv0 : v (3*j) = 0 := by rw [h.hv0 j hj]; linarith
  have hv1 : v (3*j+1) = 0 := by rw [h.hv1 j hj]; linarith
  have e := h.epsN
  rcases lt_or_ge 0 (Y (3*j)) with hy | hy
  · have := h.vsupp (3*j) (by omega) hy; rw [hv0] at this; linarith
  · have hy1 : 0 < Y (3*j+1) := by linarith [h.hY0 (3*j)]
    have := h.vsupp (3*j+1) (by omega) hy1; rw [hv1] at this; linarith

lemma L13a {j : ℕ} (hj : j < k) : Y (3*j+1) ≤ 2 * Y (3*j) + 3 * ε := by
  by_contra hc; push Not at hc
  have e := h.epsN; have := h.hε0
  have hx : X (2*j) = 0 := by
    by_contra hx
    have hx' : 0 < X (2*j) := lt_of_le_of_ne (h.hX0 _) (Ne.symm hx)
    have := h.hR (2*j) (by omega) hx' (2*j+1) (by omega)
    rw [h.hu0 j hj, h.hu1 j hj] at this; linarith
  have hy1 : 0 < Y (3*j+1) := by linarith [h.hY0 (3*j)]
  have := h.vsupp (3*j+1) (by omega) hy1
  rw [h.hv1 j hj, hx] at this; linarith

lemma L13b {j : ℕ} (hj : j < k) : 2 * Y (3*j) ≤ Y (3*j+1) + 3 * ε := by
  by_contra hc; push Not at hc
  have e := h.epsN; have := h.hε0
  have hx : X (2*j+1) = 0 := by
    by_contra hx
    have hx' : 0 < X (2*j+1) := lt_of_le_of_ne (h.hX0 _) (Ne.symm hx)
    have := h.hR (2*j+1) (by omega) hx' (2*j) (by omega)
    rw [h.hu0 j hj, h.hu1 j hj] at this; linarith
  have hy1 : 0 < Y (3*j) := by linarith [h.hY0 (3*j+1)]
  have := h.vsupp (3*j) (by omega) hy1
  rw [h.hv0 j hj, hx] at this; linarith

lemma ue_term_nonneg (i : ℕ) (hi : i < n) (j : ℕ) :
    0 ≤ enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1) := by
  obtain ⟨h1, -, h3, -⟩ := enc_bd K (a i j) h.hK4
  have := h.hY0 (3*j); have := h.hY0 (3*j+1); positivity

lemma a_nonneg (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < k + t) : 0 ≤ a i j := by
  rcases h.ha i hi j hj with e | e | e | e <;> rw [e] <;> linarith [h.hK4]

lemma ue_ge (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < k) :
    enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1) ≤ u (2*k+i) := by
  rw [h.hue i hi]
  have h1 : enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1) ≤
      ∑ j' ∈ range k, (enc K (a i j') 0 * Y (3*j') + enc K (a i j') 1 * Y (3*j'+1)) :=
    single_le_sum (f := fun j' => enc K (a i j') 0 * Y (3*j') + enc K (a i j') 1 * Y (3*j'+1))
      (fun j' _ => h.ue_term_nonneg i hi j') (mem_range.2 hj)
  have h2 : 0 ≤ ∑ s ∈ range t, a i (k+s) * Y (3*k+s) :=
    sum_nonneg fun s hs => mul_nonneg (h.a_nonneg i hi (k+s) (by have := mem_range.1 hs; omega))
      (h.hY0 _)
  linarith

lemma L14 {j : ℕ} (hj : j < k) (hQ : 0 < X (2*j) + X (2*j+1)) (hP : 0 < Y (3*j) + Y (3*j+1))
    (h11 : 11 * ε ≤ Y (3*j) + Y (3*j+1)) : 0 < Y (3*j+2) := by
  by_contra hc; push Not at hc
  have h2 : Y (3*j+2) = 0 := le_antisymm hc (h.hY0 _)
  obtain ⟨i, hi, hai⟩ := h.hacol j hj
  have la := h.L13a hj; have lb := h.L13b hj
  have hu0 := h.hu0 j hj; have hu1 := h.hu1 j hj
  have hue := h.ue_ge i hi j hj
  have e0 : enc K K 0 = 0 := by rw [enc_K, if_neg (by norm_num)]
  have e1 : enc K K 1 = K / 2 := by rw [enc_K, if_pos rfl]
  rw [hai, e0, e1, zero_mul, zero_add] at hue
  have hK := h.hK4
  have hy1 := h.hY0 (3*j+1); have hy0 := h.hY0 (3*j)
  have hm : 2 * Y (3*j+1) ≤ K / 2 * Y (3*j+1) := by nlinarith
  have := h.hε0
  have hx0 : X (2*j) = 0 := by
    by_contra hx
    have hx' : 0 < X (2*j) := lt_of_le_of_ne (h.hX0 _) (Ne.symm hx)
    have := h.hR (2*j) (by omega) hx' (2*k+i) (by omega)
    linarith
  have hx1 : X (2*j+1) = 0 := by
    by_contra hx
    have hx' : 0 < X (2*j+1) := lt_of_le_of_ne (h.hX0 _) (Ne.symm hx)
    have := h.hR (2*j+1) (by omega) hx' (2*k+i) (by omega)
    linarith
  linarith

/-- `E = P(RB_e)` -/
lemma vB_le (j : ℕ) (hj : j < k + t) :
    ∑ i ∈ range n, X (2*k+i) * b i j ≤ 8 * ∑ i ∈ range n, X (2*k+i) := by
  rw [mul_sum]; refine sum_le_sum fun i hi => ?_
  have := h.hb8 i (mem_range.1 hi) j hj; have := h.hX0 (2*k+i); nlinarith

lemma L15 {j : ℕ} (hj : j < k) (hP2 : 0 < Y (3*j+2)) :
    1 ≤ 48 * N * ∑ i ∈ range n, X (2*k+i) := by
  have := h.vsupp (3*j+2) (by omega) hP2
  rw [h.hv2 j hj] at this
  have hb := h.vB_le j (by omega)
  have e := h.epsN; have hN := h.one_le_N
  nlinarith

lemma L16 : 1 ≤ 48 * N * ∑ i ∈ range n, X (2*k+i) := by
  by_contra hc; push Not at hc
  have e := h.epsN; have hN := h.one_le_N; have := h.hε0
  have hD : ∀ s < t, Y (3*k+s) = 0 := by
    intro s hs; by_contra hy
    have hy' : 0 < Y (3*k+s) := lt_of_le_of_ne (h.hY0 _) (Ne.symm hy)
    have := h.vsupp (3*k+s) (by omega) hy'
    rw [h.hve s hs] at this
    have hb := h.vB_le (k+s) (by omega)
    nlinarith
  have hP2 : ∀ j < k, Y (3*j+2) = 0 := by
    intro j hj; by_contra hy
    have hy' : 0 < Y (3*j+2) := lt_of_le_of_ne (h.hY0 _) (Ne.symm hy)
    have := h.L15 hj hy'; linarith
  have hs : ∑ j ∈ range k, (Y (3*j) + Y (3*j+1)) = 1 := by
    have := h.hYs
    rw [sum_eq_zero (fun s hs => hD s (mem_range.1 hs)), add_zero] at this
    rw [← this]; refine sum_congr rfl fun j hj => ?_; rw [hP2 j (mem_range.1 hj)]; ring
  obtain ⟨j, hj, hjP⟩ := pigeon (fun j => Y (3*j) + Y (3*j+1)) k 1 one_pos hs.ge
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by have := h.hN2; omega)
  have hP0 : 0 ≤ Y (3*j) + Y (3*j+1) := by linarith [h.hY0 (3*j), h.hY0 (3*j+1)]
  have hNP : 1 ≤ N * (Y (3*j) + Y (3*j+1)) := by
    nlinarith
  have hPpos : 0 < Y (3*j) + Y (3*j+1) := by
    by_contra hz; push Not at hz; nlinarith
  have h11 : 11 * ε ≤ Y (3*j) + Y (3*j+1) := by nlinarith
  have := h.L14 hj (h.L12 hj hPpos) hPpos h11
  rw [hP2 j hj] at this; exact lt_irrefl _ this

lemma E_pos : 0 < ∑ i ∈ range n, X (2*k+i) := by
  have := h.L16
  by_contra hc; push Not at hc
  have : 0 ≤ (N:ℝ) := by linarith [h.one_le_N]
  nlinarith

lemma ue_le (i : ℕ) (hi : i < n) :
    u (2*k+i) ≤ 4 * (∑ j ∈ range k, (Y (3*j) + Y (3*j+1)) + ∑ s ∈ range t, Y (3*k+s)) := by
  rw [h.hue i hi, mul_add, mul_sum, mul_sum]
  have hK := h.hK4; have hK8 := h.hK8
  refine add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun s hs => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := enc_bd K (a i j) h.hK4
    have := h.hY0 (3*j); have := h.hY0 (3*j+1)
    nlinarith
  · have hs' := mem_range.1 hs
    have ha := h.ha i hi (k+s) (by omega); have haK := h.haK i hi s hs'
    have : a i (k+s) ≤ 4 := by
      rcases ha with e | e | e | e
      · rw [e]; norm_num
      · rw [e]; norm_num
      · rw [e]; norm_num
      · exact absurd e haK
    have := h.a_nonneg i hi (k+s) (by omega); have := h.hY0 (3*k+s)
    nlinarith

/-- `S := ∑_{j<k} P(CB^j_1) + ∑_{s<t} y*_{3k+s}` -/
lemma L17 : 1 ≤ 8 * N * (∑ j ∈ range k, (Y (3*j) + Y (3*j+1)) + ∑ s ∈ range t, Y (3*k+s)) := by
  set S := ∑ j ∈ range k, (Y (3*j) + Y (3*j+1)) + ∑ s ∈ range t, Y (3*k+s) with hS
  by_contra hc; push Not at hc
  have e := h.epsN; have hN := h.one_le_N; have := h.hε0
  have hS0 : 0 ≤ S := add_nonneg (sum_nonneg fun j _ => add_nonneg (h.hY0 _) (h.hY0 _))
    (sum_nonneg fun s _ => h.hY0 _)
  have hS1 : S ≤ N * S := by nlinarith
  have hP2 : ∑ j ∈ range k, Y (3*j+2) = 1 - S := by
    have := h.hYs
    have e1 : ∑ j ∈ range k, (Y (3*j) + Y (3*j+1) + Y (3*j+2)) =
        ∑ j ∈ range k, (Y (3*j) + Y (3*j+1)) + ∑ j ∈ range k, Y (3*j+2) := by
      rw [← sum_add_distrib]
    rw [hS]; linarith
  have hU : 2 * (1 - S) ≤ ∑ j ∈ range k, (u (2*j) + u (2*j+1)) := by
    rw [← hP2, mul_sum]; refine sum_le_sum fun j hj => ?_
    rw [h.hu0 j (mem_range.1 hj), h.hu1 j (mem_range.1 hj)]
    linarith [h.hY0 (3*j), h.hY0 (3*j+1)]
  obtain ⟨j, hj, hjU⟩ := pigeon (fun j => u (2*j) + u (2*j+1)) k (2 * (1 - S)) (by nlinarith) hU
  obtain ⟨i, hi, hX⟩ := exists_pos_of_sum (fun i => X (2*k+i)) n h.E_pos
  have r0 := h.hR (2*k+i) (by omega) hX (2*j) (by omega)
  have r1 := h.hR (2*k+i) (by omega) hX (2*j+1) (by omega)
  have hue := h.ue_le i hi
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by have := h.hN2; omega)
  have hU0 : 0 ≤ u (2*j) + u (2*j+1) := by
    rw [h.hu0 j hj, h.hu1 j hj]; linarith [h.hY0 (3*j), h.hY0 (3*j+1), h.hY0 (3*j+2)]
  have m1 : (k:ℝ) * (u (2*j) + u (2*j+1)) ≤ N * (u (2*j) + u (2*j+1)) :=
    mul_le_mul_of_nonneg_right hkN hU0
  have m2 : (N:ℝ) * (u (2*j) + u (2*j+1)) ≤ N * (8 * S + 2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

lemma yp_nonneg (j : ℕ) : 0 ≤ yp ε Y j := by
  unfold yp; split_ifs
  · exact h.hY0 _
  · exact le_rfl

lemma yp_ge {j : ℕ} (hj : j < k) : Y (3*j) + Y (3*j+1) - 11 * ε ≤ 3 * yp ε Y j := by
  unfold yp; split_ifs with hk
  · have := h.L13a hj; have := h.hε0; linarith
  · push Not at hk; linarith

/-- `T := ∑ y′` -/
lemma L18 : 1 ≤ 45 * N * (∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (3*k+s)) := by
  have h17 := h.L17
  have e2 := h.hε; have hN := h.one_le_N; have := h.hε0
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by have := h.hN2; omega)
  set S := ∑ j ∈ range k, (Y (3*j) + Y (3*j+1)) + ∑ s ∈ range t, Y (3*k+s)
  set T := ∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (3*k+s)
  have h1 : S - 11 * k * ε ≤ 3 * T := by
    have : ∑ j ∈ range k, (Y (3*j) + Y (3*j+1) - 11 * ε) ≤ ∑ j ∈ range k, 3 * yp ε Y j :=
      sum_le_sum fun j hj => h.yp_ge (mem_range.1 hj)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at this
    have : 0 ≤ ∑ s ∈ range t, Y (3*k+s) := sum_nonneg fun s _ => h.hY0 _
    simp only [S, T]; nlinarith
  have h2 : (k:ℝ) * ε ≤ N * ε := mul_le_mul_of_nonneg_right hkN this
  have h3 : (N:ℝ) * (S - 11 * k * ε) ≤ N * (3 * T) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : (N:ℝ) * (k * ε) ≤ N * (N * ε) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma T_pos : 0 < ∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (3*k+s) := by
  have := h.L18; have hN := h.one_le_N
  by_contra hc; push Not at hc; nlinarith

omit h in
lemma ypre_lt {j : ℕ} (hj : j < k) : ypre ε k Y j = yp ε Y j := by
  unfold ypre; rw [if_pos hj]

omit h in
lemma ypre_ge (s : ℕ) : ypre ε k Y (k + s) = Y (3*k+s) := by
  unfold ypre; rw [if_neg (by omega)]; congr 2; omega

lemma ypre_sum : ∑ j ∈ range (k+t), ypre ε k Y j =
    ∑ j ∈ range k, yp ε Y j + ∑ s ∈ range t, Y (3*k+s) := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun j hj => Hyp.ypre_lt (mem_range.1 hj)
  · exact sum_congr rfl fun s _ => Hyp.ypre_ge (k := k) s

/-- Lemma 19 (before dividing by `P(RB_e)`) -/
lemma L19 {j : ℕ} (hj : j < k + t) (hy : 0 < ypre ε k Y j) {j' : ℕ} (hj' : j' < k + t) :
    ∑ i ∈ range n, X (2*k+i) * b i j' ≤ ∑ i ∈ range n, X (2*k+i) * b i j + ε := by
  -- the column of `B′` carrying column `j` of `B`
  have hcol : ∀ j < k + t, ∃ c < 3*k+t, v c = ∑ i ∈ range n, X (2*k+i) * b i j ∧
      (0 < ypre ε k Y j → 0 < Y c) := by
    intro j hj
    by_cases hjk : j < k
    · refine ⟨3*j+2, by omega, h.hv2 j hjk, fun hy => ?_⟩
      rw [Hyp.ypre_lt hjk] at hy
      unfold yp at hy
      split_ifs at hy with h11
      · have hP : 0 < Y (3*j) + Y (3*j+1) := by linarith [h.hY0 (3*j+1)]
        exact h.L14 hjk (h.L12 hjk hP) hP h11
      · exact absurd hy (lt_irrefl _)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjk)
      refine ⟨3*k+s, by omega, h.hve s (by omega), fun hy => ?_⟩
      rwa [Hyp.ypre_ge (k := k) s] at hy
  obtain ⟨c, hc, hvc, hyc⟩ := hcol j hj
  obtain ⟨c', hc', hvc', -⟩ := hcol j' hj'
  have := h.hC c hc (hyc hy) c' hc'
  rw [hvc, hvc'] at this; exact this

lemma d_bd (i : ℕ) (hi : i < n) {j : ℕ} (hj : j < k) :
    |enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1) - a i j * yp ε Y j| ≤ 44 * ε := by
  have hK := h.hK4; have hK8 := h.hK8; have := h.hε0
  have y0 := h.hY0 (3*j); have y1 := h.hY0 (3*j+1)
  rw [abs_le]
  unfold yp; split_ifs with h11
  · have la := h.L13a hj; have lb := h.L13b hj
    rcases h.ha i hi j (by omega) with e | e | e | e <;> rw [e]
    · rw [enc_0 K hK, enc_0 K hK]; constructor <;> linarith
    · rw [enc_1 K hK, enc_1 K hK, if_pos rfl, if_neg (by norm_num)]; constructor <;> linarith
    · rw [enc_2 K hK, enc_2 K hK, if_neg (by norm_num), if_pos rfl]; constructor <;> linarith
    · rw [enc_K, enc_K, if_neg (by norm_num), if_pos rfl]
      constructor <;> nlinarith
  · push Not at h11
    obtain ⟨h1, h2, h3, h4⟩ := enc_bd K (a i j) h.hK4
    constructor <;> nlinarith

lemma ue_rowA (i : ℕ) (hi : i < n) :
    |u (2*k+i) - ∑ j ∈ range (k+t), a i j * ypre ε k Y j| ≤ 44 * N * ε := by
  rw [h.hue i hi, sum_range_add]
  have e1 : ∑ s ∈ range t, a i (k + s) * ypre ε k Y (k + s) = ∑ s ∈ range t, a i (k+s) * Y (3*k+s) :=
    sum_congr rfl fun s _ => by rw [Hyp.ypre_ge (k := k) s]
  have e2 : ∑ j ∈ range k, a i j * ypre ε k Y j = ∑ j ∈ range k, a i j * yp ε Y j :=
    sum_congr rfl fun j hj => by rw [Hyp.ypre_lt (mem_range.1 hj)]
  rw [e1, e2]
  have : ∑ j ∈ range k, (enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1)) +
      ∑ s ∈ range t, a i (k+s) * Y (3*k+s) -
      (∑ j ∈ range k, a i j * yp ε Y j + ∑ s ∈ range t, a i (k+s) * Y (3*k+s)) =
      ∑ j ∈ range k, (enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1) - a i j * yp ε Y j) := by
    rw [sum_sub_distrib]; ring
  rw [this]
  calc _ ≤ ∑ j ∈ range k, |enc K (a i j) 0 * Y (3*j) + enc K (a i j) 1 * Y (3*j+1) - a i j * yp ε Y j| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range k, 44 * ε := sum_le_sum fun j hj => h.d_bd i hi (mem_range.1 hj)
    _ = 44 * k * ε := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 44 * N * ε := by
      have hkN : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by have := h.hN2; omega)
      have := h.hε0; nlinarith

/-- Lemma 20 (before dividing by `∑ y′`) -/
lemma L20 {i : ℕ} (hi : i < n) (hx : 0 < X (2*k+i)) {i' : ℕ} (hi' : i' < n) :
    ∑ j ∈ range (k+t), a i' j * ypre ε k Y j ≤ ∑ j ∈ range (k+t), a i j * ypre ε k Y j + 89 * N * ε := by
  have h1 := h.ue_rowA i hi; have h2 := h.ue_rowA i' hi'
  have := h.hR (2*k+i) (by omega) hx (2*k+i') (by omega)
  rw [abs_le] at h1 h2
  have := h.eps_le
  linarith [h1.1, h1.2, h2.1, h2.2]

end Hyp

end SparseWinLose.T3Pf



open Finset

namespace SparseWinLose.T3Pf

open TypeOne

/-- `simA` with natural-number indices -/
noncomputable def sA (K : ℝ) (k : ℕ) (a : ℕ → ℕ → ℝ) (r c : ℕ) : ℝ :=
  if r < 2 * k then
    (if c < 3 * k ∧ c / 3 = r / 2 then
      (if c % 3 = 2 then 1 else S (r % 2) (c % 3))
    else 0)
  else if c < 3 * k then
    (if c % 3 = 2 then 0 else enc K (a (r - 2 * k) (c / 3)) (c % 3))
  else a (r - 2 * k) (k + (c - 3 * k))

/-- `simB` with natural-number indices -/
noncomputable def sB (k : ℕ) (b : ℕ → ℕ → ℝ) (r c : ℕ) : ℝ :=
  if r < 2 * k then
    (if c < 3 * k ∧ c / 3 = r / 2 ∧ c % 3 ≠ 2 then T (r % 2) (c % 3)
    else 0)
  else if c < 3 * k then
    (if c % 3 = 2 then b (r - 2 * k) (c / 3) else 0)
  else b (r - 2 * k) (k + (c - 3 * k))

lemma simA_eq {n m : ℕ} (K : ℝ) (k : ℕ) (A : Fin n → Fin m → ℝ) (r : Fin (2*k+n))
    (c : Fin (3*k+(m-k))) : simA K k A r c = sA K k (getE A) r c := rfl

lemma simB_eq {n m : ℕ} (k : ℕ) (B : Fin n → Fin m → ℝ) (r : Fin (2*k+n))
    (c : Fin (3*k+(m-k))) : simB k B r c = sB k (getE B) r c := rfl

section pointwise
variable (K : ℝ) (k : ℕ) (a : ℕ → ℕ → ℝ)

lemma sA_blk {j' e j f : ℕ} (hj' : j' < k) (he : e < 2) (hj : j < k) (hf : f < 3) :
    sA K k a (2*j'+e) (3*j+f) = if j = j' then (if f = 2 then 1 else S e f) else 0 := by
  unfold sA
  have h1 : 2*j'+e < 2*k := by omega
  have h2 : 3*j+f < 3*k := by omega
  have h3 : (3*j+f)/3 = j := by omega
  have h4 : (2*j'+e)/2 = j' := by omega
  have h5 : (3*j+f)%3 = f := by omega
  have h6 : (2*j'+e)%2 = e := by omega
  rw [if_pos h1, h3, h4, h5, h6]
  by_cases hjj : j = j'
  · rw [if_pos ⟨h2, hjj⟩, if_pos hjj]
  · rw [if_neg (fun h => hjj h.2), if_neg hjj]

lemma sA_blk_e {j' e s : ℕ} (hj' : j' < k) (he : e < 2) :
    sA K k a (2*j'+e) (3*k+s) = 0 := by
  unfold sA
  rw [if_pos (by omega), if_neg (by omega)]

lemma sA_e_blk {i j f : ℕ} (hj : j < k) (hf : f < 3) :
    sA K k a (2*k+i) (3*j+f) = if f = 2 then 0 else enc K (a i j) f := by
  unfold sA
  rw [if_neg (by omega), if_pos (by omega)]
  have h3 : (3*j+f)/3 = j := by omega
  have h5 : (3*j+f)%3 = f := by omega
  have h7 : 2*k+i-2*k = i := by omega
  rw [h3, h5, h7]

lemma sA_e_e (i s : ℕ) : sA K k a (2*k+i) (3*k+s) = a i (k+s) := by
  unfold sA
  rw [if_neg (by omega), if_neg (by omega)]
  have h7 : 2*k+i-2*k = i := by omega
  have h8 : 3*k+s-3*k = s := by omega
  rw [h7, h8]

lemma sB_blk {j' e j f : ℕ} (hj' : j' < k) (he : e < 2) (hj : j < k) (hf : f < 3) :
    sB k a (2*j'+e) (3*j+f) = if j = j' ∧ f ≠ 2 then T e f else 0 := by
  unfold sB
  have h1 : 2*j'+e < 2*k := by omega
  have h2 : 3*j+f < 3*k := by omega
  have h3 : (3*j+f)/3 = j := by omega
  have h4 : (2*j'+e)/2 = j' := by omega
  have h5 : (3*j+f)%3 = f := by omega
  have h6 : (2*j'+e)%2 = e := by omega
  rw [if_pos h1, h3, h4, h5, h6]
  by_cases hjj : j = j' ∧ f ≠ 2
  · rw [if_pos ⟨h2, hjj.1, hjj.2⟩, if_pos hjj]
  · rw [if_neg (fun h => hjj ⟨h.2.1, h.2.2⟩), if_neg hjj]

lemma sB_blk_e {j' e s : ℕ} (hj' : j' < k) (he : e < 2) :
    sB k a (2*j'+e) (3*k+s) = 0 := by
  unfold sB
  rw [if_pos (by omega), if_neg (by omega)]

lemma sB_e_blk {i j f : ℕ} (hj : j < k) (hf : f < 3) :
    sB k a (2*k+i) (3*j+f) = if f = 2 then a i j else 0 := by
  unfold sB
  rw [if_neg (by omega), if_pos (by omega)]
  have h3 : (3*j+f)/3 = j := by omega
  have h5 : (3*j+f)%3 = f := by omega
  have h7 : 2*k+i-2*k = i := by omega
  rw [h3, h5, h7]

lemma sB_e_e (i s : ℕ) : sB k a (2*k+i) (3*k+s) = a i (k+s) := by
  unfold sB
  rw [if_neg (by omega), if_neg (by omega)]
  have h7 : 2*k+i-2*k = i := by omega
  have h8 : 3*k+s-3*k = s := by omega
  rw [h7, h8]

end pointwise

section closed
variable (K : ℝ) (k n t : ℕ) (a b : ℕ → ℕ → ℝ) (X Y : ℕ → ℝ)

/-- row payoff of `A′` against `y*` -/
noncomputable def uF (r : ℕ) : ℝ := ∑ c ∈ range (3*k+t), sA K k a r c * Y c

/-- column payoff of `B′` against `x*` -/
noncomputable def vF (c : ℕ) : ℝ := ∑ r ∈ range (2*k+n), X r * sB k b r c

lemma uF_blk {j' e : ℕ} (hj' : j' < k) (he : e < 2) :
    uF K k t a Y (2*j'+e) = S e 0 * Y (3*j') + S e 1 * Y (3*j'+1) + Y (3*j'+2) := by
  unfold uF; rw [sum3]
  rw [sum_eq_zero (s := range t) (fun s _ => by rw [sA_blk_e K k a hj' he, zero_mul]), add_zero]
  rw [sum_congr rfl (g := fun j => if j' = j then
      (S e 0 * Y (3*j') + S e 1 * Y (3*j'+1) + Y (3*j'+2)) else 0)]
  · rw [sum_ite_eq, if_pos (mem_range.2 hj')]
  · intro j hj
    have hj := mem_range.1 hj
    have e0 := sA_blk K k a hj' he hj (show 0 < 3 by norm_num)
    have e1 := sA_blk K k a hj' he hj (show 1 < 3 by norm_num)
    have e2 := sA_blk K k a hj' he hj (show 2 < 3 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2]
    by_cases hjj : j = j'
    · subst hjj; simp
    · rw [if_neg hjj, if_neg hjj, if_neg hjj, if_neg (Ne.symm hjj)]; ring

lemma uF_e {i : ℕ} : uF K k t a Y (2*k+i) = ∑ j ∈ range k, (enc K (a i j) 0 * Y (3*j) +
      enc K (a i j) 1 * Y (3*j+1)) + ∑ s ∈ range t, a i (k+s) * Y (3*k+s) := by
  unfold uF; rw [sum3]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have e0 := sA_e_blk K k a (i := i) hj (show 0 < 3 by norm_num)
    have e1 := sA_e_blk K k a (i := i) hj (show 1 < 3 by norm_num)
    have e2 := sA_e_blk K k a (i := i) hj (show 2 < 3 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2]; simp
  · exact sum_congr rfl fun s _ => by rw [sA_e_e]

lemma vF_blk {j f : ℕ} (hj : j < k) (hf : f < 2) :
    vF k n b X (3*j+f) = X (2*j) * T 0 f + X (2*j+1) * T 1 f := by
  unfold vF; rw [sum2]
  rw [sum_eq_zero (s := range n) (fun i _ => by
    rw [sB_e_blk k b hj (by omega), if_neg (by omega), mul_zero]), add_zero]
  rw [sum_congr rfl (g := fun j' => if j = j' then (X (2*j) * T 0 f + X (2*j+1) * T 1 f) else 0)]
  · rw [sum_ite_eq, if_pos (mem_range.2 hj)]
  · intro j' hj'
    have hj' := mem_range.1 hj'
    have e0 := sB_blk k b hj' (show 0 < 2 by norm_num) hj (show f < 3 by omega)
    have e1 := sB_blk k b hj' (show 1 < 2 by norm_num) hj (show f < 3 by omega)
    simp only [Nat.add_zero] at e0
    rw [e0, e1]
    by_cases hjj : j = j'
    · subst hjj; rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩, if_pos rfl]
    · rw [if_neg (fun h => hjj h.1), if_neg (fun h => hjj h.1), if_neg hjj]; ring

lemma vF_blk2 {j : ℕ} (hj : j < k) :
    vF k n b X (3*j+2) = ∑ i ∈ range n, X (2*k+i) * b i j := by
  unfold vF; rw [sum2]
  rw [sum_eq_zero (s := range k) (fun j' hj' => by
    have hj' := mem_range.1 hj'
    have e0 := sB_blk k b hj' (show 0 < 2 by norm_num) hj (show 2 < 3 by norm_num)
    have e1 := sB_blk k b hj' (show 1 < 2 by norm_num) hj (show 2 < 3 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, if_neg (fun h => h.2 rfl), if_neg (fun h => h.2 rfl)]
    ring), zero_add]
  exact sum_congr rfl fun i _ => by rw [sB_e_blk k b hj (by norm_num), if_pos rfl]

lemma vF_e {s : ℕ} :
    vF k n b X (3*k+s) = ∑ i ∈ range n, X (2*k+i) * b i (k+s) := by
  unfold vF; rw [sum2]
  rw [sum_eq_zero (s := range k) (fun j' hj' => by
    have hj' := mem_range.1 hj'
    have e0 := sB_blk_e k b (s := s) hj' (show 0 < 2 by norm_num)
    have e1 := sB_blk_e k b (s := s) hj' (show 1 < 2 by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1]; ring), zero_add]
  exact sum_congr rfl fun i _ => by rw [sB_e_e]

end closed


section main

lemma payoff_row' {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    payoff M x y = ∑ i, x i * ∑ j, M i j * y j := by
  unfold payoff; refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_; ring

lemma payoff_col' {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    payoff M x y = ∑ j, y j * ∑ i, x i * M i j := by
  unfold payoff; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_; ring

lemma sum_single_mul' {L : ℕ} (i : Fin L) (f : Fin L → ℝ) :
    ∑ i', (Pi.single i (1:ℝ) : Fin L → ℝ) i' * f i' = f i := by
  rw [sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp

lemma avg_le' {L : ℕ} (x' : Fin L → ℝ) (hx' : x' ∈ stdSimplex ℝ (Fin L)) (f : Fin L → ℝ) (c : ℝ)
    (h : ∀ i, f i ≤ c) : ∑ i, x' i * f i ≤ c := by
  calc ∑ i, x' i * f i ≤ ∑ i, x' i * c :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx'.1 i)
    _ = c := by rw [← sum_mul, hx'.2, one_mul]

lemma getV_fin {L : ℕ} (v : Fin L → ℝ) (i : Fin L) : getV v i.val = v i := by
  unfold getV; rw [dif_pos i.isLt]

lemma getE_fin {n m : ℕ} (M : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    getE M i.val j.val = M i j := by
  unfold getE; rw [dif_pos ⟨i.isLt, j.isLt⟩]

lemma sum_fin_range {L : ℕ} (v : Fin L → ℝ) : ∑ i, v i = ∑ i ∈ range L, getV v i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => getV v i)]
  exact sum_congr rfl fun i _ => (getV_fin v i).symm

lemma getV_nonneg {L : ℕ} (v : Fin L → ℝ) (h : ∀ i, 0 ≤ v i) (i : ℕ) : 0 ≤ getV v i := by
  unfold getV; split_ifs
  · exact h _
  · exact le_rfl

lemma renorm_mem' {L : ℕ} (v : Fin L → ℝ) (h0 : ∀ i, 0 ≤ v i) (hs : 0 < ∑ i, v i) :
    renorm v ∈ stdSimplex ℝ (Fin L) := by
  refine ⟨fun i => div_nonneg (h0 i) hs.le, ?_⟩
  unfold renorm; rw [← sum_div, div_self hs.ne']

lemma vals_re {n m : ℕ} {A B : Fin n → Fin m → ℝ} (h : IsReBimatrixGame A B) :
    (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2 ∨ A i j = 8) ∧
    (∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = 2 ∨ B i j = 8) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have := h.1.1 i j; simpa using this
  · have := h.2.1 j i; simpa [tr] using this

lemma vals_s1 {n m : ℕ} {A B : Fin n → Fin m → ℝ} (h : IsStage1Game A B) :
    (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2 ∨ A i j = 4) ∧
    (∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = 2 ∨ B i j = 4) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rcases h.1.1 j with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · have := h1 i; simp at this; tauto
    · have := h1 i; simp at this; tauto
  · rcases h.2.1 i with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · have := h1 j; simp [tr] at this; tauto
    · have := h1 j; simp [tr] at this; tauto

theorem main : ∃ C : ℝ, ∀ (n m k : ℕ) (K : ℝ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (2 * k + n) → ℝ) (ys : Fin (3 * k + (m - k)) → ℝ),
      ((K = 8 ∧ n = m ∧ IsReBimatrixGame A B) ∨ (K = 4 ∧ IsStage1Game A B)) →
      TypeOne.KColsFirst K k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (240 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeOne.simA K k A) (TypeOne.simB k B) xs ys →
      0 < ∑ i, TypeOne.transXpre k xs i ∧ 0 < ∑ j, TypeOne.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeOne.transX k xs)
          (TypeOne.transY ε k ys) := by
  refine ⟨4005, ?_⟩
  intro n m k K A B ε xs ys hcls hkc hB hε hw
  -- the values of the entries
  have hval : 4 ≤ K ∧ K ≤ 8 ∧ (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2 ∨ A i j = K) ∧
      (∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = 2 ∨ B i j = K) := by
    rcases hcls with ⟨rfl, -, h⟩ | ⟨rfl, h⟩
    · exact ⟨by norm_num, le_rfl, (vals_re h).1, (vals_re h).2⟩
    · exact ⟨le_rfl, by norm_num, (vals_s1 h).1, (vals_s1 h).2⟩
  obtain ⟨hK4, hK8, hA, hBv⟩ := hval
  obtain ⟨hk, hcol⟩ := hkc
  have ht : k + (m - k) = m := Nat.add_sub_cancel' hk
  set N := max n m with hNdef
  set X : ℕ → ℝ := getV xs with hXdef
  set Y : ℕ → ℝ := getV ys with hYdef
  -- ε ≥ 0
  have hε0 : 0 ≤ ε := by
    obtain ⟨r, hr⟩ : ∃ r, 0 < xs r := by
      by_contra hc; push Not at hc
      have : ∑ r, xs r ≤ 0 := sum_nonpos fun r _ => hc r
      rw [hw.1.2] at this; linarith
    have := hw.2.2.1 r hr (Pi.single r 1) (single_mem_stdSimplex ℝ r); linarith
  have hN1 : (1:ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0] at hε; simp at hε; linarith
    · exact_mod_cast h0
  have hε' : ε * (N:ℝ) ^ 2 * 240 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hε; linarith
  -- payoffs as natural-index sums
  have hpayR : ∀ r : Fin (2*k+n), payoff (simA K k A) (Pi.single r 1) ys =
      uF K k (m-k) (getE A) Y r.val := by
    intro r
    rw [payoff_row', sum_single_mul']; unfold uF
    rw [← Fin.sum_univ_eq_sum_range (fun c => sA K k (getE A) r c * Y c)]
    exact sum_congr rfl fun c _ => by rw [hYdef, getV_fin, simA_eq]
  have hpayC : ∀ c : Fin (3*k+(m-k)), payoff (simB k B) xs (Pi.single c 1) =
      vF k n (getE B) X c.val := by
    intro c
    rw [payoff_col', sum_single_mul']; unfold vF
    rw [← Fin.sum_univ_eq_sum_range (fun r => X r * sB k (getE B) r c)]
    exact sum_congr rfl fun r _ => by rw [hXdef, getV_fin, simB_eq]
  have hH : Hyp n k (m-k) N K ε (getE A) (getE B) X Y (uF K k (m-k) (getE A) Y)
      (vF k n (getE B) X) := {
    hN := le_max_left _ _
    hN2 := by rw [ht]; exact le_max_right _ _
    hK4 := hK4
    hK8 := hK8
    ha := fun i hi j hj => by
      have := hA ⟨i, hi⟩ ⟨j, by omega⟩; rw [← getE_fin A ⟨i, hi⟩ ⟨j, by omega⟩] at this; exact this
    haK := fun i hi s hs => by
      have h1 := (hcol ⟨k+s, by omega⟩).not.1 (by simp)
      push Not at h1
      have := h1 ⟨i, hi⟩; rw [← getE_fin A ⟨i, hi⟩ ⟨k+s, by omega⟩] at this; exact this
    hacol := fun j hj => by
      obtain ⟨i, hi⟩ := (hcol ⟨j, by omega⟩).1 hj
      exact ⟨i.val, i.isLt, by rw [show j = (⟨j, by omega⟩ : Fin m).val from rfl, getE_fin]; exact hi⟩
    hb0 := fun i hi j hj => by
      rw [show i = (⟨i, hi⟩ : Fin n).val from rfl, show j = (⟨j, by omega⟩ : Fin m).val from rfl,
        getE_fin]
      rcases hBv ⟨i, hi⟩ ⟨j, by omega⟩ with e | e | e | e <;> rw [e] <;> linarith
    hb8 := fun i hi j hj => by
      rw [show i = (⟨i, hi⟩ : Fin n).val from rfl, show j = (⟨j, by omega⟩ : Fin m).val from rfl,
        getE_fin]
      rcases hBv ⟨i, hi⟩ ⟨j, by omega⟩ with e | e | e | e <;> rw [e] <;> linarith
    hbrow := fun i hi => by
      obtain ⟨j, hj⟩ := hB ⟨i, hi⟩
      rw [ht]
      have hnn : ∀ j' ∈ range m, 0 ≤ getE B i j' := fun j' hj' => by
        rw [show i = (⟨i, hi⟩ : Fin n).val from rfl,
          show j' = (⟨j', mem_range.1 hj'⟩ : Fin m).val from rfl, getE_fin]
        rcases hBv ⟨i, hi⟩ ⟨j', mem_range.1 hj'⟩ with e | e | e | e <;> rw [e] <;> linarith
      have h1 : getE B i j ≤ ∑ j' ∈ range m, getE B i j' :=
        single_le_sum hnn (mem_range.2 j.isLt)
      have h2 : 1 ≤ getE B i j := by
        rw [show i = (⟨i, hi⟩ : Fin n).val from rfl, getE_fin]
        rcases hBv ⟨i, hi⟩ j with e | e | e | e <;> rw [e] at hj ⊢ <;> first | exact absurd rfl hj | linarith
      linarith
    hX0 := getV_nonneg xs hw.1.1
    hY0 := getV_nonneg ys hw.2.1.1
    hXs := by rw [← sum2, ← sum_fin_range, hw.1.2]
    hYs := by rw [← sum3, ← sum_fin_range, hw.2.1.2]
    hε0 := hε0
    hε := hε'
    hu0 := fun j hj => by
      have := uF_blk K k (m-k) (getE A) Y hj (show 0 < 2 by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; simp [S]
    hu1 := fun j hj => by
      rw [uF_blk K k (m-k) (getE A) Y hj (show 1 < 2 by norm_num)]; simp [S]
    hue := fun i _ => uF_e K k (m-k) (getE A) Y
    hv0 := fun j hj => by
      have := vF_blk k n (getE B) X hj (show 0 < 2 by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; simp [T]
    hv1 := fun j hj => by
      rw [vF_blk k n (getE B) X hj (show 1 < 2 by norm_num)]; simp [T]
    hv2 := fun j hj => vF_blk2 k n (getE B) X hj
    hve := fun s _ => vF_e k n (getE B) X
    hR := fun r hr hx r' hr' => by
      have h1 := hw.2.2.1 ⟨r, hr⟩ (by rw [← getV_fin xs ⟨r, hr⟩]; exact hx) (Pi.single ⟨r', hr'⟩ 1)
        (single_mem_stdSimplex ℝ _)
      rw [hpayR, hpayR] at h1
      exact h1
    hC := fun c hc hy c' hc' => by
      have h1 := hw.2.2.2 ⟨c, hc⟩ (by rw [← getV_fin ys ⟨c, hc⟩]; exact hy) (Pi.single ⟨c', hc'⟩ 1)
        (single_mem_stdSimplex ℝ _)
      rw [hpayC, hpayC] at h1
      exact h1 }
  -- the two sums
  have sumX : ∑ i, transXpre k xs i = ∑ i ∈ range n, X (2*k+i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => X (2*k+i))]
    refine sum_congr rfl fun i _ => ?_
    unfold transXpre; rw [hXdef]; unfold getV; rw [dif_pos (by omega)]
  have sumY : ∑ j, transYpre ε k ys j = ∑ j ∈ range (k + (m-k)), ypre ε k Y j := by
    rw [ht, ← Fin.sum_univ_eq_sum_range (fun j => ypre ε k Y j)]
    rfl
  have hE := hH.E_pos
  have hE48 := hH.L16
  have hT := hH.T_pos
  have hT45 := hH.L18
  rw [← hH.ypre_sum, ← sumY] at hT hT45
  rw [← sumX] at hE hE48
  refine ⟨hE, hT, renorm_mem' _ (fun i => hw.1.1 _) hE,
    renorm_mem' _ (fun j => ?_) hT, ?_, ?_⟩
  · show 0 ≤ ypre ε k Y j.val
    unfold ypre yp; split_ifs
    · exact getV_nonneg ys hw.2.1.1 _
    · exact le_rfl
    · exact getV_nonneg ys hw.2.1.1 _
  · -- the row player
    intro i hi x' hx'
    have hi' : 0 < X (2*k+i) := by
      have := (div_pos_iff_of_pos_right hE).1 hi
      unfold transXpre at this; rw [hXdef]; unfold getV; rwa [dif_pos (by omega)]
    set Tsum := ∑ j, transYpre ε k ys j
    have hf : ∀ i' : Fin n, ∑ j, A i' j * transY ε k ys j =
        (∑ j ∈ range (k + (m-k)), getE A i' j * ypre ε k Y j) / Tsum := by
      intro i'
      unfold transY renorm
      rw [ht, sum_div, ← Fin.sum_univ_eq_sum_range (fun j => getE A i' j * ypre ε k Y j / Tsum)]
      refine sum_congr rfl fun j _ => ?_
      rw [getE_fin, mul_div_assoc]; rfl
    rw [payoff_row', payoff_row', sum_single_mul']
    refine avg_le' x' hx' _ _ fun i' => ?_
    rw [hf, hf]
    have h20 := hH.L20 i.isLt hi' i'.isLt
    set R' := ∑ j ∈ range (k + (m-k)), getE A i' j * ypre ε k Y j
    set R := ∑ j ∈ range (k + (m-k)), getE A i j * ypre ε k Y j
    have hNε : 0 ≤ 89 * (N:ℝ) * ε := by positivity
    have key : R' ≤ R + 4005 * (N:ℝ) ^ 2 * ε * Tsum := by
      have := mul_nonneg hNε (show 0 ≤ 45 * (N:ℝ) * Tsum - 1 by linarith)
      nlinarith
    calc R' / Tsum ≤ (R + 4005 * (N:ℝ) ^ 2 * ε * Tsum) / Tsum :=
          div_le_div_of_nonneg_right key hT.le
      _ = R / Tsum + 4005 * (N:ℝ) ^ 2 * ε := by field_simp
  · -- the column player
    intro j hj y' hy'
    have hj' : 0 < ypre ε k Y j.val := (div_pos_iff_of_pos_right hT).1 hj
    set Esum := ∑ i, transXpre k xs i
    have hg : ∀ j' : Fin m, ∑ i, transX k xs i * B i j' =
        (∑ i ∈ range n, X (2*k+i) * getE B i j') / Esum := by
      intro j'
      unfold transX renorm
      rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun i => X (2*k+i) * getE B i j' / Esum)]
      refine sum_congr rfl fun i _ => ?_
      rw [getE_fin, div_mul_eq_mul_div]
      congr 2
      unfold transXpre; rw [hXdef]; unfold getV; rw [dif_pos (by omega)]
    rw [payoff_col', payoff_col', sum_single_mul']
    refine avg_le' y' hy' _ _ fun j'' => ?_
    rw [hg, hg]
    have h19 := hH.L19 (j := j.val) (by rw [ht]; exact j.isLt) hj' (j' := j''.val)
      (by rw [ht]; exact j''.isLt)
    set R' := ∑ i ∈ range n, X (2*k+i) * getE B i j''
    set R := ∑ i ∈ range n, X (2*k+i) * getE B i j
    have h1 : 1 ≤ 4005 * (N:ℝ) ^ 2 * Esum := by nlinarith
    have key : R' ≤ R + 4005 * (N:ℝ) ^ 2 * ε * Esum := by
      have := mul_nonneg hε0 (show 0 ≤ 4005 * (N:ℝ) ^ 2 * Esum - 1 by linarith)
      nlinarith
    calc R' / Esum ≤ (R + 4005 * (N:ℝ) ^ 2 * ε * Esum) / Esum :=
          div_le_div_of_nonneg_right key hE.le
      _ = R / Esum + 4005 * (N:ℝ) ^ 2 * ε := by field_simp

end main

end SparseWinLose.T3Pf

open SparseWinLose in
theorem solution :
    ∃ C : ℝ, ∀ (n m k : ℕ) (K : ℝ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (2 * k + n) → ℝ) (ys : Fin (3 * k + (m - k)) → ℝ),
      ((K = 8 ∧ n = m ∧ IsReBimatrixGame A B) ∨ (K = 4 ∧ IsStage1Game A B)) →
      TypeOne.KColsFirst K k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (240 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeOne.simA K k A) (TypeOne.simB k B) xs ys →
      0 < ∑ i, TypeOne.transXpre k xs i ∧ 0 < ∑ j, TypeOne.transYpre ε k ys j ∧
        IsEpsWSNE (C * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeOne.transX k xs)
          (TypeOne.transY ε k ys) := SparseWinLose.T3Pf.main
