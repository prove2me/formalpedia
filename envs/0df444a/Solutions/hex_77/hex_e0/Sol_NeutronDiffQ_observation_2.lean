-- Prove2me | solution 1 for NeutronDiffQ.observation_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T11:42:34.135206+00:00
-- url     : https://prove2.me/submissions/1da039e4-1add-491e-a0ba-2939b60ada8e

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp

open Finset Matrix

namespace NeutronDiffQ

lemma nd_f0 (y : ℝ) (h : 1 ≤ y ∨ y ≤ -1) : max 0 (1 - |y|) = 0 := by
  apply max_eq_left
  rcases h with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

lemma nd_fp (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : max 0 (1 - |y|) = 1 - y := by
  rw [abs_of_nonneg h0]; exact max_eq_right (by linarith)

lemma nd_fn (y : ℝ) (h0 : y ≤ 0) (h1 : -1 ≤ y) : max 0 (1 - |y|) = 1 + y := by
  rw [abs_of_nonpos h0]; rw [max_eq_right (by linarith)]; ring

lemma nd_tri (t : ℝ) : max 0 (1 - |t|) =
    max 0 (1 - |2 * t + 1|) / 2 + max 0 (1 - |2 * t|) + max 0 (1 - |2 * t - 1|) / 2 := by
  rcases le_total t (-1) with h | h
  · rw [nd_f0 t (Or.inr h), nd_f0 _ (Or.inr (by linarith)), nd_f0 _ (Or.inr (by linarith)),
      nd_f0 _ (Or.inr (by linarith))]; ring
  rcases le_total t (-1/2) with h' | h'
  · rw [nd_fn t (by linarith) h, nd_fn (2 * t + 1) (by linarith) (by linarith),
      nd_f0 _ (Or.inr (by linarith)), nd_f0 _ (Or.inr (by linarith))]; ring
  rcases le_total t 0 with h'' | h''
  · rw [nd_fn t h'' h, nd_fp (2 * t + 1) (by linarith) (by linarith),
      nd_fn (2 * t) (by linarith) (by linarith), nd_f0 _ (Or.inr (by linarith))]; ring
  rcases le_total t (1/2) with g | g
  · rw [nd_fp t h'' (by linarith), nd_f0 (2 * t + 1) (Or.inl (by linarith)),
      nd_fp (2 * t) (by linarith) (by linarith), nd_fn (2 * t - 1) (by linarith) (by linarith)]; ring
  rcases le_total t 1 with g' | g'
  · rw [nd_fp t h'' g', nd_f0 (2 * t + 1) (Or.inl (by linarith)),
      nd_f0 (2 * t) (Or.inl (by linarith)), nd_fp (2 * t - 1) (by linarith) (by linarith)]; ring
  · rw [nd_f0 t (Or.inl g'), nd_f0 (2 * t + 1) (Or.inl (by linarith)),
      nd_f0 (2 * t) (Or.inl (by linarith)), nd_f0 (2 * t - 1) (Or.inl (by linarith))]; ring

/-- The three fine children `2m, 2m+1, 2m+2` (0-based) of a coarse node `m`. -/
def ndA (l : ℕ) (m : Fin (2 ^ l - 1)) : Fin (2 ^ (l + 1) - 1) :=
  ⟨2 * (m : ℕ), by have := m.isLt; rw [pow_succ]; omega⟩
def ndB (l : ℕ) (m : Fin (2 ^ l - 1)) : Fin (2 ^ (l + 1) - 1) :=
  ⟨2 * (m : ℕ) + 1, by have := m.isLt; rw [pow_succ]; omega⟩
def ndC (l : ℕ) (m : Fin (2 ^ l - 1)) : Fin (2 ^ (l + 1) - 1) :=
  ⟨2 * (m : ℕ) + 2, by have := m.isLt; rw [pow_succ]; omega⟩

/-- One-level 1D interpolation weights `1/2, 1, 1/2`. -/
noncomputable def ndW (l : ℕ) (j : Fin (2 ^ (l + 1) - 1)) (m : Fin (2 ^ l - 1)) : ℝ :=
  (if j = ndA l m then 1 / 2 else 0) + (if j = ndB l m then 1 else 0) +
    (if j = ndC l m then 1 / 2 else 0)

lemma nd_refine1 (l : ℕ) (m : Fin (2 ^ l - 1)) (r : ℝ) :
    ∑ j, ndW l j m * hat (2 ^ (l + 1)) ((j : ℕ) + 1) r = hat (2 ^ l) ((m : ℕ) + 1) r := by
  simp only [ndW, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [hat, ndA, ndB, ndC]
  have e := nd_tri (((2 ^ l : ℕ) : ℝ) * r - (((m : ℕ) + 1 : ℕ) : ℝ))
  have h1 : ((2 ^ (l + 1) : ℕ) : ℝ) * r - (((2 * (m : ℕ) + 1) : ℕ) : ℝ) =
      2 * (((2 ^ l : ℕ) : ℝ) * r - (((m : ℕ) + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
  have h2 : ((2 ^ (l + 1) : ℕ) : ℝ) * r - (((2 * (m : ℕ) + 1 + 1) : ℕ) : ℝ) =
      2 * (((2 ^ l : ℕ) : ℝ) * r - (((m : ℕ) + 1 : ℕ) : ℝ)) := by push_cast; ring
  have h3 : ((2 ^ (l + 1) : ℕ) : ℝ) * r - (((2 * (m : ℕ) + 2 + 1) : ℕ) : ℝ) =
      2 * (((2 ^ l : ℕ) : ℝ) * r - (((m : ℕ) + 1 : ℕ) : ℝ)) - 1 := by push_cast; ring
  rw [h1, h2, h3, e]; ring

/-- The one-level `d`-dimensional interpolation matrix: a Kronecker power of `ndW`. -/
noncomputable def ndI (d l : ℕ) : Matrix (Node d (2 ^ (l + 1))) (Node d (2 ^ l)) ℝ :=
  fun m' m => ∏ i, ndW l (m' i) (m i)

lemma nd_refine (d l : ℕ) (m : Node d (2 ^ l)) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ m', ndI d l m' m * nodal d (2 ^ (l + 1)) m' x = nodal d (2 ^ l) m x := by
  unfold nodal ndI
  simp_rw [← nd_refine1 l]
  rw [prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← prod_mul_distrib]

lemma nd_isInterp_step (d l : ℕ) : IsInterpolation d l (l + 1) (ndI d l) := by
  intro u x _
  simp only [mulVec, dotProduct, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← nd_refine d l m x, mul_sum]
  refine sum_congr rfl fun m' _ => ?_
  ring

lemma nd_isInterp_one (d l : ℕ) : IsInterpolation d l l 1 := by
  intro u x _; rw [one_mulVec]

lemma nd_isInterp_comp (d l l' l'' : ℕ) (A : Matrix (Node d (2 ^ l')) (Node d (2 ^ l)) ℝ)
    (B : Matrix (Node d (2 ^ l'')) (Node d (2 ^ l')) ℝ) (hA : IsInterpolation d l l' A)
    (hB : IsInterpolation d l' l'' B) : IsInterpolation d l l'' (B * A) := by
  intro u x hx
  rw [← mulVec_mulVec, hB _ x hx, hA u x hx]

lemma nd_hat_node (n M J : ℕ) (hn : 0 < n) :
    hat n M ((J : ℝ) / (n : ℝ)) = if J = M then 1 else 0 := by
  unfold hat
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn']
  split_ifs with h
  · subst h; simp
  · apply max_eq_left
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have : (J : ℝ) + 1 ≤ M := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (M : ℝ) + 1 ≤ J := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith

/-- The fine node `p` as a point of the unit cube. -/
noncomputable def ndPt (d l : ℕ) (p : Node d (2 ^ l)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (((p i : ℕ) + 1 : ℕ) : ℝ) / ((2 ^ l : ℕ) : ℝ)

lemma nd_pt_mem (d l : ℕ) (p : Node d (2 ^ l)) : ndPt d l p ∈ closedUnitCube d := by
  intro i
  have hp := (p i).isLt
  have hpos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast pow_pos (by norm_num) l
  have hle : (((p i : ℕ) + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast (by omega)
  refine ⟨div_nonneg (by positivity) hpos.le, (div_le_one hpos).2 hle⟩

lemma nd_nodal_pt (d l : ℕ) (m p : Node d (2 ^ l)) :
    nodal d (2 ^ l) m (ndPt d l p) = if p = m then 1 else 0 := by
  unfold nodal ndPt
  simp only [nd_hat_node _ _ _ (pow_pos (by norm_num : 0 < 2) l), Nat.add_right_cancel_iff,
    Fin.val_inj]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ m i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma nd_unique (d l : ℕ) (a b : Node d (2 ^ l) → ℝ)
    (h : ∀ x ∈ closedUnitCube d, ∑ m, a m * nodal d (2 ^ l) m x = ∑ m, b m * nodal d (2 ^ l) m x) :
    a = b := by
  funext p
  have := h _ (nd_pt_mem d l p)
  simp only [nd_nodal_pt, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true] at this
  exact this

lemma nd_interp_eq (d l l' : ℕ) (I : Matrix (Node d (2 ^ l')) (Node d (2 ^ l)) ℝ)
    (hI : IsInterpolation d l l' I) : interp d l l' = I := by
  have hex : ∃ I, IsInterpolation d l l' I := ⟨I, hI⟩
  have hc := hex.choose_spec
  have key : ∀ u, hex.choose *ᵥ u = I *ᵥ u := fun u =>
    nd_unique d l' _ _ fun x hx => (hc u x hx).trans (hI u x hx).symm
  unfold interp
  rw [dif_pos hex]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

lemma nd_chain_interp (d l : ℕ) : ∀ k, IsInterpolation d l (l + k) (interpChain d l k)
  | 0 => by simpa [interpChain] using nd_isInterp_one d l
  | k + 1 => by
    have hstep : IsInterpolation d (l + k) (l + k + 1) (interp d (l + k) (l + k + 1)) := by
      rw [nd_interp_eq d (l + k) (l + k + 1) (ndI d (l + k)) (nd_isInterp_step d (l + k))]
      exact nd_isInterp_step d (l + k)
    exact nd_isInterp_comp d l (l + k) (l + k + 1) _ _ (nd_chain_interp d l k) hstep

theorem nd_observation_2 (d l k : ℕ) : interp d l (l + k) = interpChain d l k :=
  nd_interp_eq d l (l + k) _ (nd_chain_interp d l k)

end NeutronDiffQ

theorem solution (d l k : ℕ) (_hd : 1 ≤ d) (_hl : 1 ≤ l) (_hk : 1 ≤ k) :
    NeutronDiffQ.interp d l (l + k) = NeutronDiffQ.interpChain d l k :=
  NeutronDiffQ.nd_observation_2 d l k
