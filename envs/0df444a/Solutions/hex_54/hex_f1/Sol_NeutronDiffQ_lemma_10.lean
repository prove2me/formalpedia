-- Prove2me | solution 1 for NeutronDiffQ.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:42:33.98587+00:00
-- url     : https://prove2.me/submissions/aae29113-3b2a-4810-8edd-f89eceb05674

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


/-! ## Lemma 10: spectral norm of `I^{d''}_{l→L}` via the Schur test -/

/-- Nonnegative entries, row sums at most `1`, column sums at most `C`. -/
def ndGood {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (C : ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j ≤ 1) ∧ (∀ j, ∑ i, M i j ≤ C)

lemma nd_good_one {n : Type*} [Fintype n] [DecidableEq n] : ndGood (1 : Matrix n n ℝ) 1 := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · by_cases h : i = j <;> simp [one_apply, h]
  · simp [one_apply]
  · simp [one_apply]

lemma nd_good_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (Ca Cb : ℝ) (hA : ndGood A Ca) (hB : ndGood B Cb)
    (hCa : 0 ≤ Ca) : ndGood (A * B) (Ca * Cb) := by
  obtain ⟨hA0, hAr, hAc⟩ := hA
  obtain ⟨hB0, hBr, hBc⟩ := hB
  refine ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩
  · rw [mul_apply]; exact Finset.sum_nonneg (fun j _ => mul_nonneg (hA0 i j) (hB0 j k))
  · simp only [mul_apply]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ k, A i j * B j k = ∑ j, A i j * ∑ k, B j k := by
          simp [Finset.mul_sum]
      _ ≤ ∑ j, A i j * 1 :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hBr j) (hA0 i j))
      _ ≤ 1 := by simpa using hAr i
  · simp only [mul_apply]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, A i j * B j k = ∑ j, (∑ i, A i j) * B j k := by
          simp [Finset.sum_mul]
      _ ≤ ∑ j, Ca * B j k :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hAc j) (hB0 j k))
      _ = Ca * ∑ j, B j k := by rw [Finset.mul_sum]
      _ ≤ Ca * Cb := mul_le_mul_of_nonneg_left (hBc k) hCa

/-- **Schur test**: nonnegative `M` with row sums `≤ 1` and column sums `≤ C` has
`‖M‖₂ ≤ √C`. -/
lemma nd_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hM : ndGood M C) : specNorm M ≤ Real.sqrt C := by
  obtain ⟨h0, hr, hc⟩ := hM
  unfold specNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) (fun v => ?_)
  rw [LinearMap.coe_toContinuousLinearMap']
  have hsq : ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ (Real.sqrt C * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hC, EuclideanSpace.real_norm_sq_eq]
    have hrow : ∀ i, (Matrix.toEuclideanLin M v i) ^ 2 ≤ ∑ j, M i j * v j ^ 2 := by
      intro i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset n) (fun j => Real.sqrt (M i j))
        (fun j => Real.sqrt (M i j) * v j)
      have e1 : (∑ j, Real.sqrt (M i j) * (Real.sqrt (M i j) * v j)) = ∑ j, M i j * v j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (h0 i j)]
      have e2 : (∑ j, Real.sqrt (M i j) ^ 2) = ∑ j, M i j :=
        Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (h0 i j))
      have e3 : (∑ j, (Real.sqrt (M i j) * v j) ^ 2) = ∑ j, M i j * v j ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by rw [mul_pow, Real.sq_sqrt (h0 i j)])
      rw [e1, e2, e3] at hcs
      have hpos : 0 ≤ ∑ j, M i j * v j ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (h0 i j) (sq_nonneg _))
      calc (Matrix.toEuclideanLin M v i) ^ 2 = (∑ j, M i j * v j) ^ 2 := rfl
        _ ≤ (∑ j, M i j) * ∑ j, M i j * v j ^ 2 := hcs
        _ ≤ 1 * ∑ j, M i j * v j ^ 2 := mul_le_mul_of_nonneg_right (hr i) hpos
        _ = _ := one_mul _
    calc ∑ i, (Matrix.toEuclideanLin M v i) ^ 2 ≤ ∑ i, ∑ j, M i j * v j ^ 2 :=
          Finset.sum_le_sum (fun i _ => hrow i)
      _ = ∑ j, (∑ i, M i j) * v j ^ 2 := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ ≤ ∑ j, C * v j ^ 2 :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _))
      _ = C * ∑ j, v j ^ 2 := by rw [Finset.mul_sum]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hsq

lemma nd_W_nonneg (l : ℕ) (j : Fin (2 ^ (l + 1) - 1)) (m : Fin (2 ^ l - 1)) : 0 ≤ ndW l j m := by
  unfold ndW; split_ifs <;> norm_num

lemma nd_W_col (l : ℕ) (m : Fin (2 ^ l - 1)) : ∑ j, ndW l j m = 2 := by
  simp only [ndW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

lemma nd_card_le_one {k k' : ℕ} (j : Fin k') (g : Fin k → Fin k') (hg : Function.Injective g) :
    ((univ : Finset (Fin k)).filter (fun m => j = g m)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hg (ha.2.symm.trans hb.2)

lemma nd_W_row (l : ℕ) (j : Fin (2 ^ (l + 1) - 1)) : ∑ m, ndW l j m ≤ 1 := by
  simp only [ndW, Finset.sum_add_distrib]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have iA : Function.Injective (ndA l) := fun a b h => by
    have := congrArg Fin.val h; simp only [ndA] at this; exact Fin.ext (by omega)
  have iB : Function.Injective (ndB l) := fun a b h => by
    have := congrArg Fin.val h; simp only [ndB] at this; exact Fin.ext (by omega)
  have iC : Function.Injective (ndC l) := fun a b h => by
    have := congrArg Fin.val h; simp only [ndC] at this; exact Fin.ext (by omega)
  have cA := nd_card_le_one j _ iA
  have cB := nd_card_le_one j _ iB
  have cC := nd_card_le_one j _ iC
  rcases Nat.even_or_odd (j : ℕ) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hB0 : ((univ : Finset (Fin (2 ^ l - 1))).filter (fun m => j = ndB l m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ h; have := congrArg Fin.val h; simp only [ndB] at this; omega
    rw [hB0]
    have a1 : (((univ : Finset (Fin (2 ^ l - 1))).filter (fun m => j = ndA l m)).card : ℝ) ≤ 1 := by
      exact_mod_cast cA
    have c1 : (((univ : Finset (Fin (2 ^ l - 1))).filter (fun m => j = ndC l m)).card : ℝ) ≤ 1 := by
      exact_mod_cast cC
    push_cast; linarith
  · have hA0 : ((univ : Finset (Fin (2 ^ l - 1))).filter (fun m => j = ndA l m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ h; have := congrArg Fin.val h; simp only [ndA] at this; omega
    have hC0 : ((univ : Finset (Fin (2 ^ l - 1))).filter (fun m => j = ndC l m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ h; have := congrArg Fin.val h; simp only [ndC] at this; omega
    rw [hA0, hC0]
    have b1 : (((univ : Finset (Fin (2 ^ l - 1))).filter (fun m => j = ndB l m)).card : ℝ) ≤ 1 := by
      exact_mod_cast cB
    push_cast; linarith

lemma nd_I_good (d l : ℕ) : ndGood (ndI d l) ((2 : ℝ) ^ d) := by
  refine ⟨fun i j => Finset.prod_nonneg (fun k _ => nd_W_nonneg _ _ _), fun i => ?_, fun j => ?_⟩
  · simp only [ndI]
    rw [← Fintype.prod_sum (fun k x => ndW l (i k) x)]
    exact Finset.prod_le_one (fun k _ => Finset.sum_nonneg (fun x _ => nd_W_nonneg _ _ _))
      (fun k _ => nd_W_row l (i k))
  · simp only [ndI]
    rw [← Fintype.prod_sum (fun k x => ndW l x (j k))]
    simp [nd_W_col]

lemma nd_chain_good (d l : ℕ) : ∀ k, ndGood (interpChain d l k) (((2 : ℝ) ^ d) ^ k)
  | 0 => by simpa [interpChain] using nd_good_one
  | k + 1 => by
    have hstep : interp d (l + k) (l + k + 1) = ndI d (l + k) :=
      nd_interp_eq d (l + k) (l + k + 1) (ndI d (l + k)) (nd_isInterp_step d (l + k))
    simp only [interpChain]
    rw [hstep, show ((2 : ℝ) ^ d) ^ (k + 1) = 2 ^ d * (2 ^ d) ^ k from pow_succ' _ _]
    exact nd_good_mul _ _ _ _ (nd_I_good d (l + k)) (nd_chain_good d l k) (by positivity)

lemma nd_interp_good (d l k : ℕ) : ndGood (interp d l (l + k)) (((2 : ℝ) ^ d) ^ k) := by
  rw [nd_observation_2]; exact nd_chain_good d l k

lemma nd_row_good (d l L : ℕ) (hl : 1 ≤ l) (hlL : l ≤ L) :
    ndGood (interpRow d l L) (((2 : ℝ) ^ d) ^ (L - l)) := by
  have hgood : ∀ s : Fin L, (s : ℕ) + 1 = l →
      ndGood (interp d ((s : ℕ) + 1) L) (((2 : ℝ) ^ d) ^ (L - l)) := by
    intro s hs
    have h := nd_interp_good d ((s : ℕ) + 1) (L - ((s : ℕ) + 1))
    rw [show (s : ℕ) + 1 + (L - ((s : ℕ) + 1)) = L by omega] at h
    rw [← hs]; exact h
  refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
  · simp only [interpRow]; split_ifs with h
    · exact (hgood b.1 h).1 a b.2
    · exact le_refl 0
  · simp only [interpRow]
    rw [Fintype.sum_sigma]
    have hs0 : (l - 1) < L := by omega
    rw [Finset.sum_eq_single ⟨l - 1, hs0⟩]
    · have h1 : ((⟨l - 1, hs0⟩ : Fin L) : ℕ) + 1 = l := by simp; omega
      simp only [h1, if_true]
      exact (hgood ⟨l - 1, hs0⟩ h1).2.1 a
    · intro s _ hs
      have : (s : ℕ) + 1 ≠ l := by
        intro h; apply hs; exact Fin.ext (by simp; omega)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [interpRow]
    by_cases h : (b.1 : ℕ) + 1 = l
    · simp only [h, if_true]
      exact (hgood b.1 h).2.2 b.2
    · simp only [h, if_false, Finset.sum_const_zero]
      positivity

theorem nd_lemma_10 (d l L : ℕ) (hl : 1 ≤ l) (hlL : l ≤ L) :
    specNorm (interpRow d l L) ≤ (2 : ℝ) ^ ((d : ℝ) * ((L : ℝ) - l) / 2) := by
  have h := nd_schur (interpRow d l L) _ (by positivity) (nd_row_good d l L hl hlL)
  refine le_trans h (le_of_eq ?_)
  rw [← pow_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub hlL]
  ring

end NeutronDiffQ

theorem solution (d l L : ℕ) (_hd : 1 ≤ d) (hl : 1 ≤ l) (hlL : l ≤ L) :
    NeutronDiffQ.specNorm (NeutronDiffQ.interpRow d l L) ≤
      (2 : ℝ) ^ ((d : ℝ) * ((L : ℝ) - l) / 2) :=
  NeutronDiffQ.nd_lemma_10 d l L hl hlL
