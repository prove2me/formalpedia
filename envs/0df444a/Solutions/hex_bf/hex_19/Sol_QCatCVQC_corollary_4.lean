-- Prove2me | solution 1 for QCatCVQC.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:02:31.624331+00:00
-- url     : https://prove2.me/submissions/731cc77d-f1b9-4ccd-a1e2-196e3c2d39c4

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace C8Aux

variable {S : Type} [Fintype S] [DecidableEq S]

/-- `⟨x, y⟩`. -/
def ip (x y : S → ℂ) : ℂ := star x ⬝ᵥ y

lemma ip_mulVec {T : Type} [Fintype T] (x : S → ℂ) (y : T → ℂ) (M : Matrix S T ℂ) :
    ip x (M *ᵥ y) = ip (Mᴴ *ᵥ x) y := by
  simp only [ip, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

lemma ip_add_left (x x' y : S → ℂ) : ip (x + x') y = ip x y + ip x' y := by
  simp [ip, star_add, add_dotProduct]

lemma ip_add_right (x y y' : S → ℂ) : ip x (y + y') = ip x y + ip x y' := by
  simp [ip, dotProduct_add]

lemma ip_sub_left (x x' y : S → ℂ) : ip (x - x') y = ip x y - ip x' y := by
  simp [ip, star_sub, sub_dotProduct]

lemma ip_sub_right (x y y' : S → ℂ) : ip x (y - y') = ip x y - ip x y' := by
  simp [ip, dotProduct_sub]

lemma ip_smul_left (c : ℂ) (x y : S → ℂ) : ip (c • x) y = star c * ip x y := by
  simp [ip, star_smul, smul_dotProduct]

lemma ip_smul_right (c : ℂ) (x y : S → ℂ) : ip x (c • y) = c * ip x y := by
  simp [ip, dotProduct_smul]

lemma ip_conj (x y : S → ℂ) : ip y x = star (ip x y) := by
  simp only [ip]
  rw [← Matrix.star_dotProduct_star, star_star, dotProduct_comm]

/-- Two Hermitian projectors and a unit vector `v` with `Rv = v`, `RPv = qv`. -/
structure Pair (P R : Matrix S S ℂ) (q : ℝ) (v : S → ℂ) : Prop where
  hPh : Pᴴ = P
  hPi : P * P = P
  hRh : Rᴴ = R
  hRi : R * R = R
  hv : R *ᵥ v = v
  hq : R *ᵥ (P *ᵥ v) = (q : ℂ) • v
  hn : ip v v = 1

section Pair

variable {P R : Matrix S S ℂ} {q : ℝ} {v : S → ℂ}

/-- `w = Pv`, `g₀ = v − w`, `r₀ = w − qv`. -/
def wv (P : Matrix S S ℂ) (v : S → ℂ) : S → ℂ := P *ᵥ v
def g0 (P : Matrix S S ℂ) (v : S → ℂ) : S → ℂ := v - P *ᵥ v
def r0 (P : Matrix S S ℂ) (q : ℝ) (v : S → ℂ) : S → ℂ := P *ᵥ v - (q : ℂ) • v

lemma P_v (h : Pair P R q v) : P *ᵥ v = wv P v := rfl
lemma nP_v (h : Pair P R q v) : (1 - P) *ᵥ v = g0 P v := by
  simp [g0, Matrix.sub_mulVec]
lemma P_w (h : Pair P R q v) : P *ᵥ wv P v = wv P v := by
  simp only [wv, Matrix.mulVec_mulVec, h.hPi]
lemma R_w (h : Pair P R q v) : R *ᵥ wv P v = (q : ℂ) • v := h.hq
lemma nR_w (h : Pair P R q v) : (1 - R) *ᵥ wv P v = r0 P q v := by
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, r0, wv, h.hq]
lemma R_g0 (h : Pair P R q v) : R *ᵥ g0 P v = ((1 - q : ℝ) : ℂ) • v := by
  simp only [g0, Matrix.mulVec_sub, h.hv, h.hq]
  push_cast
  rw [sub_smul, one_smul]
lemma nR_g0 (h : Pair P R q v) : (1 - R) *ᵥ g0 P v = (-1 : ℂ) • r0 P q v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, R_g0 h]
  simp only [g0, r0]
  push_cast
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma P_r0 (h : Pair P R q v) : P *ᵥ r0 P q v = ((1 - q : ℝ) : ℂ) • wv P v := by
  simp only [r0, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h.hPi, wv]
  push_cast
  rw [sub_smul, one_smul]
lemma nP_r0 (h : Pair P R q v) : (1 - P) *ᵥ r0 P q v = (-(q : ℂ)) • g0 P v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, P_r0 h]
  simp only [g0, r0, wv]
  push_cast
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma ip_v_w (h : Pair P R q v) : ip v (wv P v) = q := by
  calc ip v (wv P v) = ip (R *ᵥ v) (P *ᵥ v) := by rw [h.hv]; rfl
    _ = ip (Rᴴ *ᵥ v) (P *ᵥ v) := by rw [h.hRh]
    _ = ip v (R *ᵥ (P *ᵥ v)) := (ip_mulVec _ _ _).symm
    _ = q := by rw [h.hq, ip_smul_right, h.hn, mul_one]

lemma ip_w_v (h : Pair P R q v) : ip (wv P v) v = q := by
  rw [ip_conj, ip_v_w h, Complex.star_def, Complex.conj_ofReal]

lemma ip_w_w (h : Pair P R q v) : ip (wv P v) (wv P v) = q := by
  calc ip (wv P v) (wv P v) = ip (Pᴴ *ᵥ (P *ᵥ v)) v := ip_mulVec _ _ _
    _ = ip (wv P v) v := by rw [Matrix.mulVec_mulVec, h.hPh, h.hPi]; rfl
    _ = q := ip_w_v h

/-- squared norm -/
def nsq (x : S → ℂ) : ℝ := (ip x x).re

lemma nsq_smul (c : ℂ) (x : S → ℂ) : nsq (c • x) = ‖c‖ ^ 2 * nsq x := by
  simp only [nsq, ip_smul_left, ip_smul_right]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

lemma nsq_v (h : Pair P R q v) : nsq v = 1 := by simp [nsq, h.hn]
lemma nsq_w (h : Pair P R q v) : nsq (wv P v) = q := by simp [nsq, ip_w_w h]
lemma nsq_g0 (h : Pair P R q v) : nsq (g0 P v) = 1 - q := by
  simp only [nsq, g0, ip_sub_left, ip_sub_right]
  have h1 := ip_v_w h
  have h2 := ip_w_w h
  have h3 := ip_w_v h
  simp only [wv] at h1 h2 h3
  rw [h.hn, h1, h2, h3]
  simp
lemma nsq_r0 (h : Pair P R q v) : nsq (r0 P q v) = q * (1 - q) := by
  simp only [nsq, r0, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right]
  have h1 := ip_v_w h
  have h2 := ip_w_w h
  have h3 := ip_w_v h
  simp only [wv] at h1 h2 h3
  rw [h.hn, h1, h2, h3]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, mul_zero, sub_zero, mul_one]
  ring

end Pair

/-! ### The alternating measurements -/

section Fold

variable {P R : Matrix S S ℂ} {q : ℝ} {v : S → ℂ}

/-- The canonical state after an `R`-outcome `b`: `v` for `1`, `r₀` for `0`. -/
def st (P : Matrix S S ℂ) (q : ℝ) (v : S → ℂ) (b : Bool) : S → ℂ := if b then v else r0 P q v

/-- The transition weight: `q` for equal consecutive outcomes, `1 − q` otherwise. -/
def fac (q : ℝ) (x y : Bool) : ℝ := if x = y then q else 1 - q

lemma nsq_st (h : Pair P R q v) (b : Bool) :
    nsq (st P q v b) = if b then 1 else q * (1 - q) := by
  cases b
  · simp [st, nsq_r0 h]
  · simp [st, nsq_v h]

lemma pair_step (h : Pair P R q v) (x g r : Bool) :
    ∃ c : ℂ, outc R r *ᵥ (outc P g *ᵥ st P q v x) = c • st P q v r ∧
      ‖c‖ ^ 2 * nsq (st P q v r) = nsq (st P q v x) * fac q x g * fac q g r := by
  have hq1 : ((1 - q : ℝ) : ℂ) = 1 - (q : ℂ) := by push_cast; ring
  cases x <;> cases g <;> cases r
  · -- F F F
    refine ⟨(q : ℂ), ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false]
      rw [nP_r0 h, Matrix.mulVec_smul, nR_g0 h, smul_smul]
      congr 1; ring
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- F F T
    refine ⟨-(q : ℂ) * ((1 - q : ℝ) : ℂ), ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false, if_true]
      rw [nP_r0 h, Matrix.mulVec_smul, R_g0 h, smul_smul]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- F T F
    refine ⟨((1 - q : ℝ) : ℂ), ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false, if_true]
      rw [P_r0 h, Matrix.mulVec_smul, nR_w h]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- F T T
    refine ⟨((1 - q : ℝ) : ℂ) * (q : ℂ), ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false, if_true]
      rw [P_r0 h, Matrix.mulVec_smul, R_w h, smul_smul]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- T F F
    refine ⟨-1, ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false, if_true]
      rw [nP_v h, nR_g0 h]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- T F T
    refine ⟨((1 - q : ℝ) : ℂ), ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false, if_true]
      rw [nP_v h, R_g0 h]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- T T F
    refine ⟨1, ?_, ?_⟩
    · simp only [outc, st, Bool.false_eq_true, if_false, if_true]
      rw [P_v h, nR_w h, one_smul]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring
  · -- T T T
    refine ⟨(q : ℂ), ?_, ?_⟩
    · simp only [outc, st, if_true]
      rw [P_v h, R_w h]
    · simp only [nsq_st h, fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, norm_mul, norm_neg,
        norm_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
      ring

/-- The main fold with outcome sequence `bits` (`bits 0 = 1` the initial reset outcome). -/
def mainF (P R : Matrix S S ℂ) (bits : ℕ → Bool) (n : ℕ) : Matrix S S ℂ :=
  (List.range n).foldl (fun K i => outc R (bits (2 * i + 2)) * outc P (bits (2 * i + 1)) * K) 1

lemma mainF_succ (bits : ℕ → Bool) (n : ℕ) :
    mainF P R bits (n + 1) = outc R (bits (2 * n + 2)) * outc P (bits (2 * n + 1)) *
      mainF P R bits n := by
  simp [mainF, List.range_succ, List.foldl_append]

lemma mainF_spec (h : Pair P R q v) (bits : ℕ → Bool) (h0 : bits 0 = true) (n : ℕ) :
    ∃ c : ℂ, mainF P R bits n *ᵥ v = c • st P q v (bits (2 * n)) ∧
      ‖c‖ ^ 2 * nsq (st P q v (bits (2 * n))) =
        ∏ k ∈ Finset.range (2 * n), fac q (bits k) (bits (k + 1)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · simp [mainF, st, h0]
    · simp [h0, nsq_st h]
  | succ n ih =>
    obtain ⟨c, hc, hn⟩ := ih
    obtain ⟨c', hc', hn'⟩ := pair_step h (bits (2 * n)) (bits (2 * n + 1)) (bits (2 * n + 2))
    refine ⟨c' * c, ?_, ?_⟩
    · rw [mainF_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hc', smul_smul, mul_comm c c']
      congr 2
    · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
        ← hn]
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, norm_mul, mul_pow]
      calc ‖c'‖ ^ 2 * ‖c‖ ^ 2 * nsq (st P q v (bits (2 * n + 2)))
          = ‖c‖ ^ 2 * (‖c'‖ ^ 2 * nsq (st P q v (bits (2 * n + 2)))) := by ring
        _ = ‖c‖ ^ 2 * (nsq (st P q v (bits (2 * n))) * fac q (bits (2 * n)) (bits (2 * n + 1)) *
              fac q (bits (2 * n + 1)) (bits (2 * n + 2))) := by rw [hn']
        _ = _ := by ring

end Fold

section Gen

variable {P R : Matrix S S ℂ} {q : ℝ} {v : S → ℂ}

/-- A general fold of measurement pairs: `G`-outcome `gs k` then `R`-outcome `rs k`. -/
def genF (P R : Matrix S S ℂ) (gs rs : ℕ → Bool) (n : ℕ) : Matrix S S ℂ :=
  (List.range n).foldl (fun K k => outc R (rs k) * outc P (gs k) * K) 1

/-- The `R`-outcome before pair `k` (starting from `x0`). -/
def prevB (x0 : Bool) (rs : ℕ → Bool) (k : ℕ) : Bool := if k = 0 then x0 else rs (k - 1)

lemma genF_spec (h : Pair P R q v) (gs rs : ℕ → Bool) (x0 : Bool) (n : ℕ) :
    ∃ c : ℂ, genF P R gs rs n *ᵥ st P q v x0 = c • st P q v (prevB x0 rs n) ∧
      ‖c‖ ^ 2 * nsq (st P q v (prevB x0 rs n)) =
        nsq (st P q v x0) * ∏ k ∈ Finset.range n,
          (fac q (prevB x0 rs k) (gs k) * fac q (gs k) (rs k)) := by
  induction n with
  | zero => exact ⟨1, by simp [genF, prevB], by simp [prevB]⟩
  | succ n ih =>
    obtain ⟨c, hc, hn⟩ := ih
    obtain ⟨c', hc', hn'⟩ := pair_step h (prevB x0 rs n) (gs n) (rs n)
    have hpn : prevB x0 rs (n + 1) = rs n := by simp [prevB]
    refine ⟨c' * c, ?_, ?_⟩
    · have e : genF P R gs rs (n + 1) = outc R (rs n) * outc P (gs n) * genF P R gs rs n := by
        simp [genF, List.range_succ, List.foldl_append]
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hc', smul_smul, mul_comm c c', hpn]
    · rw [hpn, Finset.prod_range_succ, norm_mul, mul_pow]
      calc ‖c'‖ ^ 2 * ‖c‖ ^ 2 * nsq (st P q v (rs n))
          = ‖c‖ ^ 2 * (‖c'‖ ^ 2 * nsq (st P q v (rs n))) := by ring
        _ = ‖c‖ ^ 2 * (nsq (st P q v (prevB x0 rs n)) * fac q (prevB x0 rs n) (gs n) *
              fac q (gs n) (rs n)) := by rw [hn']
        _ = (‖c‖ ^ 2 * nsq (st P q v (prevB x0 rs n))) * (fac q (prevB x0 rs n) (gs n) *
              fac q (gs n) (rs n)) := by ring
        _ = _ := by rw [hn]; ring

lemma prod_fin_ite (t j : ℕ) (hj : j ≤ t) (F : ℕ → ℝ) :
    ∏ k : Fin t, (if k.val < j then F k.val else 1) = ∏ k ∈ Finset.range j, F k := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < j then F k else 1) t, Finset.prod_ite,
    Finset.prod_const_one, mul_one]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Sums over strings vanishing from position `j` on factor. -/
lemma sum_prefix (t j : ℕ) (hj : j ≤ t) (f : ℕ → Bool → ℝ) :
    ∑ g : Fin t → Bool, (if ∀ k : Fin t, j ≤ k.val → g k = false then
      ∏ k ∈ Finset.range j, f k (if hk : k < t then g ⟨k, hk⟩ else false) else 0) =
      ∏ k ∈ Finset.range j, (f k true + f k false) := by
  have e : ∀ g : Fin t → Bool, (if ∀ k : Fin t, j ≤ k.val → g k = false then
      ∏ k ∈ Finset.range j, f k (if hk : k < t then g ⟨k, hk⟩ else false) else 0) =
      ∏ k : Fin t, (if k.val < j then f k.val (g k) else (if g k = false then 1 else 0)) := by
    intro g
    have hp : ∏ k ∈ Finset.range j, f k (if hk : k < t then g ⟨k, hk⟩ else false) =
        ∏ k : Fin t, (if k.val < j then f k.val (g k) else 1) := by
      rw [← prod_fin_ite t j hj]
      apply Finset.prod_congr rfl
      intro k _
      split_ifs <;> simp_all
    by_cases hc : ∀ k : Fin t, j ≤ k.val → g k = false
    · rw [if_pos hc, hp]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k.val < j
      · simp [hk]
      · simp [hk, hc k (by omega)]
    · rw [if_neg hc]
      push Not at hc
      obtain ⟨k, hk, hgk⟩ := hc
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [show ¬ k.val < j by omega, hgk]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (k : Fin t) (b : Bool) =>
    if k.val < j then f k.val b else if b = false then 1 else 0)]
  rw [← prod_fin_ite t j hj]
  apply Finset.prod_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  by_cases hk : k.val < j
  · simp [hk]
  · simp [hk]

end Gen

section Extras

variable {P R : Matrix S S ℂ} {q : ℝ} {v : S → ℂ}

/-- The extra fold for `(j, s, g)`. -/
def exF (P R : Matrix S S ℂ) (t : ℕ) (e : ℕ × Bool × (Fin t → Bool)) : Matrix S S ℂ :=
  genF P R (fun k => if h : k < t then e.2.2 ⟨k, h⟩ else false)
    (fun k => if k + 1 = e.1 then e.2.1 else false) e.1

lemma exF_nsq (h : Pair P R q v) (t : ℕ) (e : ℕ × Bool × (Fin t → Bool)) (c : ℂ) :
    nsq (exF P R t e *ᵥ (c • st P q v false)) = ‖c‖ ^ 2 * nsq (st P q v false) *
      ∏ k ∈ Finset.range e.1, (fac q false (if h : k < t then e.2.2 ⟨k, h⟩ else false) *
        fac q (if h : k < t then e.2.2 ⟨k, h⟩ else false) (if k + 1 = e.1 then e.2.1 else false)) := by
  obtain ⟨c', hc', hn'⟩ := genF_spec h (fun k => if h : k < t then e.2.2 ⟨k, h⟩ else false)
    (fun k => if k + 1 = e.1 then e.2.1 else false) false e.1
  have hprev : ∀ k ∈ Finset.range e.1, prevB false (fun k => if k + 1 = e.1 then e.2.1 else false) k
      = false := by
    intro k hk
    have := Finset.mem_range.mp hk
    simp only [prevB]
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  rw [Matrix.mulVec_smul, exF, hc', smul_smul, nsq_smul, norm_mul, mul_pow, mul_assoc, hn']
  rw [Finset.prod_congr rfl (fun k hk => by rw [hprev k hk])]
  ring

/-- The extras are complete: their weights sum to one. -/
lemma geom_one (q : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    ∑ j ∈ Finset.range (t + 1), (if 1 ≤ j then
      (q ^ 2 + (1 - q) ^ 2) ^ (j - 1) * (2 * q * (1 - q)) +
        (if j = t then (q ^ 2 + (1 - q) ^ 2) ^ (j - 1) * (q ^ 2 + (1 - q) ^ 2) else 0)
      else 0) = 1 := by
  set φ := q ^ 2 + (1 - q) ^ 2
  have hσ : 2 * q * (1 - q) = 1 - φ := by simp only [φ]; ring
  rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
  simp only [show ∀ i : ℕ, 1 ≤ i + 1 from fun i => by omega, if_true, Nat.add_sub_cancel]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hσ]
  have h2 : (∑ x ∈ Finset.range t, if x + 1 = t then φ ^ x * φ else 0) = φ ^ t := by
    rw [Finset.sum_eq_single (t - 1)]
    · rw [if_pos (by omega), ← pow_succ, Nat.sub_add_cancel ht]
    · intro x _ hx; rw [if_neg (by omega)]
    · intro hx; exact absurd (Finset.mem_range.mpr (by omega)) hx
  have h1 : (∑ i ∈ Finset.range t, φ ^ i) * (1 - φ) = 1 - φ ^ t := by
    have := geom_sum_mul φ t
    linarith
  rw [h1, h2]; ring

lemma prod_last (j : ℕ) (hj : 1 ≤ j) (s : Bool) (a b : ℝ) :
    ∏ k ∈ Finset.range j, (if (if k + 1 = j then s else false) = true then a else b) =
      b ^ (j - 1) * (if s then a else b) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Finset.prod_range_succ, if_pos rfl, Nat.add_sub_cancel]
  congr 1
  rw [Finset.prod_congr rfl (fun k hk => by
    rw [if_neg (show ¬ (k + 1 = j' + 1) by have := Finset.mem_range.mp hk; omega)]),
    Finset.prod_const, Finset.card_range]
  simp

lemma extras_sum (h : Pair P R q v) (t : ℕ) (ht : 1 ≤ t) (c : ℂ) :
    ∑ e ∈ veExtraSet t false, nsq (exF P R t e *ᵥ (c • st P q v false)) =
      ‖c‖ ^ 2 * nsq (st P q v false) := by
  simp only [veExtraSet, Bool.false_eq_true, if_false]
  rw [Finset.sum_image (by
    rintro ⟨j, s, g⟩ _ ⟨j', s', g'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext h1, h2, h3⟩)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [exF_nsq h]
  have key : ∀ (j : Fin (t + 1)) (s : Bool),
      (∑ g : Fin t → Bool, if 1 ≤ j.val ∧ (s = true ∨ j.val = t) ∧
          ∀ k : Fin t, j.val ≤ k.val → g k = false then
        ‖c‖ ^ 2 * nsq (st P q v false) *
          ∏ k ∈ Finset.range j.val, (fac q false (if h : k < t then g ⟨k, h⟩ else false) *
            fac q (if h : k < t then g ⟨k, h⟩ else false)
              (if k + 1 = j.val then s else false)) else 0) =
      ‖c‖ ^ 2 * nsq (st P q v false) * (if 1 ≤ j.val ∧ (s = true ∨ j.val = t) then
        (q ^ 2 + (1 - q) ^ 2) ^ (j.val - 1) *
          (if s then 2 * q * (1 - q) else q ^ 2 + (1 - q) ^ 2) else 0) := by
    intro j s
    by_cases hc : 1 ≤ j.val ∧ (s = true ∨ j.val = t)
    · rw [if_pos hc]
      have e1 : ∀ g : Fin t → Bool, (if 1 ≤ j.val ∧ (s = true ∨ j.val = t) ∧
          ∀ k : Fin t, j.val ≤ k.val → g k = false then
        ‖c‖ ^ 2 * nsq (st P q v false) *
          ∏ k ∈ Finset.range j.val, (fac q false (if h : k < t then g ⟨k, h⟩ else false) *
            fac q (if h : k < t then g ⟨k, h⟩ else false)
              (if k + 1 = j.val then s else false)) else 0) =
          ‖c‖ ^ 2 * nsq (st P q v false) * (if ∀ k : Fin t, j.val ≤ k.val → g k = false then
            ∏ k ∈ Finset.range j.val, (fun k b => fac q false b *
              fac q b (if k + 1 = j.val then s else false)) k
                (if h : k < t then g ⟨k, h⟩ else false) else 0) := by
        intro g
        by_cases hg : ∀ k : Fin t, j.val ≤ k.val → g k = false
        · rw [if_pos ⟨hc.1, hc.2, hg⟩, if_pos hg]
        · rw [if_neg (fun hh => hg hh.2.2), if_neg hg, mul_zero]
      simp_rw [e1]
      have hsp := sum_prefix t j.val (by omega)
        (fun k b => fac q false b * fac q b (if k + 1 = j.val then s else false))
      rw [← Finset.mul_sum, hsp]
      congr 1
      rw [← prod_last j.val hc.1 s (2 * q * (1 - q)) (q ^ 2 + (1 - q) ^ 2)]
      apply Finset.prod_congr rfl
      intro k _
      generalize (if k + 1 = j.val then s else false) = r
      cases r <;> simp [fac] <;> ring
    · rw [if_neg hc, mul_zero]
      apply Finset.sum_eq_zero
      intro g _
      rw [if_neg (fun hh => hc ⟨hh.1, hh.2.1⟩)]
  simp_rw [key, ← Finset.mul_sum]
  have hsum : (∑ j : Fin (t + 1), ∑ s : Bool,
      (if 1 ≤ j.val ∧ (s = true ∨ j.val = t) then (q ^ 2 + (1 - q) ^ 2) ^ (j.val - 1) *
        (if s = true then 2 * q * (1 - q) else q ^ 2 + (1 - q) ^ 2) else 0)) = 1 := by
    refine (Fin.sum_univ_eq_sum_range (fun j => ∑ s : Bool,
      (if 1 ≤ j ∧ (s = true ∨ j = t) then (q ^ 2 + (1 - q) ^ 2) ^ (j - 1) *
        (if s = true then 2 * q * (1 - q) else q ^ 2 + (1 - q) ^ 2) else 0)) (t + 1)).trans ?_
    refine Eq.trans ?_ (geom_one q t ht)
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    by_cases hj : 1 ≤ j
    · by_cases hjt : j = t
      · subst hjt; simp [hj]
      · simp [hj, hjt]
    · simp [hj]
  rw [hsum, mul_one]

end Extras

/-! ### The `ValEst` projectors -/

section VE

/-- `x ⊗ y`. -/
def kvec {α β : Type} (x : α → ℂ) (y : β → ℂ) : α × β → ℂ := fun p => x p.1 * y p.2

lemma kron_mulVec_kvec {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (x : α → ℂ) (y : β → ℂ) : (A ⊗ₖ B) *ᵥ kvec x y = kvec (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, kvec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  ring

lemma ip_kvec {α β : Type} [Fintype α] [Fintype β] (x x' : α → ℂ) (y y' : β → ℂ) :
    ip (kvec x y) (kvec x' y') = ip x x' * ip y y' := by
  simp only [ip, dotProduct, kvec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma proj_mulVec {α : Type} [Fintype α] (u x : α → ℂ) : proj u *ᵥ x = ip u x • u := by
  ext i
  simp only [proj, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, ip, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma plusTB_sq (i : TReg) : star (plusTB i) * plusTB i =
    ((if i = 0 then 1 / 2 else 1 / 4 : ℝ) : ℂ) := by
  have hr : ∀ r : ℝ, star (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) := by
    intro r; rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  by_cases hi : i = 0
  · subst hi
    have e : plusTB 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [plusTB]
    rw [e, hr, if_pos rfl]
    congr 1
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  · have e : plusTB i = ((1 / 2 : ℝ) : ℂ) := by simp [plusTB, hi]
    rw [e, hr, if_neg hi]
    norm_num

lemma ip_plusTB : ip plusTB plusTB = 1 := by
  simp only [ip, dotProduct, Pi.star_apply, plusTB_sq, Fin.sum_univ_three]
  simp only [Fin.isValue, if_true, show (1 : Fin 3) ≠ 0 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide, if_false]
  push_cast; norm_num

lemma ip_ket_plus (i : TReg) : ip plusTB (proj (ket i) *ᵥ plusTB) =
    star (plusTB i) * plusTB i := by
  rw [proj_mulVec, ip_smul_right]
  simp only [ip, dotProduct, ket, Pi.star_apply, apply_ite star, star_one, star_zero, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

end VE

section Inst

variable (V : BinAlg)

/-- `emb w`: the memory string with `w` on the first `h` wires and `0` elsewhere. -/
def emb (w : QCatCVQC.Bits V.h) : QCatCVQC.Bits V.m := fun u => if hu : u.val < V.h then w ⟨u.val, hu⟩ else false

lemma J_apply (y : QCatCVQC.Bits V.m) (w : QCatCVQC.Bits V.h) :
    placeEmbed V.m 0 V.h y w = if y = emb V w then 1 else 0 := by
  simp only [placeEmbed, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro hy
    funext u
    simp only [emb]
    split_ifs with hu
    · exact (hy u).1 ⟨u.val, hu⟩ (by simp)
    · exact (hy u).2 (Or.inr (by omega))
  · intro hy u
    subst hy
    refine ⟨fun t ht => ?_, fun hu => ?_⟩
    · simp only [emb, zero_add] at ht ⊢
      rw [dif_pos (by omega)]
      congr 1; exact Fin.ext ht
    · rcases hu with hu | hu
      · omega
      · simp only [emb]; rw [dif_neg (by omega)]

lemma emb_inj (hV : V.h ≤ V.m) {w w' : QCatCVQC.Bits V.h} (h : emb V w = emb V w') : w = w' := by
  funext t
  have := congrFun h ⟨t.val, by omega⟩
  simpa [emb, t.2] using this

lemma J_iso (hV : V.h ≤ V.m) :
    (placeEmbed V.m 0 V.h)ᴴ * placeEmbed V.m 0 V.h = 1 := by
  ext w w'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (emb V w)]
  · simp only [if_true, star_one, one_mul]
    by_cases hw : w = w'
    · subst hw; simp
    · rw [if_neg (fun e => hw (emb_inj V hV e)), if_neg hw]
  · intro y _ hy; simp [hy]
  · simp

/-- The projector onto memory strings vanishing beyond the input wires. -/
def Dm : Matrix (QCatCVQC.Bits V.m) (QCatCVQC.Bits V.m) ℂ :=
  Matrix.diagonal (fun y : QCatCVQC.Bits V.m => if ∀ u : Fin V.m, V.h ≤ u.val → y u = false then (1 : ℂ) else 0)

lemma JJ_eq (hV : V.h ≤ V.m) : placeEmbed V.m 0 V.h * (placeEmbed V.m 0 V.h)ᴴ = Dm V := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J_apply, Dm, Matrix.diagonal_apply]
  by_cases hyy : y = y'
  · subst hyy
    rw [if_pos rfl]
    by_cases hz : ∀ u : Fin V.m, V.h ≤ u.val → y u = false
    · rw [if_pos hz]
      rw [Finset.sum_eq_single (fun t : Fin V.h => y ⟨t.val, by omega⟩)]
      · have : y = emb V (fun t : Fin V.h => y ⟨t.val, by omega⟩) := by
          funext u; simp only [emb]
          split_ifs with hu
          · rfl
          · exact hz u (by omega)
        rw [if_pos this]; simp
      · intro w _ hw
        rw [if_neg]
        · simp
        · intro e; apply hw; subst e; funext t; simp [emb, t.2]
      · simp
    · rw [if_neg hz]
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      · simp
      · intro e; apply hz; intro u hu; rw [e]; simp only [emb]; rw [dif_neg (by omega)]
  · rw [if_neg hyy]
    apply Finset.sum_eq_zero
    intro w _
    by_cases h1 : y = emb V w
    · rw [if_pos h1, if_neg (fun e => hyy (h1.trans e.symm))]; simp
    · rw [if_neg h1]; simp

end Inst

section Inst2

variable (V : BinAlg)

/-- The input state `ψ` with the ancillas `|0⟩` and `T = |+_{⊤,⊥}⟩`. -/
noncomputable def lift (ψ : QCatCVQC.Bits V.h → ℂ) : QCatCVQC.Bits V.m × TReg → ℂ :=
  kvec (placeEmbed V.m 0 V.h *ᵥ ψ) plusTB

lemma kvec_smul {α β : Type} (c d : ℂ) (x : α → ℂ) (y : β → ℂ) :
    kvec (c • x) (d • y) = (c * d) • kvec x y := by
  ext p; simp only [kvec, Pi.smul_apply, smul_eq_mul]; ring

lemma kvec_add_left {α β : Type} (x x' : α → ℂ) (y : β → ℂ) :
    kvec (x + x') y = kvec x y + kvec x' y := by
  ext p; simp only [kvec, Pi.add_apply]; ring

lemma proj_mul_proj {α : Type} [Fintype α] (u u' : α → ℂ) :
    proj u * proj u' = ip u u' • Matrix.vecMulVec u (star u') := by
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.vecMulVec_apply, ip, dotProduct, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

lemma proj_herm {α : Type} [Fintype α] (u : α → ℂ) : (proj u)ᴴ = proj u := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

lemma proj_idem {α : Type} [Fintype α] (u : α → ℂ) (hu : ip u u = 1) : proj u * proj u = proj u := by
  rw [proj_mul_proj, hu, one_smul]; rfl

lemma ip_ket (i j : TReg) : ip (ket i) (ket j) = if i = j then 1 else 0 := by
  simp only [ip, dotProduct, ket, Pi.star_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hb; simp [hb]
  · simp

lemma A_herm (hV : V.Valid) : (V.Uᴴ * V.Pacc * V.U)ᴴ = V.Uᴴ * V.Pacc * V.U := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hV.2.1.1, Matrix.mul_assoc]

lemma A_idem (hV : V.Valid) :
    (V.Uᴴ * V.Pacc * V.U) * (V.Uᴴ * V.Pacc * V.U) = V.Uᴴ * V.Pacc * V.U := by
  have hU : V.U * V.Uᴴ = 1 := by
    have := hV.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  calc V.Uᴴ * V.Pacc * V.U * (V.Uᴴ * V.Pacc * V.U)
      = V.Uᴴ * V.Pacc * (V.U * V.Uᴴ) * V.Pacc * V.U := by simp only [Matrix.mul_assoc]
    _ = V.Uᴴ * (V.Pacc * V.Pacc) * V.U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hV.2.1.2]

lemma PG_herm (hV : V.Valid) : (vePiG V)ᴴ = vePiG V := by
  simp only [vePiG, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, A_herm V hV,
    proj_herm, Matrix.conjTranspose_one]

lemma PG_idem (hV : V.Valid) : vePiG V * vePiG V = vePiG V := by
  have hP00 : proj (ket (0 : TReg)) * proj (ket (0 : TReg)) = proj (ket 0) :=
    proj_idem _ (by rw [ip_ket]; simp)
  have hP11 : proj (ket (1 : TReg)) * proj (ket (1 : TReg)) = proj (ket 1) :=
    proj_idem _ (by rw [ip_ket]; simp)
  have hP01 : proj (ket (0 : TReg)) * proj (ket (1 : TReg)) = 0 := by
    rw [proj_mul_proj, ip_ket]; simp
  have hP10 : proj (ket (1 : TReg)) * proj (ket (0 : TReg)) = 0 := by
    rw [proj_mul_proj, ip_ket]; simp
  simp only [vePiG, add_mul, mul_add, ← Matrix.mul_kronecker_mul, A_idem V hV, hP00, hP11, hP01,
    hP10, Matrix.mul_one, Matrix.one_mul, Matrix.kronecker_zero, add_zero, zero_add]

lemma Dm_herm : (Dm V)ᴴ = Dm V := by
  simp only [Dm, Matrix.diagonal_conjTranspose]
  congr 1; funext y
  by_cases hc : ∀ u : Fin V.m, V.h ≤ u.val → y u = false
  · simp only [Pi.star_apply, if_pos hc, star_one]
  · simp only [Pi.star_apply, if_neg hc, star_zero]

lemma Dm_idem : Dm V * Dm V = Dm V := by
  simp only [Dm, Matrix.diagonal_mul_diagonal]
  congr 1; funext y
  by_cases hc : ∀ u : Fin V.m, V.h ≤ u.val → y u = false
  · simp only [if_pos hc, mul_one]
  · simp only [if_neg hc, mul_zero]

lemma PR_herm : (vePiR V)ᴴ = vePiR V := by
  simp only [vePiR, Matrix.conjTranspose_kronecker, proj_herm]
  rw [show (Matrix.diagonal fun y : QCatCVQC.Bits V.m =>
    if ∀ u : Fin V.m, V.h ≤ u.val → y u = false then (1 : ℂ) else 0) = Dm V from rfl, Dm_herm]

lemma PR_idem : vePiR V * vePiR V = vePiR V := by
  simp only [vePiR, ← Matrix.mul_kronecker_mul, proj_idem _ ip_plusTB]
  rw [show (Matrix.diagonal fun y : QCatCVQC.Bits V.m =>
    if ∀ u : Fin V.m, V.h ≤ u.val → y u = false then (1 : ℂ) else 0) = Dm V from rfl, Dm_idem]

lemma ip_J (hV : V.Valid) (x y : QCatCVQC.Bits V.h → ℂ) :
    ip (placeEmbed V.m 0 V.h *ᵥ x) (placeEmbed V.m 0 V.h *ᵥ y) = ip x y := by
  rw [ip_mulVec, Matrix.mulVec_mulVec, J_iso V hV.2.2, Matrix.one_mulVec]

lemma ip_lift (hV : V.Valid) (x y : QCatCVQC.Bits V.h → ℂ) :
    ip (lift V x) (lift V y) = ip x y := by
  rw [lift, lift, ip_kvec, ip_J V hV, ip_plusTB, mul_one]

lemma Dm_J (hV : V.Valid) (x : QCatCVQC.Bits V.h → ℂ) :
    Dm V *ᵥ (placeEmbed V.m 0 V.h *ᵥ x) = placeEmbed V.m 0 V.h *ᵥ x := by
  rw [← JJ_eq V hV.2.2, Matrix.mulVec_mulVec, Matrix.mul_assoc, J_iso V hV.2.2, Matrix.mul_one]

lemma vePiR_eq : vePiR V = Dm V ⊗ₖ proj plusTB := rfl

lemma ve_pair (hV : V.Valid) (ψ : QCatCVQC.Bits V.h → ℂ) (eψ : ℝ) (hψ : ip ψ ψ = 1)
    (heig : V.op *ᵥ ψ = (eψ : ℂ) • ψ) :
    Pair (vePiG V) (vePiR V) (eψ / 2 + 1 / 4) (lift V ψ) where
  hPh := PG_herm V hV
  hPi := PG_idem V hV
  hRh := PR_herm V
  hRi := PR_idem V
  hv := by
    rw [vePiR_eq, lift, kron_mulVec_kvec, Dm_J V hV, proj_mulVec, ip_plusTB, one_smul]
  hq := by
    have hA : Dm V *ᵥ ((V.Uᴴ * V.Pacc * V.U) *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)) =
        (eψ : ℂ) • (placeEmbed V.m 0 V.h *ᵥ ψ) := by
      rw [← JJ_eq V hV.2.2]
      simp only [Matrix.mulVec_mulVec]
      have : placeEmbed V.m 0 V.h * (placeEmbed V.m 0 V.h)ᴴ * (V.Uᴴ * V.Pacc * V.U *
          placeEmbed V.m 0 V.h) = placeEmbed V.m 0 V.h * V.op := by
        simp only [BinAlg.op, Matrix.mul_assoc]
      rw [this, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    have h0 : proj plusTB *ᵥ (proj (ket (0 : TReg)) *ᵥ plusTB) = ((1 / 2 : ℝ) : ℂ) • plusTB := by
      rw [proj_mulVec, ip_ket_plus, plusTB_sq, if_pos rfl]
    have h1 : proj plusTB *ᵥ (proj (ket (1 : TReg)) *ᵥ plusTB) = ((1 / 4 : ℝ) : ℂ) • plusTB := by
      rw [proj_mulVec, ip_ket_plus, plusTB_sq, if_neg (by decide)]
    rw [lift, vePiG, Matrix.add_mulVec, kron_mulVec_kvec, kron_mulVec_kvec, Matrix.one_mulVec,
      Matrix.mulVec_add, vePiR_eq, kron_mulVec_kvec, kron_mulVec_kvec, hA, Dm_J V hV, h0, h1]
    rw [kvec_smul, show plusTB = (1 : ℂ) • plusTB from (one_smul ℂ plusTB).symm,
      show placeEmbed V.m 0 V.h *ᵥ ψ = (1 : ℂ) • (placeEmbed V.m 0 V.h *ᵥ ψ) from
        (one_smul ℂ _).symm, kvec_smul, kvec_smul]
    simp only [one_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  hn := by rw [ip_lift V hV, hψ]

end Inst2

/-! ### Traces and orthogonality -/

section Tr

variable (V : BinAlg)

lemma trace_restrictWin0 (hV : V.h ≤ V.m) (X : Matrix (QCatCVQC.Bits V.m) (QCatCVQC.Bits V.m) ℂ) :
    (restrictWin0 V.m 0 V.h X).trace = X.trace := by
  simp only [restrictWin0, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  set wy : QCatCVQC.Bits V.h := fun t => y ⟨t.val, by omega⟩ with hwy
  rw [Finset.sum_eq_single wy]
  · rw [Finset.sum_eq_single y]
    · rw [if_pos]
      refine ⟨fun u t hu => ?_, fun u _ => rfl⟩
      simp only [zero_add] at hu
      have : u = ⟨t.val, by omega⟩ := Fin.ext hu
      rw [this]
      exact ⟨rfl, rfl⟩
    · intro y' _ hy'
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hy'
      funext u
      by_cases hu : u.val < V.h
      · have := (h1 u ⟨u.val, hu⟩ (by simp)).2
        rw [this]
      · exact (h2 u (Or.inr (by omega))).symm
    · simp
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro y' _
    rw [if_neg]
    rintro ⟨h1, -⟩
    apply hw
    funext t
    exact ((h1 ⟨t.val, by omega⟩ t (by simp)).1).symm
  · simp

lemma trace_ptrace2 {α β : Type} [Fintype α] [Fintype β] (Y : Matrix (α × β) (α × β) ℂ) :
    (ptrace2 Y).trace = Y.trace := by
  simp [ptrace2, Matrix.trace, Fintype.sum_prod_type]

lemma trace_proj {α : Type} [Fintype α] (u : α → ℂ) : (proj u).trace = ip u u := by
  simp only [proj, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, ip, dotProduct,
    Pi.star_apply]
  apply Finset.sum_congr rfl; intro i _; ring

lemma conj_proj {α β : Type} [Fintype α] [Fintype β] (K : Matrix β α ℂ) (u : α → ℂ) :
    K * proj u * Kᴴ = proj (K *ᵥ u) := by
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma proj_kron {α β : Type} [Fintype α] [Fintype β] (x : α → ℂ) (y : β → ℂ) :
    proj x ⊗ₖ proj y = proj (kvec x y) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [proj, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, kvec, Pi.star_apply,
    star_mul']
  ring

lemma veOut_trace (hV : V.Valid) (t : ℕ) (ψ : QCatCVQC.Bits V.h → ℂ) (L : QCatCVQC.Bits (2 * t))
    (e : ℕ × Bool × QCatCVQC.Bits t) :
    (veOut V t (proj ψ) L e).trace.re = nsq (veKraus V t L e *ᵥ lift V ψ) := by
  simp only [veOut]
  rw [trace_restrictWin0 V hV.2.2, trace_ptrace2, conj_proj, proj_kron, conj_proj, trace_proj]
  rfl

end Tr

/-! ### Orthogonality of different eigenvectors -/

section Orth

variable {P R : Matrix S S ℂ}

lemma st_orth {q q' : ℝ} {v v' : S → ℂ} (h : Pair P R q v) (h' : Pair P R q' v')
    (hvv : ip v v' = 0) (b b' : Bool) : ip (st P q v b) (st P q' v' b') = 0 := by
  have hvw : ip v (wv P v') = 0 := by
    calc ip v (wv P v') = ip (R *ᵥ v) (P *ᵥ v') := by rw [h.hv]; rfl
      _ = ip (Rᴴ *ᵥ v) (P *ᵥ v') := by rw [h.hRh]
      _ = ip v (R *ᵥ (P *ᵥ v')) := (ip_mulVec _ _ _).symm
      _ = 0 := by rw [h'.hq, ip_smul_right, hvv, mul_zero]
  have hwv : ip (wv P v) v' = 0 := by
    calc ip (wv P v) v' = ip (Pᴴ *ᵥ v) v' := by rw [h.hPh]; rfl
      _ = ip v (P *ᵥ v') := (ip_mulVec _ _ _).symm
      _ = 0 := hvw
  have hww : ip (wv P v) (wv P v') = 0 := by
    calc ip (wv P v) (wv P v') = ip (Pᴴ *ᵥ (P *ᵥ v)) v' := ip_mulVec _ _ _
      _ = ip (P *ᵥ v) v' := by rw [Matrix.mulVec_mulVec, h.hPh, h.hPi]
      _ = 0 := hwv
  cases b <;> cases b' <;>
    simp only [st, r0, Bool.false_eq_true, if_false, if_true, ip_sub_left, ip_sub_right,
      ip_smul_left, ip_smul_right] <;>
    simp only [wv] at hvw hwv hww <;>
    simp [hvv, hvw, hwv, hww]

lemma ip_sum_left {J : Type} [Fintype J] (x : J → S → ℂ) (y : S → ℂ) :
    ip (∑ j, x j) y = ∑ j, ip (x j) y := by
  simp only [ip, star_sum, sum_dotProduct]

lemma ip_sum_right {J : Type} [Fintype J] (x : S → ℂ) (y : J → S → ℂ) :
    ip x (∑ j, y j) = ∑ j, ip x (y j) := by
  simp only [ip, dotProduct_sum]

lemma nsq_sum_orth {J : Type} [Fintype J] [DecidableEq J] (x : J → S → ℂ)
    (h : ∀ j k, j ≠ k → ip (x j) (x k) = 0) : nsq (∑ j, x j) = ∑ j, nsq (x j) := by
  simp only [nsq, ip_sum_left, ip_sum_right]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · intro k _ hk; exact h k j hk
  · simp

end Orth

/-! ### One eigenvector -/

section One

variable (V : BinAlg)

/-- The outcome sequence `b₀ = 1, b_{k+1} = L_k`. -/
def bitsOf (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (k : ℕ) : Bool :=
  if k = 0 then true else (if h : k - 1 < 2 * t then L ⟨k - 1, h⟩ else false)

lemma veKraus_eq (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (e : ℕ × Bool × QCatCVQC.Bits t) :
    veKraus V t L e = exF (vePiG V) (vePiR V) t e * mainF (vePiG V) (vePiR V) (bitsOf t L) t := by
  simp only [veKraus, exF, genF, mainF, veExtra]
  congr 2

lemma veLast_eq (t : ℕ) (ht : 1 ≤ t) (L : QCatCVQC.Bits (2 * t)) :
    veLast t L = bitsOf t L (2 * t) := by
  simp only [veLast, bitsOf, show 2 * t ≠ 0 by omega, if_false]
  rw [dif_pos (by omega), dif_pos (by omega)]

lemma sum_e {q : ℝ} {v : QCatCVQC.Bits V.m × TReg → ℂ} (hp : Pair (vePiG V) (vePiR V) q v)
    (t : ℕ) (ht : 1 ≤ t) (L : QCatCVQC.Bits (2 * t)) :
    ∑ e ∈ veExtraSet t (veLast t L), nsq (veKraus V t L e *ᵥ v) =
      ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) := by
  obtain ⟨c, hc, hn⟩ := mainF_spec hp (bitsOf t L) (by simp [bitsOf]) t
  have hK : ∀ e, veKraus V t L e *ᵥ v = exF (vePiG V) (vePiR V) t e *ᵥ
      (c • st (vePiG V) q v (bitsOf t L (2 * t))) := by
    intro e; rw [veKraus_eq, ← Matrix.mulVec_mulVec, hc]
  simp_rw [hK]
  rw [veLast_eq t ht]
  cases hb : bitsOf t L (2 * t)
  · rw [extras_sum hp t ht c, ← hn, hb]
  · simp only [veExtraSet, if_true, Finset.sum_singleton]
    have : exF (vePiG V) (vePiR V) t (0, false, fun _ => false) = 1 := by
      simp [exF, genF]
    rw [this, Matrix.one_mulVec, nsq_smul, ← hn, hb]

end One

/-! ### Counting outcome sequences -/

section Count

lemma sum_bits_card (n : ℕ) (G : ℕ → ℝ) :
    ∑ d : Fin n → Bool, G (Finset.univ.filter (fun k => d k = true)).card =
      ∑ X ∈ Finset.range (n + 1), (n.choose X : ℝ) * G X := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun d => Finset.univ.filter (fun k => d k = true)
      invFun := fun s k => decide (k ∈ s)
      left_inv := fun d => by funext k; simp
      right_inv := fun s => by ext k; simp }
  rw [Fintype.sum_equiv e (fun d => G (Finset.univ.filter (fun k => d k = true)).card)
    (fun s => G s.card) (fun d => rfl)]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]

/-- Reconstruct the outcomes from the equal/different pattern `d`. -/
def bD (n : ℕ) (d : Fin n → Bool) : ℕ → Bool
  | 0 => true
  | j + 1 => if (if h : j < n then d ⟨j, h⟩ else true) then bD n d j else !bD n d j

/-- The equal/different pattern of `L`. -/
def Dpat (t : ℕ) (L : QCatCVQC.Bits (2 * t)) : Fin (2 * t) → Bool :=
  fun k => decide (bitsOf t L k.val = bitsOf t L (k.val + 1))

/-- The outcomes with pattern `d`. -/
def Epat (t : ℕ) (d : Fin (2 * t) → Bool) : QCatCVQC.Bits (2 * t) := fun k => bD (2 * t) d (k.val + 1)

lemma bitsOf_E (t : ℕ) (d : Fin (2 * t) → Bool) (j : ℕ) (hj : j ≤ 2 * t) :
    bitsOf t (Epat t d) j = bD (2 * t) d j := by
  cases j with
  | zero => simp [bitsOf, bD]
  | succ k =>
    simp only [bitsOf, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [dif_pos (by omega)]
    rfl

lemma D_E (t : ℕ) (d : Fin (2 * t) → Bool) : Dpat t (Epat t d) = d := by
  funext k
  simp only [Dpat]
  rw [bitsOf_E t d k.val (by omega), bitsOf_E t d (k.val + 1) (by omega)]
  simp only [bD, dif_pos k.2]
  cases d k <;> simp

lemma bD_D (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (j : ℕ) (hj : j ≤ 2 * t) :
    bD (2 * t) (Dpat t L) j = bitsOf t L j := by
  induction j with
  | zero => simp [bD, bitsOf]
  | succ j ih =>
    simp only [bD, dif_pos (show j < 2 * t by omega), Dpat]
    rw [ih (by omega)]
    cases h1 : bitsOf t L j <;> cases h2 : bitsOf t L (j + 1) <;> simp

lemma E_D (t : ℕ) (L : QCatCVQC.Bits (2 * t)) : Epat t (Dpat t L) = L := by
  funext k
  simp only [Epat]
  rw [bD_D t L (k.val + 1) (by omega)]
  simp only [bitsOf, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, dif_pos k.2]

lemma length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter (fun k : Fin n => p k.val = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    by_cases hp : p n = true
    · simp [hp, List.filter]
    · simp [hp, List.filter]

lemma veEst_eq (t : ℕ) (ht : 1 ≤ t) (L : QCatCVQC.Bits (2 * t)) :
    veEst t L = ((Finset.univ.filter (fun k => Dpat t L k = true)).card : ℝ) / t - 1 / 2 := by
  simp only [veEst]
  have hg : ∀ i, i ≤ 2 * t → (true :: List.ofFn L).getD i false = bitsOf t L i := by
    intro i hi
    cases i with
    | zero => simp [bitsOf]
    | succ k =>
      simp only [List.getD_cons_succ, bitsOf, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [dif_pos (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
  have hf : (List.range (2 * t)).filter (fun i => decide ((true :: List.ofFn L).getD i false =
      (true :: List.ofFn L).getD (i + 1) false)) =
      (List.range (2 * t)).filter (fun i => decide (bitsOf t L i = bitsOf t L (i + 1))) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [hg i (by omega), hg (i + 1) (by omega)]
  rw [hf, length_filter_range]
  have : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  congr 1
  simp only [Dpat]
  push_cast
  field_simp
  first | rfl | (congr 2) | simp

lemma prod_fac_eq (t : ℕ) (q : ℝ) (L : QCatCVQC.Bits (2 * t)) :
    ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) =
      q ^ (Finset.univ.filter (fun k => Dpat t L k = true)).card *
        (1 - q) ^ (2 * t - (Finset.univ.filter (fun k => Dpat t L k = true)).card) := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => fac q (bitsOf t L k) (bitsOf t L (k + 1))) (2 * t)]
  simp only [fac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext k; simp [Dpat]
  · have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin (2 * t) => Dpat t L k = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have e1 : (Finset.univ.filter fun k : Fin (2 * t) => ¬ bitsOf t L k.val = bitsOf t L (k.val + 1)) =
        Finset.univ.filter fun k => ¬ Dpat t L k = true := by
      ext k; simp [Dpat]
    rw [e1]
    omega

lemma count_main (t : ℕ) (ht : 1 ≤ t) (q p : ℝ) :
    ∑ L : QCatCVQC.Bits (2 * t), (if veEst t L = p then
      ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) else 0) =
      ∑ X ∈ Finset.range (2 * t + 1), if (X : ℝ) / t - 1 / 2 = p then binomPMF (2 * t) q X else 0 := by
  let G : ℕ → ℝ := fun X => if (X : ℝ) / t - 1 / 2 = p then q ^ X * (1 - q) ^ (2 * t - X) else 0
  have h1 : ∀ L : QCatCVQC.Bits (2 * t), (if veEst t L = p then
      ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) else 0) =
      G (Finset.univ.filter (fun k => Dpat t L k = true)).card := by
    intro L
    rw [veEst_eq t ht, prod_fac_eq]
  simp_rw [h1]
  let eq : QCatCVQC.Bits (2 * t) ≃ (Fin (2 * t) → Bool) :=
    { toFun := Dpat t, invFun := Epat t, left_inv := E_D t, right_inv := D_E t }
  rw [Fintype.sum_equiv eq (fun L => G (Finset.univ.filter (fun k => Dpat t L k = true)).card)
    (fun d => G (Finset.univ.filter (fun k => d k = true)).card) (fun L => rfl)]
  rw [sum_bits_card]
  apply Finset.sum_congr rfl
  intro X _
  simp only [G, binomPMF]
  split_ifs <;> ring

end Count

/-! ### Part 1: the estimator distribution -/

section Part1

variable (V : BinAlg)

lemma K_form {q : ℝ} {v : QCatCVQC.Bits V.m × TReg → ℂ} (hp : Pair (vePiG V) (vePiR V) q v)
    (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (e : ℕ × Bool × QCatCVQC.Bits t) :
    ∃ (c : ℂ) (b : Bool), veKraus V t L e *ᵥ v = c • st (vePiG V) q v b := by
  obtain ⟨c, hc, -⟩ := mainF_spec hp (bitsOf t L) (by simp [bitsOf]) t
  obtain ⟨c', hc', -⟩ := genF_spec hp (fun k => if h : k < t then e.2.2 ⟨k, h⟩ else false)
    (fun k => if k + 1 = e.1 then e.2.1 else false) (bitsOf t L (2 * t)) e.1
  refine ⟨c * c', prevB (bitsOf t L (2 * t)) (fun k => if k + 1 = e.1 then e.2.1 else false) e.1,
    ?_⟩
  rw [veKraus_eq, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]
  simp only [exF]
  rw [hc', smul_smul]

lemma lift_sum (J : Type) [Fintype J] (α : J → ℂ) (ψs : J → QCatCVQC.Bits V.h → ℂ) :
    lift V (∑ j, α j • ψs j) = ∑ j, α j • lift V (ψs j) := by
  ext ⟨y, τ⟩
  simp only [lift, kvec, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring

lemma part1 (hV : V.Valid) (t : ℕ) (ht : 1 ≤ t) (J : Type) [Fintype J] [DecidableEq J]
    (ψs : J → QCatCVQC.Bits V.h → ℂ) (e : J → ℝ) (horth : OrthonormalFam ψs)
    (heig : ∀ j, V.op *ᵥ ψs j = (e j : ℂ) • ψs j) (α : J → ℂ) (p : ℝ) :
    (∑ L : QCatCVQC.Bits (2 * t), if veEst t L = p then
      ∑ x ∈ veExtraSet t (veLast t L), (veOut V t (proj (∑ j, α j • ψs j)) L x).trace.re else 0) =
      ∑ j, ‖α j‖ ^ 2 * ∑ X ∈ Finset.range (2 * t + 1),
        if (X : ℝ) / t - 1 / 2 = p then binomPMF (2 * t) (e j / 2 + 1 / 4) X else 0 := by
  have hpair : ∀ j, Pair (vePiG V) (vePiR V) (e j / 2 + 1 / 4) (lift V (ψs j)) := by
    intro j
    exact ve_pair V hV (ψs j) (e j) (by have := horth j j; simpa [ip] using this) (heig j)
  have hsplit : ∀ (L : QCatCVQC.Bits (2 * t)) (x : ℕ × Bool × QCatCVQC.Bits t),
      (veOut V t (proj (∑ j, α j • ψs j)) L x).trace.re =
        ∑ j, ‖α j‖ ^ 2 * nsq (veKraus V t L x *ᵥ lift V (ψs j)) := by
    intro L x
    rw [veOut_trace V hV, lift_sum, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    rw [nsq_sum_orth]
    · simp_rw [nsq_smul]
    · intro j k hjk
      obtain ⟨c1, b1, h1⟩ := K_form V (hpair j) t L x
      obtain ⟨c2, b2, h2⟩ := K_form V (hpair k) t L x
      rw [h1, h2, ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
        st_orth (hpair j) (hpair k) _ b1 b2]
      · simp
      · rw [ip_lift V hV]
        have := horth j k
        simpa [ip, hjk] using this
  simp_rw [hsplit]
  have hswap : ∀ L : QCatCVQC.Bits (2 * t), (if veEst t L = p then
      ∑ x ∈ veExtraSet t (veLast t L), ∑ j, ‖α j‖ ^ 2 * nsq (veKraus V t L x *ᵥ lift V (ψs j))
      else 0) = ∑ j, ‖α j‖ ^ 2 * (if veEst t L = p then
        ∏ k ∈ Finset.range (2 * t), fac (e j / 2 + 1 / 4) (bitsOf t L k) (bitsOf t L (k + 1))
        else 0) := by
    intro L
    split_ifs with hL
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum, sum_e V (hpair j) t ht L]
    · simp
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.mul_sum, count_main t ht]

end Part1

/-! ### Part 2: the mean -/

section Part2

lemma binom_sum_one (n : ℕ) (q : ℝ) :
    ∑ X ∈ Finset.range (n + 1), binomPMF n q X = 1 := by
  have := (add_pow q (1 - q) n).symm
  rw [show q + (1 - q) = 1 by ring, one_pow] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro X _
  simp only [binomPMF]; ring

lemma binom_mean (m : ℕ) (q : ℝ) :
    ∑ X ∈ Finset.range (m + 2), binomPMF (m + 1) q X * X = (m + 1) * q := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have e : ∀ X ∈ Finset.range (m + 1), binomPMF (m + 1) q (X + 1) * ((X + 1 : ℕ) : ℝ) =
      (m + 1) * q * binomPMF m q X := by
    intro X hX
    have hX' := Finset.mem_range.mp hX
    simp only [binomPMF]
    have hc : ((m + 1).choose (X + 1) : ℝ) * ((X + 1 : ℕ) : ℝ) = (m + 1) * (m.choose X : ℝ) := by
      have := Nat.add_one_mul_choose_eq m X
      exact_mod_cast this.symm
    rw [show m + 1 - (X + 1) = m - X by omega, pow_succ]
    calc ((m + 1).choose (X + 1) : ℝ) * (q ^ X * q) * (1 - q) ^ (m - X) * ((X + 1 : ℕ) : ℝ)
        = (((m + 1).choose (X + 1) : ℝ) * ((X + 1 : ℕ) : ℝ)) * q * (q ^ X * (1 - q) ^ (m - X)) := by
          ring
      _ = _ := by rw [hc]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, binom_sum_one, mul_one]

lemma part2 (t : ℕ) (ht : 1 ≤ t) (e : ℝ) :
    ∑ X ∈ Finset.range (2 * t + 1), binomPMF (2 * t) (e / 2 + 1 / 4) X * ((X : ℝ) / t - 1 / 2) = e := by
  have htr : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hsplit : ∀ X ∈ Finset.range (2 * t + 1), binomPMF (2 * t) (e / 2 + 1 / 4) X *
      ((X : ℝ) / t - 1 / 2) = (1 / t) * (binomPMF (2 * t) (e / 2 + 1 / 4) X * X) -
        (1 / 2) * binomPMF (2 * t) (e / 2 + 1 / 4) X := by
    intro X _; field_simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    binom_sum_one]
  obtain ⟨m, hm⟩ : ∃ m, 2 * t = m + 1 := ⟨2 * t - 1, by omega⟩
  rw [hm, show m + 1 + 1 = m + 2 by ring, binom_mean]
  have : (m : ℝ) + 1 = 2 * t := by exact_mod_cast hm.symm
  rw [this]
  field_simp
  ring

end Part2

/-! ### Part 4: reset failures -/

section Part4

variable {P R : Matrix S S ℂ} {q : ℝ} {v : S → ℂ}

lemma reset_sum (h : Pair P R q v) (t : ℕ) (ht : 1 ≤ t) (c : ℂ) :
    ∑ e ∈ veExtraSet t false, (if e.1 = t ∧ e.2.1 = false then
      nsq (exF P R t e *ᵥ (c • st P q v false)) else 0) =
      ‖c‖ ^ 2 * nsq (st P q v false) * (q ^ 2 + (1 - q) ^ 2) ^ t := by
  simp only [veExtraSet, Bool.false_eq_true, if_false]
  rw [Finset.sum_image (by
    rintro ⟨j, s, g⟩ _ ⟨j', s', g'⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext h1, h2, h3⟩)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have key : ∀ (j : Fin (t + 1)) (s : Bool) (g : Fin t → Bool),
      (if (1 ≤ j.val ∧ (s = true ∨ j.val = t) ∧ ∀ k : Fin t, j.val ≤ k.val → g k = false) then
        (if j.val = t ∧ s = false then
          nsq (exF P R t (j.val, s, g) *ᵥ (c • st P q v false)) else 0) else 0) =
      if j = Fin.last t ∧ s = false then ‖c‖ ^ 2 * nsq (st P q v false) *
        ∏ k ∈ Finset.range t, (fun k b => fac q false b * fac q b false) k
          (if h : k < t then g ⟨k, h⟩ else false) else 0 := by
    intro j s g
    by_cases hj : j = Fin.last t
    · subst hj
      by_cases hs : s = false
      · subst hs
        rw [if_pos ⟨ht, Or.inr (by simp), fun k hk => absurd k.2 (by simp at hk; omega)⟩,
          if_pos ⟨by simp, rfl⟩, if_pos ⟨rfl, rfl⟩, exF_nsq h]
        simp only [Fin.val_last, ite_self]
      · simp only [hs, Bool.true_eq_false, and_false, if_false, ite_self]
    · have hjt : j.val ≠ t := fun e => hj (Fin.ext (by simpa using e))
      simp only [hjt, false_and, if_false, ite_self, hj]
  simp_rw [key]
  rw [Finset.sum_eq_single (Fin.last t)]
  · rw [Fintype.sum_bool]
    simp only [Bool.true_eq_false, and_false, if_false, zero_add, and_self, if_true,
      Finset.sum_const_zero]
    have hsp := sum_prefix t t le_rfl (fun k b => fac q false b * fac q b false)
    have hv : ∀ g : Fin t → Bool, (∀ k : Fin t, t ≤ k.val → g k = false) :=
      fun g k hk => absurd k.2 (by omega)
    have hsp' : ∑ g : Fin t → Bool, ∏ k ∈ Finset.range t,
        (fun k b => fac q false b * fac q b false) k (if h : k < t then g ⟨k, h⟩ else false) =
        ∏ k ∈ Finset.range t, ((fun k b => fac q false b * fac q b false) k true +
          (fun k b => fac q false b * fac q b false) k false) := by
      rw [← hsp]; apply Finset.sum_congr rfl; intro g _; rw [if_pos (hv g)]
    rw [← Finset.mul_sum, hsp', Finset.prod_const, Finset.card_range]
    congr 2
    simp only [fac, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
    ring
  · intro j _ hj
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro g _
    rw [if_neg (fun hh => hj hh.1)]
  · simp

lemma fac_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : Bool) : 0 ≤ fac q x y := by
  unfold fac; split_ifs <;> linarith

lemma sum_L_prod (t : ℕ) (q : ℝ) :
    ∑ L : QCatCVQC.Bits (2 * t),
      ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) = 1 := by
  simp_rw [prod_fac_eq]
  let eq : QCatCVQC.Bits (2 * t) ≃ (Fin (2 * t) → Bool) :=
    { toFun := Dpat t, invFun := Epat t, left_inv := E_D t, right_inv := D_E t }
  rw [Fintype.sum_equiv eq (fun L => q ^ (Finset.univ.filter (fun k => Dpat t L k = true)).card *
      (1 - q) ^ (2 * t - (Finset.univ.filter (fun k => Dpat t L k = true)).card))
    (fun d => (fun X => q ^ X * (1 - q) ^ (2 * t - X)) (Finset.univ.filter (fun k => d k = true)).card)
    (fun L => rfl)]
  rw [sum_bits_card (2 * t) (fun X => q ^ X * (1 - q) ^ (2 * t - X))]
  refine Eq.trans ?_ (binom_sum_one (2 * t) q)
  apply Finset.sum_congr rfl
  intro X _
  simp only [binomPMF]; ring

end Part4

section Part4b

variable (V : BinAlg)

lemma nsq_nonneg' {α : Type} [Fintype α] (x : α → ℂ) : 0 ≤ nsq x := by
  simp only [nsq, ip, dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj']
  norm_cast
  positivity

lemma nsq_proj_le {α : Type} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) (hP : IsProjector P)
    (y : α → ℂ) : nsq (P *ᵥ y) ≤ nsq y := by
  have hsplit : y = P *ᵥ y + (1 - P) *ᵥ y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have horth : ip (P *ᵥ y) ((1 - P) *ᵥ y) = 0 := by
    rw [ip_mulVec, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1, Matrix.mulVec_mulVec,
      Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self, Matrix.zero_mulVec]
    simp [ip]
  have horth' : ip ((1 - P) *ᵥ y) (P *ᵥ y) = 0 := by rw [ip_conj, horth, star_zero]
  have e : nsq y = nsq (P *ᵥ y) + nsq ((1 - P) *ᵥ y) := by
    conv_lhs => rw [hsplit]
    simp only [nsq, ip_add_left, ip_add_right, horth, horth', add_zero, zero_add, Complex.add_re]
  rw [e]
  linarith [nsq_nonneg' ((1 - P) *ᵥ y)]

lemma eig_range (hV : V.Valid) (ψ : QCatCVQC.Bits V.h → ℂ) (hψ : ip ψ ψ = 1) (e : ℝ)
    (heig : V.op *ᵥ ψ = (e : ℂ) • ψ) : 0 ≤ e ∧ e ≤ 1 := by
  set M := V.Pacc * V.U * placeEmbed V.m 0 V.h with hM
  have hop : V.op = Mᴴ * M := by
    simp only [hM, BinAlg.op, Matrix.conjTranspose_mul, hV.2.1.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.Pacc V.Pacc, hV.2.1.2]
  have he : (e : ℂ) = ip (M *ᵥ ψ) (M *ᵥ ψ) := by
    have : ip ψ (V.op *ᵥ ψ) = (e : ℂ) := by rw [heig, ip_smul_right, hψ, mul_one]
    rw [← this, hop, ← Matrix.mulVec_mulVec, ip_mulVec, Matrix.conjTranspose_conjTranspose]
  have hre : e = nsq (M *ᵥ ψ) := by
    simp only [nsq]; rw [← he]; simp
  refine ⟨by rw [hre]; exact nsq_nonneg' _, ?_⟩
  rw [hre]
  have h1 : M *ᵥ ψ = V.Pacc *ᵥ (V.U *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)) := by
    simp only [hM, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  calc nsq (V.Pacc *ᵥ (V.U *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)))
      ≤ nsq (V.U *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)) := nsq_proj_le _ hV.2.1 _
    _ = nsq (placeEmbed V.m 0 V.h *ᵥ ψ) := by
        simp only [nsq]
        rw [ip_mulVec, Matrix.mulVec_mulVec]
        have hU := hV.1
        rw [Matrix.mem_unitaryGroup_iff'] at hU
        rw [show star V.U = V.Uᴴ from rfl] at hU
        rw [hU, Matrix.one_mulVec]
    _ = 1 := by simp only [nsq]; rw [ip_J V hV, hψ]; simp

lemma part4 (hV : V.Valid) (t : ℕ) (ht : 1 ≤ t) (ψ : QCatCVQC.Bits V.h → ℂ) (hψ : ip ψ ψ = 1)
    (e : ℝ) (heig : V.op *ᵥ ψ = (e : ℂ) • ψ) :
    (∑ L : QCatCVQC.Bits (2 * t), ∑ x ∈ veExtraSet t (veLast t L),
      if x.1 = t ∧ x.2.1 = false ∧ veLast t L = false then
        (veOut V t (proj ψ) L x).trace.re else 0) ≤ (5 / 8 : ℝ) ^ t := by
  have hp := ve_pair V hV ψ e hψ heig
  obtain ⟨he0, he1⟩ := eig_range V hV ψ hψ e heig
  set q := e / 2 + 1 / 4 with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hq1 : q ≤ 1 := by rw [hq]; linarith
  have hφ : q ^ 2 + (1 - q) ^ 2 ≤ 5 / 8 := by rw [hq]; nlinarith
  have hφ0 : 0 ≤ q ^ 2 + (1 - q) ^ 2 := by positivity
  have hL : ∀ L : QCatCVQC.Bits (2 * t), (∑ x ∈ veExtraSet t (veLast t L),
      if x.1 = t ∧ x.2.1 = false ∧ veLast t L = false then
        (veOut V t (proj ψ) L x).trace.re else 0) ≤
      (∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1))) *
        (q ^ 2 + (1 - q) ^ 2) ^ t := by
    intro L
    have hprod0 : 0 ≤ ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) :=
      Finset.prod_nonneg (fun k _ => fac_nonneg q hq0 hq1 _ _)
    cases hlast : veLast t L
    · obtain ⟨c, hc, hn⟩ := mainF_spec hp (bitsOf t L) (by simp [bitsOf]) t
      have hb : bitsOf t L (2 * t) = false := by rw [← veLast_eq t ht, hlast]
      have e1 : ∀ x ∈ veExtraSet t false, (if x.1 = t ∧ x.2.1 = false ∧ false = false then
          (veOut V t (proj ψ) L x).trace.re else 0) =
          (if x.1 = t ∧ x.2.1 = false then nsq (exF (vePiG V) (vePiR V) t x *ᵥ
            (c • st (vePiG V) q (lift V ψ) false)) else 0) := by
        intro x _
        simp only [and_true]
        split_ifs
        · rw [veOut_trace V hV, veKraus_eq, ← Matrix.mulVec_mulVec, hc, hb]
        · rfl
      rw [Finset.sum_congr rfl e1, reset_sum hp t ht c, ← hn, hb]
    · simp only [Bool.true_eq_false, and_false, if_false, Finset.sum_const_zero]
      exact mul_nonneg hprod0 (pow_nonneg hφ0 t)
  calc _ ≤ ∑ L : QCatCVQC.Bits (2 * t),
        (∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1))) *
          (q ^ 2 + (1 - q) ^ 2) ^ t := Finset.sum_le_sum (fun L _ => hL L)
    _ = (q ^ 2 + (1 - q) ^ 2) ^ t := by rw [← Finset.sum_mul, sum_L_prod, one_mul]
    _ ≤ (5 / 8 : ℝ) ^ t := pow_le_pow_left₀ hφ0 hφ t

end Part4b

/-! ### Part 3: Hoeffding -/

section Part3

open MeasureTheory ProbabilityTheory

lemma hoeffding_bern (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ) :
    q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (s * (0 - q)) ≤ Real.exp (s ^ 2 / 8) := by
  let μ : Measure Bool := ENNReal.ofReal q • Measure.dirac true +
    ENNReal.ofReal (1 - q) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    simp
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = q * f true + (1 - q) * f false := by
    intro f
    have hiμ : Integrable f μ := Integrable.of_finite
    have h1 : Integrable f (ENNReal.ofReal q • Measure.dirac true) :=
      hiμ.mono_measure (Measure.le_add_right le_rfl)
    have h2 : Integrable f (ENNReal.ofReal (1 - q) • Measure.dirac false) :=
      hiμ.mono_measure (Measure.le_add_left le_rfl)
    simp only [μ]
    rw [integral_add_measure h1 h2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith)]
    simp [smul_eq_mul]
  have hX : μ[X] = q := by rw [hint]; simp [X]
  have hsub := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (Measurable.of_discrete.aemeasurable) (ae_of_all _ (fun b => by cases b <;> simp [X]))).mgf_le s
  rw [hX] at hsub
  simp only [mgf] at hsub
  rw [hint] at hsub
  simp only [X, if_true, Bool.false_eq_true, if_false] at hsub
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp; norm_num
  rw [hc] at hsub
  calc q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (s * (0 - q))
      = q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (s * (0 - q)) := rfl
    _ ≤ Real.exp (1 / 4 * s ^ 2 / 2) := hsub
    _ = Real.exp (s ^ 2 / 8) := by congr 1; ring

lemma binomPMF_nonneg (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (X : ℕ) : 0 ≤ binomPMF n q X := by
  unfold binomPMF
  have : 0 ≤ 1 - q := by linarith
  positivity

lemma binom_mgf (n : ℕ) (q s : ℝ) :
    ∑ X ∈ Finset.range (n + 1), binomPMF n q X * Real.exp (s * (X - n * q)) =
      (q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (s * (0 - q))) ^ n := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro X hX
  have hXn : X ≤ n := by have := Finset.mem_range.mp hX; omega
  simp only [binomPMF, mul_pow, ← Real.exp_nat_mul]
  have hcast : ((n - X : ℕ) : ℝ) = (n : ℝ) - X := by push_cast [hXn]; ring
  rw [hcast]
  have : Real.exp (s * (X - n * q)) = Real.exp (X * (s * (1 - q))) *
      Real.exp (((n : ℝ) - X) * (s * (0 - q))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  ring

lemma binom_upper (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) (ha : 0 < a) :
    ∑ X ∈ Finset.range (n + 1), (if a ≤ (X : ℝ) - n * q then binomPMF n q X else 0) ≤
      Real.exp (-(2 * a ^ 2 / n)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set s := 4 * a / n with hs
  have hs0 : 0 ≤ s := by positivity
  calc ∑ X ∈ Finset.range (n + 1), (if a ≤ (X : ℝ) - n * q then binomPMF n q X else 0)
      ≤ ∑ X ∈ Finset.range (n + 1), binomPMF n q X * Real.exp (s * (X - n * q)) *
          Real.exp (-(s * a)) := by
        apply Finset.sum_le_sum
        intro X _
        have hb := binomPMF_nonneg n q hq0 hq1 X
        split_ifs with hX
        · rw [mul_assoc, ← Real.exp_add]
          have : 1 ≤ Real.exp (s * (X - n * q) + -(s * a)) := by
            apply Real.one_le_exp; nlinarith
          nlinarith
        · positivity
    _ = (q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (s * (0 - q))) ^ n *
          Real.exp (-(s * a)) := by rw [← Finset.sum_mul, binom_mgf]
    _ ≤ Real.exp (s ^ 2 / 8) ^ n * Real.exp (-(s * a)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have h1 : 0 ≤ q * Real.exp (s * (1 - q)) := by positivity
        have h2 : 0 ≤ (1 - q) * Real.exp (s * (0 - q)) := by
          have : 0 ≤ 1 - q := by linarith
          positivity
        exact pow_le_pow_left₀ (by linarith) (hoeffding_bern q hq0 hq1 s) n
    _ = Real.exp (-(2 * a ^ 2 / n)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [hs]
        field_simp
        ring

lemma binom_lower (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) (ha : 0 < a) :
    ∑ X ∈ Finset.range (n + 1), (if (X : ℝ) - n * q ≤ -a then binomPMF n q X else 0) ≤
      Real.exp (-(2 * a ^ 2 / n)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set s := -(4 * a / n) with hs
  have hs0 : s ≤ 0 := by
    have : 0 ≤ 4 * a / n := by positivity
    rw [hs]; linarith
  calc ∑ X ∈ Finset.range (n + 1), (if (X : ℝ) - n * q ≤ -a then binomPMF n q X else 0)
      ≤ ∑ X ∈ Finset.range (n + 1), binomPMF n q X * Real.exp (s * (X - n * q)) *
          Real.exp (s * a) := by
        apply Finset.sum_le_sum
        intro X _
        have hb := binomPMF_nonneg n q hq0 hq1 X
        split_ifs with hX
        · rw [mul_assoc, ← Real.exp_add]
          have : 1 ≤ Real.exp (s * (X - n * q) + s * a) := by
            apply Real.one_le_exp; nlinarith
          nlinarith
        · positivity
    _ = (q * Real.exp (s * (1 - q)) + (1 - q) * Real.exp (s * (0 - q))) ^ n *
          Real.exp (s * a) := by rw [← Finset.sum_mul, binom_mgf]
    _ ≤ Real.exp (s ^ 2 / 8) ^ n * Real.exp (s * a) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have h1 : 0 ≤ q * Real.exp (s * (1 - q)) := by positivity
        have h2 : 0 ≤ (1 - q) * Real.exp (s * (0 - q)) := by
          have : 0 ≤ 1 - q := by linarith
          positivity
        exact pow_le_pow_left₀ (by linarith) (hoeffding_bern q hq0 hq1 s) n
    _ = Real.exp (-(2 * a ^ 2 / n)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [hs]
        field_simp
        ring

lemma binom_two (n : ℕ) (hn : 0 < n) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) (ha : 0 < a) :
    ∑ X ∈ Finset.range (n + 1), (if a ≤ |(X : ℝ) - n * q| then binomPMF n q X else 0) ≤
      2 * Real.exp (-(2 * a ^ 2 / n)) := by
  calc ∑ X ∈ Finset.range (n + 1), (if a ≤ |(X : ℝ) - n * q| then binomPMF n q X else 0)
      ≤ ∑ X ∈ Finset.range (n + 1), ((if a ≤ (X : ℝ) - n * q then binomPMF n q X else 0) +
          (if (X : ℝ) - n * q ≤ -a then binomPMF n q X else 0)) := by
        apply Finset.sum_le_sum
        intro X _
        have hb := binomPMF_nonneg n q hq0 hq1 X
        split_ifs with h1 h2 h3 h3 h2 h3 <;> first | linarith | (exfalso; rw [le_abs] at h1; rcases h1 with h | h <;> linarith) | skip
    _ ≤ Real.exp (-(2 * a ^ 2 / n)) + Real.exp (-(2 * a ^ 2 / n)) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (binom_upper n hn q hq0 hq1 a ha) (binom_lower n hn q hq0 hq1 a ha)
    _ = _ := by ring

end Part3

/-! ### Numerics -/

section Num

lemma veT_facts (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) :
    1 ≤ veT ε δ ∧ Real.log (16 / δ) ≤ (veT ε δ : ℝ) * ε ^ 2 / 9 ∧
      Real.log (16 / δ) ≤ (veT ε δ : ℝ) * Real.log (8 / 5) ∧ 0 < Real.log (16 / δ) := by
  have hL : 0 < Real.log (16 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ.1]; linarith
  have hε2 : 0 < ε ^ 2 := pow_pos hε.1 2
  have hε0 : ε ≠ 0 := hε.1.ne'
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hA : 64 * Real.log (16 / δ) ≤ 64 / ε ^ 2 * Real.log (16 / δ) := by
    apply mul_le_mul_of_nonneg_right _ hL.le
    rw [le_div_iff₀ hε2]; nlinarith
  have hT : 64 / ε ^ 2 * Real.log (16 / δ) ≤ (veT ε δ : ℝ) := Nat.le_ceil _
  have hpos : 0 < 64 / ε ^ 2 * Real.log (16 / δ) := by positivity
  refine ⟨?_, ?_, ?_, hL⟩
  · have : 0 < veT ε δ := Nat.ceil_pos.mpr hpos
    omega
  · have h1 : 64 / ε ^ 2 * Real.log (16 / δ) * ε ^ 2 = 64 * Real.log (16 / δ) := by
      field_simp
    have h2 : 64 / ε ^ 2 * Real.log (16 / δ) * ε ^ 2 ≤ (veT ε δ : ℝ) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hT hε2.le
    rw [h1] at h2
    linarith
  · have hl : (3 / 8 : ℝ) ≤ Real.log (8 / 5) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 5 by norm_num)
      norm_num at this ⊢
      linarith
    have h3 : (64 : ℝ) * Real.log (16 / δ) * (3 / 8) ≤ (veT ε δ : ℝ) * Real.log (8 / 5) := by
      apply mul_le_mul (le_trans hA hT) hl (by norm_num) (Nat.cast_nonneg _)
    linarith

lemma exp_bound (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) :
    2 * Real.exp (-((veT ε δ : ℝ) * ε ^ 2 / 9)) ≤ δ / 8 := by
  obtain ⟨-, h2, -, -⟩ := veT_facts ε δ hε hδ
  have h4 : Real.exp (-((veT ε δ : ℝ) * ε ^ 2 / 9)) ≤ Real.exp (-Real.log (16 / δ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-Real.log (16 / δ)) = δ / 16 := by
    rw [Real.exp_neg, Real.exp_log (by have := hδ.1; positivity)]
    have := hδ.1.ne'
    field_simp
  linarith

lemma pow_bound (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) :
    (5 / 8 : ℝ) ^ veT ε δ ≤ δ / 8 := by
  obtain ⟨-, -, h3, -⟩ := veT_facts ε δ hε hδ
  have e1 : (5 / 8 : ℝ) ^ veT ε δ = Real.exp (-((veT ε δ : ℝ) * Real.log (8 / 5))) := by
    rw [← Real.exp_log (show (0 : ℝ) < (5 / 8) ^ veT ε δ by positivity), Real.log_pow]
    congr 1
    rw [show (5 / 8 : ℝ) = (8 / 5)⁻¹ by norm_num, Real.log_inv]
    ring
  have h4 : Real.exp (-((veT ε δ : ℝ) * Real.log (8 / 5))) ≤ Real.exp (-Real.log (16 / δ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-Real.log (16 / δ)) = δ / 16 := by
    rw [Real.exp_neg, Real.exp_log (by have := hδ.1; positivity)]
    have := hδ.1.ne'
    field_simp
  rw [e1]
  have := hδ.1
  linarith

end Num

end C8Aux


namespace C8Aux

/-! ### General events (Lemma 15) -/

section L15

lemma count_gen (t : ℕ) (ht : 1 ≤ t) (q : ℝ) (E : ℝ → Prop) [DecidablePred E] :
    ∑ L : QCatCVQC.Bits (2 * t), (if E (veEst t L) then
      ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) else 0) =
      ∑ X ∈ Finset.range (2 * t + 1), if E ((X : ℝ) / t - 1 / 2) then binomPMF (2 * t) q X else 0 := by
  let G : ℕ → ℝ := fun X => if E ((X : ℝ) / t - 1 / 2) then q ^ X * (1 - q) ^ (2 * t - X) else 0
  have h1 : ∀ L : QCatCVQC.Bits (2 * t), (if E (veEst t L) then
      ∏ k ∈ Finset.range (2 * t), fac q (bitsOf t L k) (bitsOf t L (k + 1)) else 0) =
      G (Finset.univ.filter (fun k => Dpat t L k = true)).card := by
    intro L
    rw [veEst_eq t ht, prod_fac_eq]
  simp_rw [h1]
  let eq : QCatCVQC.Bits (2 * t) ≃ (Fin (2 * t) → Bool) :=
    { toFun := Dpat t, invFun := Epat t, left_inv := E_D t, right_inv := D_E t }
  rw [Fintype.sum_equiv eq (fun L => G (Finset.univ.filter (fun k => Dpat t L k = true)).card)
    (fun d => G (Finset.univ.filter (fun k => d k = true)).card) (fun L => rfl)]
  rw [sum_bits_card]
  apply Finset.sum_congr rfl
  intro X _
  simp only [G, binomPMF]
  split_ifs <;> ring

variable (V : BinAlg)

lemma part1_gen (hV : V.Valid) (t : ℕ) (ht : 1 ≤ t) (J : Type) [Fintype J] [DecidableEq J]
    (ψs : J → QCatCVQC.Bits V.h → ℂ) (e : J → ℝ) (horth : OrthonormalFam ψs)
    (heig : ∀ j, V.op *ᵥ ψs j = (e j : ℂ) • ψs j) (α : J → ℂ) (E : ℝ → Prop) [DecidablePred E] :
    (∑ L : QCatCVQC.Bits (2 * t), if E (veEst t L) then
      ∑ x ∈ veExtraSet t (veLast t L), (veOut V t (proj (∑ j, α j • ψs j)) L x).trace.re else 0) =
      ∑ j, ‖α j‖ ^ 2 * ∑ X ∈ Finset.range (2 * t + 1),
        if E ((X : ℝ) / t - 1 / 2) then binomPMF (2 * t) (e j / 2 + 1 / 4) X else 0 := by
  have hpair : ∀ j, Pair (vePiG V) (vePiR V) (e j / 2 + 1 / 4) (lift V (ψs j)) := by
    intro j
    exact ve_pair V hV (ψs j) (e j) (by have := horth j j; simpa [ip] using this) (heig j)
  have hsplit : ∀ (L : QCatCVQC.Bits (2 * t)) (x : ℕ × Bool × QCatCVQC.Bits t),
      (veOut V t (proj (∑ j, α j • ψs j)) L x).trace.re =
        ∑ j, ‖α j‖ ^ 2 * nsq (veKraus V t L x *ᵥ lift V (ψs j)) := by
    intro L x
    rw [veOut_trace V hV, lift_sum, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    rw [nsq_sum_orth]
    · simp_rw [nsq_smul]
    · intro j k hjk
      obtain ⟨c1, b1, h1⟩ := K_form V (hpair j) t L x
      obtain ⟨c2, b2, h2⟩ := K_form V (hpair k) t L x
      rw [h1, h2, ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
        st_orth (hpair j) (hpair k) _ b1 b2]
      · simp
      · rw [ip_lift V hV]
        have := horth j k
        simpa [ip, hjk] using this
  simp_rw [hsplit]
  have hswap : ∀ L : QCatCVQC.Bits (2 * t), (if E (veEst t L) then
      ∑ x ∈ veExtraSet t (veLast t L), ∑ j, ‖α j‖ ^ 2 * nsq (veKraus V t L x *ᵥ lift V (ψs j))
      else 0) = ∑ j, ‖α j‖ ^ 2 * (if E (veEst t L) then
        ∏ k ∈ Finset.range (2 * t), fac (e j / 2 + 1 / 4) (bitsOf t L k) (bitsOf t L (k + 1))
        else 0) := by
    intro L
    split_ifs with hL
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum, sum_e V (hpair j) t ht L]
    · simp
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.mul_sum, count_gen t ht]

/-- The tail bound for one eigenvector: `Pr[ε < |P − e|] ≤ δ`. -/
lemma tail_one (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (ψ : QCatCVQC.Bits V.h → ℂ) (hψ : ip ψ ψ = 1) (e : ℝ) (heig : V.op *ᵥ ψ = (e : ℂ) • ψ) :
    ∑ X ∈ Finset.range (2 * veT ε δ + 1), (if ε < |(X : ℝ) / (veT ε δ) - 1 / 2 - e| then
      binomPMF (2 * veT ε δ) (e / 2 + 1 / 4) X else 0) ≤ δ := by
  set t := veT ε δ with htdef
  obtain ⟨ht, h2, -, -⟩ := veT_facts ε δ hε hδ
  obtain ⟨he0, he1⟩ := eig_range V hV ψ hψ e heig
  have hq0 : 0 ≤ e / 2 + 1 / 4 := by linarith
  have hq1 : e / 2 + 1 / 4 ≤ 1 := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ha : 0 < (t : ℝ) * ε := by have := hε.1; positivity
  have hb := binom_two (2 * t) (by omega) (e / 2 + 1 / 4) hq0 hq1 ((t : ℝ) * ε) ha
  have hle : ∀ X ∈ Finset.range (2 * t + 1), (if ε < |(X : ℝ) / t - 1 / 2 - e| then
      binomPMF (2 * t) (e / 2 + 1 / 4) X else 0) ≤
      (if (t : ℝ) * ε ≤ |(X : ℝ) - ((2 * t : ℕ) : ℝ) * (e / 2 + 1 / 4)| then
        binomPMF (2 * t) (e / 2 + 1 / 4) X else 0) := by
    intro X _
    have hx : (X : ℝ) / t - 1 / 2 - e = ((X : ℝ) - ((2 * t : ℕ) : ℝ) * (e / 2 + 1 / 4)) / t := by
      push_cast; field_simp; ring
    rw [hx, abs_div, abs_of_pos htpos]
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso; apply h2; rw [lt_div_iff₀ htpos] at h1; linarith
    · exact binomPMF_nonneg _ _ hq0 hq1 _
    · exact le_refl _
  calc _ ≤ ∑ X ∈ Finset.range (2 * t + 1), (if (t : ℝ) * ε ≤
        |(X : ℝ) - ((2 * t : ℕ) : ℝ) * (e / 2 + 1 / 4)| then
        binomPMF (2 * t) (e / 2 + 1 / 4) X else 0) := Finset.sum_le_sum hle
    _ ≤ 2 * Real.exp (-(2 * ((t : ℝ) * ε) ^ 2 / ((2 * t : ℕ) : ℝ))) := hb
    _ ≤ 2 * Real.exp (-((t : ℝ) * ε ^ 2 / 9)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have : 2 * ((t : ℝ) * ε) ^ 2 / ((2 * t : ℕ) : ℝ) = (t : ℝ) * ε ^ 2 := by
          push_cast; field_simp
        rw [this]
        have : 0 ≤ (t : ℝ) * ε ^ 2 := by positivity
        linarith
    _ ≤ δ / 8 := exp_bound ε δ hε hδ
    _ ≤ δ := by linarith [hδ.1]

end L15

end C8Aux


namespace C8Aux

section C4

lemma eig_decomp {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (φ : n → ℂ) :
    φ = ∑ j, (star (⇑(hA.eigenvectorBasis j) : n → ℂ) ⬝ᵥ φ) • (⇑(hA.eigenvectorBasis j) : n → ℂ) := by
  have h := (hA.eigenvectorBasis).sum_repr' (WithLp.toLp 2 φ)
  have h2 := congrArg (WithLp.ofLp) h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h2
  conv_lhs => rw [← h2]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma eig_orth {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    OrthonormalFam (fun j => (⇑(hA.eigenvectorBasis j) : n → ℂ)) := by
  intro i j
  have := (orthonormal_iff_ite.mp (hA.eigenvectorBasis).orthonormal) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  exact this

variable (V : BinAlg)

lemma op_herm (hV : V.Valid) : V.op.IsHermitian := by
  set M := V.Pacc * V.U * placeEmbed V.m 0 V.h with hM
  have hop : V.op = Mᴴ * M := by
    simp only [hM, BinAlg.op, Matrix.conjTranspose_mul, hV.2.1.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.Pacc V.Pacc, hV.2.1.2]
  rw [hop]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Tail bound at deviation `c ε` with `c ≥ 1/3`. -/
lemma tail_c (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (c : ℝ)
    (hc : 1 / 3 ≤ c) (ψ : QCatCVQC.Bits V.h → ℂ) (hψ : ip ψ ψ = 1) (e : ℝ)
    (heig : V.op *ᵥ ψ = (e : ℂ) • ψ) :
    ∑ X ∈ Finset.range (2 * veT ε δ + 1), (if c * ε ≤ |(X : ℝ) / (veT ε δ) - 1 / 2 - e| then
      binomPMF (2 * veT ε δ) (e / 2 + 1 / 4) X else 0) ≤ δ / 8 := by
  set t := veT ε δ with htdef
  obtain ⟨ht, -, -, -⟩ := veT_facts ε δ hε hδ
  obtain ⟨he0, he1⟩ := eig_range V hV ψ hψ e heig
  have hq0 : 0 ≤ e / 2 + 1 / 4 := by linarith
  have hq1 : e / 2 + 1 / 4 ≤ 1 := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hc0 : 0 < c := by linarith
  have ha : 0 < (t : ℝ) * (c * ε) := by have := hε.1; positivity
  have hb := binom_two (2 * t) (by omega) (e / 2 + 1 / 4) hq0 hq1 ((t : ℝ) * (c * ε)) ha
  have hle : ∀ X ∈ Finset.range (2 * t + 1), (if c * ε ≤ |(X : ℝ) / t - 1 / 2 - e| then
      binomPMF (2 * t) (e / 2 + 1 / 4) X else 0) ≤
      (if (t : ℝ) * (c * ε) ≤ |(X : ℝ) - ((2 * t : ℕ) : ℝ) * (e / 2 + 1 / 4)| then
        binomPMF (2 * t) (e / 2 + 1 / 4) X else 0) := by
    intro X _
    have hx : (X : ℝ) / t - 1 / 2 - e = ((X : ℝ) - ((2 * t : ℕ) : ℝ) * (e / 2 + 1 / 4)) / t := by
      push_cast; field_simp; ring
    rw [hx, abs_div, abs_of_pos htpos]
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso; apply h2; rw [le_div_iff₀ htpos] at h1; linarith
    · exact binomPMF_nonneg _ _ hq0 hq1 _
    · exact le_refl _
  calc _ ≤ ∑ X ∈ Finset.range (2 * t + 1), (if (t : ℝ) * (c * ε) ≤
        |(X : ℝ) - ((2 * t : ℕ) : ℝ) * (e / 2 + 1 / 4)| then
        binomPMF (2 * t) (e / 2 + 1 / 4) X else 0) := Finset.sum_le_sum hle
    _ ≤ 2 * Real.exp (-(2 * ((t : ℝ) * (c * ε)) ^ 2 / ((2 * t : ℕ) : ℝ))) := hb
    _ ≤ 2 * Real.exp (-((t : ℝ) * ε ^ 2 / 9)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have : 2 * ((t : ℝ) * (c * ε)) ^ 2 / ((2 * t : ℕ) : ℝ) = (t : ℝ) * c ^ 2 * ε ^ 2 := by
          push_cast; field_simp
        rw [this]
        have hc2 : 1 / 9 ≤ c ^ 2 := by nlinarith
        have : 0 ≤ (t : ℝ) * ε ^ 2 := by positivity
        nlinarith
    _ ≤ δ / 8 := exp_bound ε δ hε hδ

end C4

end C8Aux

open C8Aux in
/-- **Corollary 4** (arXiv:2602.09282v2, p. 80, PDF 83). Let `V` be a binary-outcome quantum
algorithm and `ValEst` [CMSZ22]'s probability estimation algorithm. If `|φ⟩` is a state with
`Pr[V(|φ⟩) = 1] ≥ 1 − η` and `√η ≤ ε/4`, then `Pr[|1 − p| ≥ ε : (p, ρ) ← ValEst^V(|φ⟩, ε, δ)] ≤
δ + √η`. -/
theorem solution (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1) (φ : QCatCVQC.Bits V.h → ℂ) (hφ : IsUnitVec φ) (η : ℝ) (hη0 : 0 ≤ η)
    (hacc : 1 - η ≤ expect V.op φ) (hηε : Real.sqrt η ≤ ε / 4) :
    veProb V ε δ (proj φ) (fun p => ε ≤ |1 - p|) ≤ δ + Real.sqrt η := by
  classical
  obtain ⟨ht, -, -, -⟩ := veT_facts ε δ hε hδ
  have hH := op_herm V hV
  set ψs : QCatCVQC.Bits V.h → QCatCVQC.Bits V.h → ℂ :=
    fun j => (⇑(hH.eigenvectorBasis j) : QCatCVQC.Bits V.h → ℂ) with hψs
  set e : QCatCVQC.Bits V.h → ℝ := hH.eigenvalues with he
  set α : QCatCVQC.Bits V.h → ℂ := fun j => star (ψs j) ⬝ᵥ φ with hα
  have horth : OrthonormalFam ψs := eig_orth V.op hH
  have heig : ∀ j, V.op *ᵥ ψs j = (e j : ℂ) • ψs j := by
    intro j
    simp only [hψs, he]
    rw [hH.mulVec_eigenvectorBasis]
    ext i
    simp [Complex.real_smul]
  have hφd : φ = ∑ j, α j • ψs j := eig_decomp V.op hH φ
  have hunitj : ∀ j, ip (ψs j) (ψs j) = 1 := by
    intro j; have := horth j j; simpa [ip] using this
  have hφ' : ip φ φ = 1 := hφ
  -- the weights sum to one
  have hw : ∑ j, ‖α j‖ ^ 2 = 1 := by
    have h1 : ip (∑ j, α j • ψs j) (∑ j, α j • ψs j) = 1 := by rw [← hφd]; exact hφ'
    rw [ip_sum_left] at h1
    simp_rw [ip_sum_right, ip_smul_left, ip_smul_right] at h1
    have h2 : ∀ j, ∑ k, star (α j) * (α k * ip (ψs j) (ψs k)) = star (α j) * α j := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [hunitj j, mul_one]
      · intro k _ hk
        have := horth j k
        simp only [ip, if_neg (Ne.symm hk)] at this ⊢
        rw [this]; ring
      · simp
    simp_rw [h2] at h1
    have h3 : ∀ j, star (α j) * α j = ((‖α j‖ ^ 2 : ℝ) : ℂ) := by
      intro j; rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [h3] at h1
    exact_mod_cast h1
  -- the expectation in the eigenbasis
  have hexp : expect V.op φ = ∑ j, ‖α j‖ ^ 2 * e j := by
    have hv : V.op *ᵥ φ = ∑ j, (α j * e j) • ψs j := by
      conv_lhs => rw [hφd]
      rw [Matrix.mulVec_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mulVec_smul, heig j, smul_smul]
    have hc : ∀ j, ip φ (ψs j) = star (α j) := by
      intro j
      simp only [hα, ip, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      apply Finset.sum_congr rfl; intro i _; ring
    have h1 : ip φ (V.op *ᵥ φ) = ∑ j, ((‖α j‖ ^ 2 * e j : ℝ) : ℂ) := by
      rw [hv, ip_sum_right]
      apply Finset.sum_congr rfl; intro j _
      rw [ip_smul_right, hc j, Complex.star_def,
        show α j * (e j : ℂ) * (starRingEnd ℂ) (α j) = (e j : ℂ) * (α j * (starRingEnd ℂ) (α j))
          by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have h2 : expect V.op φ = (ip φ (V.op *ᵥ φ)).re := rfl
    rw [h2, h1, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have he01 : ∀ j, 0 ≤ e j ∧ e j ≤ 1 := fun j => eig_range V hV (ψs j) (hunitj j) (e j) (heig j)
  -- bad weight is at most √η
  have hbad : (∑ j, if e j < 1 - Real.sqrt η then ‖α j‖ ^ 2 else 0) ≤ Real.sqrt η := by
    have hM : ∑ j, ‖α j‖ ^ 2 * (1 - e j) ≤ η := by
      have : ∑ j, ‖α j‖ ^ 2 * (1 - e j) = 1 - expect V.op φ := by
        rw [hexp]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw]
      linarith
    have hnn : ∀ j, 0 ≤ ‖α j‖ ^ 2 * (1 - e j) := fun j =>
      mul_nonneg (by positivity) (by linarith [(he01 j).2])
    rcases eq_or_lt_of_le hη0 with h0 | h0
    · subst h0
      simp only [Real.sqrt_zero, sub_zero] at hM ⊢
      have hz : ∀ j, ‖α j‖ ^ 2 * (1 - e j) = 0 := by
        intro j
        have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j) |>.mp
          (le_antisymm hM (Finset.sum_nonneg (fun j _ => hnn j))) j (Finset.mem_univ j)
        exact this
      apply le_of_eq
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hj
      · have := hz j
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exfalso; linarith
      · rfl
    · have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr h0
      have hle : ∀ j, (if e j < 1 - Real.sqrt η then ‖α j‖ ^ 2 else 0) * Real.sqrt η ≤
          ‖α j‖ ^ 2 * (1 - e j) := by
        intro j
        split_ifs with hj
        · apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        · rw [zero_mul]; exact hnn j
      have : (∑ j, if e j < 1 - Real.sqrt η then ‖α j‖ ^ 2 else 0) * Real.sqrt η ≤ η := by
        rw [Finset.sum_mul]; exact le_trans (Finset.sum_le_sum (fun j _ => hle j)) hM
      have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0
      nlinarith
  -- the estimator distribution
  have key := part1_gen V hV (veT ε δ) ht (QCatCVQC.Bits V.h) ψs e horth heig α
    (fun p => ε ≤ |1 - p|)
  have hv : veProb V ε δ (proj φ) (fun p => ε ≤ |1 - p|) =
      ∑ j, ‖α j‖ ^ 2 * ∑ X ∈ Finset.range (2 * veT ε δ + 1),
        if ε ≤ |1 - ((X : ℝ) / (veT ε δ) - 1 / 2)| then
          binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X else 0 := by
    rw [← key]
    conv_lhs => rw [hφd]
    simp only [veProb]
    try (apply Finset.sum_congr rfl; intro L _; congr 1)
  rw [hv]
  have hbound : ∀ j, (∑ X ∈ Finset.range (2 * veT ε δ + 1),
      if ε ≤ |1 - ((X : ℝ) / (veT ε δ) - 1 / 2)| then
        binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X else 0) ≤
      δ + (if e j < 1 - Real.sqrt η then 1 else 0) := by
    intro j
    obtain ⟨he0, he1⟩ := he01 j
    have hq0 : 0 ≤ e j / 2 + 1 / 4 := by linarith
    have hq1 : e j / 2 + 1 / 4 ≤ 1 := by linarith
    split_ifs with hout
    · have : (∑ X ∈ Finset.range (2 * veT ε δ + 1),
          if ε ≤ |1 - ((X : ℝ) / (veT ε δ) - 1 / 2)| then
            binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X else 0) ≤
          ∑ X ∈ Finset.range (2 * veT ε δ + 1), binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X := by
        apply Finset.sum_le_sum; intro X _
        split_ifs
        · exact le_refl _
        · exact binomPMF_nonneg _ _ hq0 hq1 _
      rw [binom_sum_one] at this
      linarith [hδ.1]
    · push Not at hout
      have h := tail_c V hV ε δ hε hδ (3 / 4) (by norm_num) (ψs j) (hunitj j) (e j) (heig j)
      have hmono : (∑ X ∈ Finset.range (2 * veT ε δ + 1),
          if ε ≤ |1 - ((X : ℝ) / (veT ε δ) - 1 / 2)| then
            binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X else 0) ≤
          ∑ X ∈ Finset.range (2 * veT ε δ + 1), (if 3 / 4 * ε ≤ |(X : ℝ) / (veT ε δ) - 1 / 2 - e j| then
            binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X else 0) := by
        apply Finset.sum_le_sum; intro X _
        split_ifs with h1 h2
        · exact le_refl _
        · exfalso; apply h2
          rw [le_abs] at h1 ⊢
          rcases h1 with h1 | h1
          · right; linarith
          · left; linarith
        · exact binomPMF_nonneg _ _ hq0 hq1 _
        · exact le_refl _
      linarith [hδ.1]
  calc ∑ j, ‖α j‖ ^ 2 * (∑ X ∈ Finset.range (2 * veT ε δ + 1),
        if ε ≤ |1 - ((X : ℝ) / (veT ε δ) - 1 / 2)| then
          binomPMF (2 * veT ε δ) (e j / 2 + 1 / 4) X else 0)
      ≤ ∑ j, ‖α j‖ ^ 2 * (δ + (if e j < 1 - Real.sqrt η then 1 else 0)) := by
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (hbound j) (by positivity)
    _ = δ * ∑ j, ‖α j‖ ^ 2 + ∑ j, (if e j < 1 - Real.sqrt η then ‖α j‖ ^ 2 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
    _ ≤ δ + Real.sqrt η := by rw [hw, mul_one]; linarith
