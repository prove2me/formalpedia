-- Prove2me | solution 1 for IspL2.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T13:24:24.873813+00:00
-- url     : https://prove2.me/submissions/addd90d7-d3be-46a4-8027-386c484d2093

/-
Ported from github.com/anthropics/formal-math, isp-hilbert-spaces/Minimal (commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b).
Copyright (c) 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0 (see that repository's LICENSE and NOTICE).
Modified for prove2.me (Lean 4.33.1, Mathlib 0df444a3): namespace IspMinimal renamed IspL2; imports re-pointed to the
published bundles Def_IspL2_* and statements Thm_IspL2_*; ite_eq_left / ite_eq_right / dite_eq_left written as
if_pos / if_neg / dif_pos; the development's theorems renamed *_dev; modules merged into one file and unused
declarations pruned.
-/
import Definitions.hex_0c.hex_f9.Def_IspL2_Blocks
import Theorems.hex_7d.hex_16.Thm_IspL2_exists_multipliers
import Mathlib

section
section
/-!
# Lemma 3.2 (step) of the paper: the set-up of its proof (x, y, y^D = 0, the operator S), on which (a) rests

Paper, Lemma 3.2 and its proof (condensed): "**Lemma 3.2 (step).** Let (K, t) be a block of dimension d, L = L(t), τ > 0, ‖t‖ + τ ≤ 1. There are
D ≥ 3, a block (K^D, S) and µ > 0 with: (a) ‖S − t ⊗ 1‖ ≤ τ, hence ‖S‖ ≤ 1. (b) Reach. … (c) Split. …
*Proof.* Take D, u_j from Lemma 3.1, Q = dD, and commuting operators x = t ⊗ 1,
(yv)_j = u_j t v_j + τ v_{j−1} (v_{−1} = 0).
*y^D = 0.* y − u_i x maps {v_j = 0, j < i} into {v_j = 0, j ≤ i}, so ∏_i (y − u_i x) = 0; by Lemma 3.1 and
x^d = 0 this product is y^D. *The operator S.* With e cyclic for t, the span of g_ij = x^i y^j [e]_0 (i < d, j < D)
is invariant under x, y, contains slot 0, and (y − u_j x)[b]_j = τ[b]_{j+1}; so the g_ij are a
basis. Let R g_{d−1,j} = g_{0,j+1} (with g_{0,D} = 0), R g_ij = 0 otherwise, and S = x + εR with
ε > 0, ε‖R‖ ≤ τ. Then S^{i+dj}[e]_0 = ε^j g_ij, so (K^D, S) is a block and S^d = εy. (a) ‖S − x‖ = ε‖R‖ ≤ τ and
‖S‖ ≤ ‖t‖ + τ ≤ 1."

Lean, in this file:
* `x = lift d t` (from `Minimal.Slots`) and `yOp t u η = coord (j ↦ u_j • t) + η • shift`, so
  `(yOp t u η v)_j = u_j t v_j + η v_{j−1}`; the paper's `y` is `yOp t u τ`.  `yOp_commute`: x, y commute.
* `flagProd y x u i = (y − u_{i−1} x) ⋯ (y − u_0 x)`, `homogenise`: if `∏(1 − u_j z) ≡ 1 mod z^d` and
  `x^d = 0` then this product is `y^D`; `yOp_pow_eq_zero`: `y^D = 0` ("maps {v_j = 0, j < i} into
  {v_j = 0, j ≤ i}" is `flagProd_apply_eq_zero`).
* `span_lift_yOp`: the `g_ij = x^i y^j [e]_0` span `K^D`.
* `exists_chain` (abstract): for commuting nilpotents `x` (order d) and `y` (order D) on a space of
  dimension dD spanned by the `x^i y^j e`, the operator `R` with `R g_{d−1,j} = g_{0,j+1}`, `R g_ij = 0`
  otherwise, makes `S = x + εR` a block of size `dD` with `S^d = ε y`, for every `ε ≠ 0`.
* `exists_S`: assembled for `K^D`, together with the two facts used in (b):
  `(y^d v)_0 = 0` (`yOp_pow_apply_zero`) and `y^d [b]_{D−1} = 0` (`yOp_pow_sing_last`).
Part (a) proper (`‖S − x‖ ≤ τ` with `ε‖R‖ ≤ τ`, and `‖S‖ ≤ 1`) is concluded in `Minimal.Lemma2`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

/-- The ordered product `(Φ - w (k-1) • T) * ... * (Φ - w 0 • T)`; with `Φ = y`, `T = x`, `w = u` this
is the paper's `∏_{i<k} (y − u_i x)`. -/
def flagProd {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (w : ℕ → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => (Φ - w k • T) * flagProd Φ T w k

section Y

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- The diagonal part `(u_j t)_j` of `y`, i.e. `t ⊗ diag(u)`. -/
def yDiag (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => u t • T)

/-- Paper: `(y v)_j = u_j t v_j + τ v_{j−1}` (`v_{−1} = 0`); here with a general complex weight `η` in
place of `τ`. -/
def yOp (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) : Pw d K →L[ℂ] Pw d K :=
  yDiag T u + η • shift d K

@[simp] theorem yDiag_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yDiag T u ξ t = u t • T (ξ t) := rfl

theorem yOp_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yOp T u η ξ t = u t • T (ξ t) + η • shift d K ξ t := rfl

end Y

/-- The homogenisation of `p` in degree `k`, evaluated at `(T, Φ)`. -/
private def homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (p : ℂ[X]) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j • (T ^ j * Φ ^ (k - j))

private theorem homog_step {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T)
    (p : ℂ[X]) (k : ℕ) (hp : p.coeff (k + 1) = 0) (c : ℂ) :
    (Φ - c • T) * homog Φ T p k = homog Φ T (p * (1 - C c * X)) (k + 1) := by
  have h1 : Φ * homog Φ T p k = homog Φ T p (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ _ (k + 1), hp, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_smul_comm, ← mul_assoc, (hc.pow_right j).eq, mul_assoc, ← pow_succ',
      Nat.succ_sub hj']
  have h2 : T * homog Φ T p k = homog Φ T (p * X) (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
    simp only [coeff_mul_X, mul_coeff_zero, coeff_X_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
  have h3 : p * (1 - C c * X) = p - C c * (p * X) := by ring
  rw [sub_mul, smul_mul_assoc, h1, h2, h3]
  unfold homog
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub, coeff_C_mul, sub_smul, mul_smul]

private theorem roots_natDegree_le (w : ℕ → ℂ) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - C (w i) * X : ℂ[X])).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    compute_degree

private theorem flagProd_eq_homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A)
    (hc : Commute Φ T) (w : ℕ → ℂ) (k : ℕ) :
    flagProd Φ T w k = homog Φ T (∏ i ∈ Finset.range k, (1 - C (w i) * X)) k := by
  induction k with
  | zero => simp [flagProd, homog]
  | succ k ih =>
    rw [flagProd, ih, Finset.prod_range_succ, homog_step Φ T hc]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (roots_natDegree_le w k))

theorem homogenise {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T) (q : ℕ)
    (hT : T ^ q = 0) (w : ℕ → ℂ) (n : ℕ)
    (hw : (X : ℂ[X]) ^ q ∣ (∏ k ∈ Finset.range n, (1 - C (w k) * X)) - 1) :
    flagProd Φ T w n = Φ ^ n := by
  rw [flagProd_eq_homog Φ T hc]
  generalize (∏ k ∈ Finset.range n, (1 - C (w k) * X : ℂ[X])) = P at hw
  rw [X_pow_dvd_iff] at hw
  have h1 : homog Φ T P n = homog Φ T 1 n := by
    unfold homog
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_ge j q with h | h
    · have := hw j h
      rw [coeff_sub, sub_eq_zero] at this
      rw [this]
    · rw [pow_eq_zero_of_le h hT]
      simp
  rw [h1]
  unfold homog
  rw [Finset.sum_range_succ']
  simp [coeff_one]


section NextAlg

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

theorem yOp_commute (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) :
    Commute (yOp T u η) (lift d T) := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, yOp_apply, lift_apply,
    lift_apply, yOp_apply, map_add, map_smul, map_smul]
  induction t using Fin.cases with
  | zero => simp
  | succ s => simp

/-- If `ζ` vanishes below `k` then its shift vanishes below `k + 1`. -/
private theorem shift_eq_zero (ζ : Pw d K) (k : ℕ) (h : ∀ s : Fin (d + 1), s.val < k → ζ s = 0)
    (s : Fin (d + 1)) (hs : s.val < k + 1) : shift d K ζ s = 0 := by
  induction s using Fin.cases with
  | zero => rfl
  | succ s =>
    rw [shift_apply_succ]
    apply h
    simp only [Fin.val_succ] at hs
    simp only [Fin.val_castSucc]
    omega

private theorem flagProd_apply_eq_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (w : ℕ → ℂ) (hw : ∀ s : Fin (d + 1), w s.val = u s) (k : ℕ) (ξ : Pw d K) :
    ∀ s : Fin (d + 1), s.val < k → flagProd (yOp T u η) (lift d T) w k ξ s = 0 := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have e : flagProd (yOp T u η) (lift d T) w (k + 1) ξ s =
        u s • T (flagProd (yOp T u η) (lift d T) w k ξ s)
          + η • shift d K (flagProd (yOp T u η) (lift d T) w k ξ) s
          - w k • T (flagProd (yOp T u η) (lift d T) w k ξ s) := rfl
    rw [e, shift_eq_zero _ k ih s hs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · rw [ih s h]; simp
    · rw [← h, hw s]; simp

theorem yOp_pow_eq_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) : yOp T u η ^ (d + 1) = 0 := by
  let w : ℕ → ℂ := fun k => if h : k < d + 1 then u ⟨k, h⟩ else 0
  have hw : ∀ s : Fin (d + 1), w s.val = u s := fun s => by simp only [w, dif_pos s.isLt]
  have h := homogenise (yOp T u η) (lift d T) (yOp_commute T u η) q
    (by rw [lift_pow, hT, lift_zero]) w (d + 1) (by
      rw [Finset.prod_range]
      simpa only [hw] using hu)
  rw [← h]
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  exact flagProd_apply_eq_zero T u η w hw (d + 1) ξ t t.isLt

private theorem yOp_pow_apply_zero' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) (n : ℕ) : (yOp T u η ^ n) ξ 0 = (u 0) ^ n • (T ^ n) (ξ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, yOp_apply, ih, shift_apply_zero, smul_zero,
      add_zero, map_smul, smul_smul, pow_succ' (u 0), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_apply_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) : (yOp T u η ^ q) ξ 0 = 0 := by
  rw [yOp_pow_apply_zero', hT]
  simp

private theorem yOp_sing_last (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (v : K) :
    yOp T u η (sing (Fin.last d) v) = sing (Fin.last d) (u (Fin.last d) • T v) := by
  refine PiLp.ext fun t => ?_
  have hs : shift d K (sing (Fin.last d) v) t = 0 := by
    induction t using Fin.cases with
    | zero => rfl
    | succ s => rw [shift_apply_succ, sing_apply_ne (Fin.castSucc_lt_last s).ne]
  rw [yOp_apply, hs, smul_zero, add_zero]
  by_cases h : t = Fin.last d
  · subst h; rw [sing_apply_self, sing_apply_self]
  · rw [sing_apply_ne h, sing_apply_ne h, map_zero, smul_zero]

private theorem yOp_pow_sing_last' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) (n : ℕ) : (yOp T u η ^ n) (sing (Fin.last d) v) =
      sing (Fin.last d) ((u (Fin.last d)) ^ n • (T ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, yOp_sing_last, map_smul T, smul_smul,
      pow_succ' (u _), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_sing_last (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) : (yOp T u η ^ q) (sing (Fin.last d) v) = 0 := by
  rw [yOp_pow_sing_last', hT]
  simp

/-- `Φ ^ i (sing 0 x0)` vanishes above `i` and equals `η ^ i • x0` at `i`. -/
private theorem yOp_pow_sing_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (x0 : K)
    (i : ℕ) : (∀ s : Fin (d + 1), i < s.val → (yOp T u η ^ i) (sing 0 x0) s = 0) ∧
      ∀ s : Fin (d + 1), s.val = i → (yOp T u η ^ i) (sing 0 x0) s = η ^ i • x0 := by
  induction i with
  | zero =>
    constructor
    · intro s hs
      rw [pow_zero, one_apply_eq_self]
      exact sing_apply_ne (by rintro rfl; simp at hs) _
    · intro s hs
      have : s = 0 := Fin.ext hs
      subst this
      simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h1 _ (by simp only [Fin.val_castSucc]; omega)]
        simp
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp at hs
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h2 _ (by simp only [Fin.val_castSucc]; omega), smul_smul,
          pow_succ' η]
        simp

private theorem sum_sing (ξ : Pw d K) : ∑ s, sing s (ξ s) = ξ := by
  refine PiLp.ext fun t => ?_
  have : (∑ s, sing s (ξ s) : Pw d K) t = ∑ s, (sing s (ξ s) : Pw d K) t :=
    map_sum (prj t) (fun s => (sing s (ξ s) : Pw d K)) Finset.univ
  rw [this, Finset.sum_eq_single t]
  · exact sing_apply_self _ _
  · intro s _ hs
    exact sing_apply_ne hs.symm _
  · simp

theorem span_lift_yOp (T : K →L[ℂ] K) (q : ℕ) (x0 : K)
    (hx0 : Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (hη : η ≠ 0) :
    Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) with hW
  have key : ∀ n : ℕ, ∀ i : Fin (d + 1), i.val = n → ∀ v : K, (sing i v : Pw d K) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have hgen : ∀ a : Fin q, (sing i ((T ^ (a : ℕ)) x0) : Pw d K) ∈ W := by
        intro a
        set ζ : Pw d K := (lift d T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0)) with hζ
        have hζW : ζ ∈ W := Submodule.subset_span ⟨(a, i), rfl⟩
        have hζs : ∀ s, ζ s = (T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0) s) := by
          intro s
          rw [hζ, lift_pow, lift_apply]
        have hrest : ∑ s ∈ Finset.univ.erase i, (sing s (ζ s) : Pw d K) ∈ W := by
          refine Submodule.sum_mem _ fun s hs => ?_
          have hne : s.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact ih s.val (hi ▸ h) s rfl _
          · rw [hζs, (yOp_pow_sing_zero T u η x0 i).1 s h, map_zero, map_zero]
            exact W.zero_mem
        have hsum := sum_sing ζ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have h1 : (sing i (ζ i) : Pw d K) ∈ W := by
          rw [eq_sub_of_add_eq hsum]
          exact W.sub_mem hζW hrest
        rw [hζs, (yOp_pow_sing_zero T u η x0 i).2 i rfl, map_smul, map_smul] at h1
        exact (W.smul_mem_iff (pow_ne_zero _ hη)).mp h1
      intro v
      have hv : v ∈ Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) := by
        rw [hx0]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact hgen a
      | zero => rw [map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  rw [eq_top_iff]
  intro ξ _
  rw [← sum_sing ξ]
  exact Submodule.sum_mem _ fun s _ => key s.val s rfl _


end NextAlg

/-- Paper, proof of Lemma 3.2, "The operator S", abstract core: "Let R g_{d−1,j} = g_{0,j+1}, R g_ij = 0
for i < d − 1 … S = x + εR … S^{i+dj}[e]_0 = ε^j g_ij … (K^D, S) is a block … S^d = εy."  Here `L` is
the paper's `x`, `Φ` is `y`, `q` is `d`, `e` is `[e]_0` and the basis is `b (a, i) = x^a y^i e`. -/
theorem exists_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D) (hc : Commute Φ L)
    (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (L + ε • R) (q * D) ∧ (L + ε • R) ^ q = ε • Φ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  -- (1)
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  refine ⟨R, fun ε hε => ?_⟩
  set T : E →L[ℂ] E := L + ε • R with hT
  have hTapp : ∀ v, T v = L v + ε • R v := fun v => rfl
  have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
    intro A n v
    rw [pow_succ']
    rfl
  -- (2)
  have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
    intro a i
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      rw [hpow, ih (by omega), hTapp, h1 a i (by omega), if_neg (by omega), smul_zero, add_zero,
        hpow]
  -- (3)
  have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
    intro i
    rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), if_pos rfl, ← hpow, hL]
    simp
  -- (4)
  have h4 : T ^ (r + 1) = ε • Φ := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rw [hb]
    change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
    have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
      rw [← h2 a i ha]
      change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
      rw [← pow_add, ← pow_add, add_comm]
    have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
      rw [hpow]
      change (Φ * L ^ a) _ = (L ^ a * Φ) _
      rw [(hc.pow_right a).eq]
    rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
  refine ⟨?_, h4⟩
  -- (5)
  have h5 : T ^ ((r + 1) * D) = 0 := by
    rw [pow_mul, h4, _root_.smul_pow, hΦ, smul_zero]
  -- (6)
  refine isBlock_of_cyclic (x0 := e) hfin h5 ?_
  let F : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval T f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨a, ha⟩, ⟨i, hi⟩⟩, rfl⟩
    refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
    rw [map_smul]
    change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, h4, _root_.smul_pow]
    change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
    rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
  intro ξ
  exact hF (Submodule.mem_top (x := ξ))


section Assemble

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- Paper, proof of Lemma 3.2 ("y^D = 0", "The operator S") assembled on `K^D`: given a block `(K, t)` of size `q`, multipliers `u` as in
Lemma 3.1 (with `D = d + 1 ≥ 2q + 1`… only the congruence is used here) and a weight `η ≠ 0`, there is
`R` such that for every `ε ≠ 0`, `S = x + εR` is a block of size `Q = q(d+1)` with `S^q = ε y`. -/
theorem exists_S (T : K →L[ℂ] K) (q : ℕ) (hT : IsBlock T q) (hq : 1 ≤ q)
    (u : Fin (d + 1) → ℂ) (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) (η : ℂ) (hη : η ≠ 0) :
    ∃ R : Pw d K →L[ℂ] Pw d K, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (lift d T + ε • R) (q * (d + 1)) ∧ (lift d T + ε • R) ^ q = ε • yOp T u η := by
  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq
  obtain ⟨x0, hcyc, -⟩ := hT
  exact exists_chain (lift d T) (yOp T u η) q (d + 1) hq (by omega)
    (yOp_commute T u η) (by rw [lift_pow, hT0, lift_zero]) (yOp_pow_eq_zero T q hT0 u η hu)
    (by rw [finrank_Pw, hfin]) (sing 0 x0)
    (span_lift_yOp T q x0 (span_pow_of_cyclic hT0 hcyc) u η hη)

end Assemble

end IspL2
end

end
end

section
section
/-!
# Lemma 3.2(b) of the paper: Reach

Paper, Lemma 3.2(b) and its proof (condensed): "(b) *Reach.* If ‖v‖, ‖w‖ ≤ 2 and ‖V⁻v‖, ‖V⁺w‖ ≥ ½, some A ∈ I₁(S) has Re⟨Av, w⟩ ≥ µ.
*Proof.* S^{d²} = ε^d y^d. As (yv)_0 = −t v_0, vectors in ran S^{d²} have v_0 = 0. As
y[b]_{D−1} = [tb]_{D−1}, the last slot lies in ker S^{d²} = ran S^{Q−d²}. If v_0 ≠ 0 then
ℂ[S]v = ran S^k with k ≤ d² − 1, so S²ℂ[S]v ⊇ ran S^{d²+1} ⊇ ran S^{Q−d²} ∋ [w_{D−1}]_{D−1}, using
Q − d² ≥ d² + d. Thus φ(v, w) = max_{A ∈ I₁(S)} Re⟨Av, w⟩ is positive on the set of pairs in (b);
it is continuous and that set is compact; let µ be the minimum of φ on it."

Lean:
* `qual_reach` — the algebra: if `v_0 ≠ 0` and `w_{D−1} ≠ 0` then some `A ∈ S²ℂ[S]` has
  `⟪w, A v⟫ ≠ 0` (indeed `A v = [w_{D−1}]_{D−1}`), via `IsBlock.reach` with `k = d²`,
  `(y^d v)_0 = 0` and `y^d [b]_{D−1} = 0`.
* `reach_of_qual` — the compactness: on the compact set
  `{(v, w) : ‖v‖ ≤ 2, ‖w‖ ≤ 2, ‖V⁻v‖ ≥ ½, ‖V⁺w‖ ≥ ½}` the open sets
  `U_n = {(v, w) : ∃ A ∈ I₁(S), Re⟪w, A v⟫ > 1/(n+1)}` increase and cover, so one of them covers;
  `µ := 1/(n+1)`.  (This replaces "let µ be the minimum of φ" by the
  equivalent finite-subcover argument; no maximum function φ is defined.)
Inner products: the paper's `Re⟨Av, w⟩` is Mathlib's `(⟪w, A v⟫_ℂ).re`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

section Qual

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- Paper (b), the algebraic half: `v_0 ≠ 0`, `w_{D−1} ≠ 0` ⇒ some `A ∈ S²ℂ[S]` has `⟪w, Av⟫ ≠ 0`. -/
theorem qual_reach (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) (ξ ζ : Pw d K) (hξ : ξ 0 ≠ 0) (hζ : ζ (Fin.last d) ≠ 0) :
    ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, _root_.smul_pow]
  have hqd : 2 * (q * q) + 1 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q hd
    nlinarith
  obtain ⟨A, hA, hAξ⟩ := hB.reach (q * q) hqd ξ
    (sing (Fin.last d) (ζ (Fin.last d)))
    (fun w hw => hξ (by
      rw [← hw, hk, _root_.smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, _root_.smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  refine ⟨A, hA, ?_⟩
  rw [hAξ, inner_sing]
  exact fun h => hζ (inner_self_eq_zero.1 h)

end Qual

section Compact

private theorem rescale_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : E →L[ℂ] E} (hS : S ∈ Alg2 T) {ξ η : E} (hw : ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ S' ∈ I1 T, 0 < (⟪η, S' ξ⟫_ℂ).re := by
  set w := ⟪η, S ξ⟫_ℂ with hwdef
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact hw (by simp [hwdef])
  have hr : 0 < (‖w‖ * ‖S‖)⁻¹ := by positivity
  refine ⟨((((‖w‖ * ‖S‖)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) w) • S, ⟨smul_mem_Alg2 _ hS, ?_⟩, ?_⟩
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le]
    apply le_of_eq
    field_simp
  · rw [_root_.smul_apply, inner_smul_right, ← hwdef, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

/-- Paper (b), the compactness half, for a general finite-dimensional `E` with two maps `Pm, Pp`
(later `V⁻, V⁺`): if `Pm v ≠ 0, Pp w ≠ 0 ⇒ ∃ A ∈ T²ℂ[T], ⟪w, Av⟫ ≠ 0`, then there is `µ > 0` with:
`‖v‖, ‖w‖ ≤ 2`, `‖Pm v‖, ‖Pp w‖ ≥ ½` ⇒ `∃ A ∈ I₁(T), Re⟪w, Av⟫ ≥ µ`. -/
theorem reach_of_qual {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (Pm Pp : E →L[ℂ] F)
    (h : ∀ ξ η : E, Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ Alg2 T, ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ η : E, ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ I1 T, μ ≤ (⟪η, S ξ⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ S ∈ I1 T, 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro m n hmn z ⟨S, hS, hz⟩
    exact ⟨S, hS, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h2
      linarith
    obtain ⟨S, hS, hw⟩ := h _ _ h1' h2'
    obtain ⟨S', hS', hpos⟩ := rescale_phase hS hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩

end Compact

end IspL2
end

end
end

section
section
/-!
# Lemma 3.2(c) of the paper: Split

Paper, Lemma 3.2(c) and its proof (condensed): "(c) *Split.* For A± ∈ I₁(t) some G ∈ I₁(S) has ‖G − A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊‖ ≤ 24Lτ.
*Proof.* Let σ = E₊ − E₋, Z = xσ. Then ‖y − Z‖ ≤ 2τ, ‖y‖ ≤ 2, Z² ± xZ = 2x²E±. So
W± = ½(y² ± Sy) ∈ S²ℂ[S] (as y = S^d/ε) and ‖W± − x²E±‖ ≤ ½(6τ + 3τ). Put
G₀ = Σ± p_{A±}(S) W± and C = Σ± p_{A±}(x) x² E± = A₋ ⊕ 0 ⊕ ⋯ ⊕ A₊. By (1),
‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β := 12Lτ. As ‖C‖ ≤ 1, G = G₀/(1 + β) ∈ I₁(S) and ‖G − C‖ ≤ 24Lτ."

Lean: `split` below proves this statement, for any `S` with the properties that the proof of Lemma 3.2 provides (listed in
`split`'s docstring), with `sepOp d A₊ A₋` for `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` and the constant `24 * L * τ`,
following the same route: `sigma`, `Zop` (= xσ), `norm_y_sub_Z_le` (‖y − Z‖ ≤ 2τ), `norm_yOp_le_two`,
`Z_sq_add_smul_xZ` (Z² + eZx = 2x²E_e for e = ±1), `Wop`, `Wop_mem` (W± ∈ S²ℂ[S] from S^d = εy),
`norm_W_sub_le`, then `G₀`, `β = 12Lτ` and `G = G₀/(1+β)`.
The constants are the paper's: ‖y² − Z²‖ ≤ ‖y‖‖y − Z‖ + ‖y − Z‖‖Z‖ ≤ 6τ and
‖Sy − xZ‖ = ‖S(y − Z) + (S − x)Z‖ ≤ 2τ + τ = 3τ (using ‖S‖ ≤ 1 from (a)), so
‖W± − x²E±‖ ≤ ½(6τ + 3τ), each sign contributes (9/2 + 1)Lτ, and ‖G₀ − C‖ ≤ 11Lτ ≤ β = 12Lτ.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

section NormAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The following proof tracks that of `norm_mul_le_of_le` in Mathlib,
-- Mathlib/Analysis/Normed/Ring/Basic.lean:
--   Copyright (c) 2018 Patrick Massot. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Patrick Massot, Johannes Hölzl
theorem norm_mul_le_of_le {A B : E →L[ℂ] E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem norm_smul_half (A : E →L[ℂ] E) : ‖(1 / 2 : ℂ) • A‖ = ‖A‖ / 2 := by
  rw [norm_smul]
  simp
  ring

/-- The norm computation of (c) in the abstract: the paper's "‖W± − x²E±‖ ≤ ½(6τ + 3τ)" for
`W = ½(y² + e Sy)` against `½(Z² + e xZ)`, from `‖y‖ ≤ 2, ‖Z‖ ≤ 1, ‖S‖ ≤ 1, ‖y − Z‖ ≤ 2τ, ‖S − x‖ ≤ τ`. -/
theorem norm_W_sub_aux (y Z S x : E →L[ℂ] E) (e : ℂ) (he : ‖e‖ = 1) (τ : ℝ)
    (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1) (hS1 : ‖S‖ ≤ 1) (hyZ : ‖y - Z‖ ≤ 2 * τ) (hS : ‖S - x‖ ≤ τ) :
    ‖(1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z))‖ ≤
      (6 * τ + 3 * τ) / 2 := by
  -- ‖y² − Z²‖ = ‖y(y − Z) + (y − Z)Z‖ ≤ 2·2τ + 2τ·1
  have h1 : ‖y * y - Z * Z‖ ≤ 6 * τ := by
    have : y * y - Z * Z = y * (y - Z) + (y - Z) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hy hyZ
    have k2 := norm_mul_le_of_le hyZ hZ
    linarith
  -- ‖Sy − xZ‖ = ‖S(y − Z) + (S − x)Z‖ ≤ 1·2τ + τ·1
  have h2 : ‖S * y - x * Z‖ ≤ 3 * τ := by
    have : S * y - x * Z = S * (y - Z) + (S - x) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hS1 hyZ
    have k2 := norm_mul_le_of_le hS hZ
    linarith
  have hid : (1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z)) =
      (1 / 2 : ℂ) • ((y * y - Z * Z) + e • (S * y - x * Z)) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hid, norm_smul_half]
  have h3 : ‖y * y - Z * Z + e • (S * y - x * Z)‖ ≤ 6 * τ + 3 * τ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, one_mul]
    linarith
  linarith

/-- `A(W − W') + (A − B)W' = AW − BW'` with the corresponding norm bound. -/
theorem norm_mul_sub_mul_le (A B W W' : E →L[ℂ] E) {a c w δ : ℝ} (hA : ‖A‖ ≤ a)
    (hAB : ‖A - B‖ ≤ c) (hW : ‖W - W'‖ ≤ δ) (hW' : ‖W'‖ ≤ w) :
    ‖A * W - B * W'‖ ≤ a * δ + c * w := by
  have : A * W - B * W' = A * (W - W') + (A - B) * W' := by rw [mul_sub, sub_mul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hA hW
  have k2 := norm_mul_le_of_le hAB hW'
  linarith

end NormAlgebra

section Split

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- `σ_j`: `+1` on the last slot, `−1` on slot 0, `0` elsewhere (the diagonal of `σ = E₊ − E₋`). -/
def sigma (d : ℕ) (j : Fin (d + 1)) : ℂ := if j = Fin.last d then 1 else if j = 0 then -1 else 0

/-- Paper: `Z = xσ`, i.e. `(Z v)_j = σ_j t v_j`. -/
def Zop (d : ℕ) (t : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun j => sigma d j • t)

/-- `x² E_s` for a slot `s`: `t²` in slot `s`, zero elsewhere. -/
def x2E (d : ℕ) (t : K →L[ℂ] K) (s : Fin (d + 1)) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => if j = s then t * t else 0)

/-- Paper: `W± = ½ (y² ± S y)`, with `e = ±1`. -/
def Wop (y S : Pw d K →L[ℂ] Pw d K) (e : ℂ) : Pw d K →L[ℂ] Pw d K :=
  (1 / 2 : ℂ) • (y * y + e • (S * y))

theorem sigma_last : sigma d (Fin.last d) = 1 := by
  unfold sigma; rw [if_pos rfl]

theorem sigma_zero (hd : 1 ≤ d) : sigma d 0 = -1 := by
  unfold sigma; rw [if_neg (zero_ne_last hd), if_pos rfl]

theorem sigma_other {j : Fin (d + 1)} (hl : j ≠ Fin.last d) (h0 : j ≠ 0) : sigma d j = 0 := by
  unfold sigma; rw [if_neg hl, if_neg h0]

theorem norm_sigma_le_one (j : Fin (d + 1)) : ‖sigma d j‖ ≤ 1 := by
  unfold sigma; split_ifs <;> simp

/-- `σ_j² + σ_j = 2·[j = last]`. -/
theorem sigma_rel_plus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + 1 * sigma d j = if j = Fin.last d then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, if_pos rfl]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, if_neg hl]; norm_num
    · rw [sigma_other hl h0, if_neg hl]; norm_num

/-- `σ_j² − σ_j = 2·[j = 0]`. -/
theorem sigma_rel_minus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + (-1) * sigma d j = if j = 0 then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, if_neg (zero_ne_last hd).symm]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, if_pos rfl]; norm_num
    · rw [sigma_other hl h0, if_neg h0]; norm_num

omit [FiniteDimensional ℂ K] in
/-- Paper: "Z² ± xZ = 2x²E±", as `Z² + e•(xZ) = 2 • x²E_s` whenever `σ_j² + eσ_j = 2·[j = s]`. -/
theorem Z_sq_add_smul_xZ (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    Zop d t * Zop d t + e • (lift d t * Zop d t) = (2 : ℂ) • x2E d t s := by
  unfold Zop lift x2E
  rw [coord_mul, coord_mul, coord_smul, coord_add, coord_smul]
  refine coord_congr fun j => ?_
  have h := hrel j
  rw [smul_mul_smul_comm, mul_smul_comm, smul_smul, ← add_smul, ← sq, h]
  split_ifs <;> simp

omit [FiniteDimensional ℂ K] in
theorem norm_Zop_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) : ‖Zop d t‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (norm_sigma_le_one j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [FiniteDimensional ℂ K] in
theorem norm_x2E_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (s : Fin (d + 1)) : ‖x2E d t s‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  split_ifs
  · exact norm_mul_le_of_le ht ht |>.trans (by norm_num)
  · simp

omit [FiniteDimensional ℂ K] in
theorem norm_yDiag_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) : ‖yDiag t u‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (hu j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- Paper: "‖y‖ ≤ 2" (from `|u_j| ≤ 1`, `‖t‖ ≤ 1`, `‖η‖ ≤ 1`). -/
theorem norm_yOp_le_two (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (η : ℂ) (hη : ‖η‖ ≤ 1) : ‖yOp t u η‖ ≤ 2 := by
  unfold yOp
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_yDiag_le t ht u hu
  have h2 : ‖η • shift d K‖ ≤ 1 :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _)
      zero_le_one).trans (by norm_num))
  linarith

/-- Paper: "‖y − Z‖ ≤ 2τ". -/
theorem norm_y_sub_Z_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ) :
    ‖yOp t u η - Zop d t‖ ≤ 2 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have e1 : yOp t u η - Zop d t = coord (fun j => (u j - sigma d j) • t) + η • shift d K := by
    unfold yOp yDiag Zop
    rw [add_sub_right_comm, coord_sub]
    congr 1
    exact coord_congr fun j => (sub_smul _ _ _).symm
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => (u j - sigma d j) • t)‖ ≤ τ := by
    refine norm_coord_le _ _ fun j => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma_last, hul, sub_self, norm_zero]; exact hτ
    · by_cases h0 : j = 0
      · subst h0; rw [sigma_zero hd, hu0, sub_self, norm_zero]; exact hτ
      · rw [sigma_other hl h0, sub_zero]; exact hu j h0 hl
  have h2 : ‖η • shift d K‖ ≤ τ :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _) hτ).trans
      (by simp))
  linarith

/-- Paper: "W± ∈ S²ℂ[S] (as y = S^d/ε)". -/
theorem Wop_mem {S y : Pw d K →L[ℂ] Pw d K} {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0)
    (hpow : S ^ q = ε • y) (e : ℂ) : Wop y S e ∈ Alg2 S := by
  have hy : y = ε⁻¹ • S ^ q := by
    rw [hpow, smul_smul, inv_mul_cancel₀ hε, one_smul]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  unfold Wop
  refine smul_mem_Alg2 _ (add_mem_Alg2 ?_ (smul_mem_Alg2 _ ?_))
  · rw [hy, smul_mul_smul_comm, ← pow_add, show r + 1 + (r + 1) = 2 * r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)
  · rw [hy, mul_smul_comm, ← pow_succ', show r + 1 + 1 = r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)

omit [FiniteDimensional ℂ K] in
/-- `x²E_s = ½ (Z² + e xZ)`. -/
theorem x2E_eq (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    x2E d t s = (1 / 2 : ℂ) • (Zop d t * Zop d t + e • (lift d t * Zop d t)) := by
  rw [Z_sq_add_smul_xZ t e s hrel, smul_smul]
  norm_num

/-- Paper: "‖W± − x²E±‖ ≤ ½(6τ + 3τ)". -/
theorem norm_W_sub_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    ‖Wop (yOp t u η) S e - x2E d t s‖ ≤ (6 * τ + 3 * τ) / 2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0]; simp
    by_cases hl : j = Fin.last d
    · rw [hl, hul]; simp
    exact (hu j h0 hl).trans hτ1
  rw [x2E_eq t e s hrel, Wop]
  exact norm_W_sub_aux _ _ _ _ e he τ (norm_yOp_le_two t ht u hu1 η (hη.trans hτ1))
    (norm_Zop_le t ht) hS1 (norm_y_sub_Z_le hd t ht u hu0 hul τ hu η hη) hS

/-- One sign of (c): for `A = p(t)t²` with `Σ(i+1)|c_i| ≤ L` (as for `A ∈ I₁(t)` under `CoeffBound t L`),
`G_e := p(S) W_e` is in `S²ℂ[S]` and within `(9/2 + 1)Lτ` of `p(x) x² E_s` = "A in slot s"
(Paper: "By (1)"). -/
theorem split_one_sign (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0)
    (L : ℝ) (p : ℂ[X]) (hp : l1 p + ell p ≤ L) (A : K →L[ℂ] K) (hA : A = aeval t (X ^ 2 * p)) :
    aeval S p * Wop (yOp t u η) S e ∈ Alg2 S ∧
    ‖aeval S p * Wop (yOp t u η) S e - coord (fun j => if j = s then A else 0)‖
      ≤ (9 / 2 + 1) * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL : 0 ≤ L := (add_nonneg (l1_nonneg p) (ell_nonneg p)).trans hp
  refine ⟨aeval_mul_mem_Alg2 p (Wop_mem hq hε hpow e), ?_⟩
  have hx : ‖lift d t‖ ≤ 1 := (norm_lift_le t).trans ht
  -- C_e = p(x) x² E_s
  have hC : coord (fun j => if j = s then A else 0) = aeval (lift d t) p * x2E d t s := by
    rw [aeval_lift]
    unfold lift x2E
    rw [coord_mul]
    refine coord_congr fun j => ?_
    split_ifs
    · rw [hA, mul_comm (X ^ 2) p, map_mul, map_pow, aeval_X, pow_two]
    · rw [mul_zero]
  rw [hC]
  -- ‖p(S)(W − x²E) + (p(S) − p(x)) x²E‖ ≤ L · 9τ/2 + Lτ · 1
  have h := norm_mul_sub_mul_le (aeval S p) (aeval (lift d t) p) (Wop (yOp t u η) S e) (x2E d t s)
    (norm_aeval_le_of_coeff hp S hS1) (norm_aeval_sub_le_of_coeff hp S (lift d t) hS1 hx)
    (norm_W_sub_le hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 e he s hrel) (norm_x2E_le t ht s)
  have k3 : L * ‖S - lift d t‖ * 1 ≤ L * τ := by
    rw [mul_one]; exact mul_le_mul_of_nonneg_left hS hL
  linarith

/-- **Lemma 3.2(c) (Split)** of the paper, for the operator `S` built in the proof of Lemma 3.2: for `A₊, A₋ ∈ I₁(t)` there
is `G ∈ I₁(S)` with `‖G − (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊)‖ ≤ 24 L τ`.  Hypotheses: `D = d + 1 ≥ 2`, `‖t‖ ≤ 1`,
`u` as in Lemma 3.1 with bound `τ ≤ 1`, the shift weight `η` with `‖η‖ ≤ τ` (the paper takes `η = τ`),
`‖S − x‖ ≤ τ`, `‖S‖ ≤ 1`, `S^q = ε y` with `ε ≠ 0`, `q ≥ 1`, and `CoeffBound t L` (i.e. `L = L(t)`). -/
theorem split (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (L : ℝ) (hL : CoeffBound t L) (Ap Am : K →L[ℂ] K) (hAp : Ap ∈ I1 t) (hAm : Am ∈ I1 t) :
    ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL1 : 1 ≤ L := hL.1
  obtain ⟨pp, hpp, hppL⟩ := hL.2 Ap hAp
  obtain ⟨pm, hpm, hpmL⟩ := hL.2 Am hAm
  -- G₀ = G₊ + G₋, C = C₊ + C₋
  set Gp := aeval S pp * Wop (yOp t u η) S 1
  set Gm := aeval S pm * Wop (yOp t u η) S (-1)
  set Cp : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = Fin.last d then Ap else 0)
  set Cm : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = 0 then Am else 0)
  set C := sepOp d Ap Am
  obtain ⟨hGp, hGp'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow 1
    (by simp) (Fin.last d) (sigma_rel_plus hd) L pp hppL Ap hpp
  obtain ⟨hGm, hGm'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow (-1)
    (by simp) 0 (sigma_rel_minus hd) L pm hpmL Am hpm
  have hC : C = Cp + Cm := by
    simp only [C, Cp, Cm, sepOp, coord_add]
    refine coord_congr fun j => ?_
    by_cases hl : j = Fin.last d
    · subst hl; simp [(zero_ne_last hd).symm]
    · simp [hl]
  -- Paper: ‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β := 12Lτ
  set β : ℝ := 12 * L * τ
  have hβ : 0 ≤ β := by positivity
  have hG0C : ‖(Gp + Gm) - C‖ ≤ β := by
    have : Gp + Gm - C = (Gp - Cp) + (Gm - Cm) := by rw [hC]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ 12 * L * τ
    nlinarith
  -- Paper: "As ‖C‖ ≤ 1, G = G₀/(1+β) ∈ I₁(S) and ‖G − C‖ ≤ β‖G‖ + β ≤ 24Lτ."
  have hC1 : ‖C‖ ≤ 1 := norm_sepOp_le Ap Am 1 hAp.2 hAm.2
  have hc0 : (0 : ℝ) < 1 + β := by positivity
  set c : ℝ := (1 + β)⁻¹
  have hcβ : (c : ℂ) + (c : ℂ) * (β : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    have : c + c * β = 1 := by
      rw [show c + c * β = c * (1 + β) by ring]
      exact inv_mul_cancel₀ hc0.ne'
    rw [this, Complex.ofReal_one]
  refine ⟨(c : ℂ) • (Gp + Gm), ⟨smul_mem_Alg2 _ (add_mem_Alg2 hGp hGm), ?_⟩, ?_⟩
  · -- ‖G‖ ≤ (‖C‖ + β)/(1 + β) ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0, mul_one]
    have := norm_le_norm_add_norm_sub' (Gp + Gm) C
    linarith
  · -- ‖G − C‖ = ‖G₀ − C − βC‖/(1 + β) ≤ 2β/(1 + β) ≤ 24Lτ
    have hid : (c : ℂ) • (Gp + Gm) - C = (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) := by
      have e1 : (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) =
          (c : ℂ) • (Gp + Gm) - ((c : ℂ) • C + ((c : ℂ) * (β : ℂ)) • C) := by
        rw [smul_sub, smul_sub, smul_smul]
        abel
      rw [e1]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      rw [add_apply, smul_apply, smul_apply, ← add_smul, hcβ, one_smul]
    rw [hid, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have : β * ‖C‖ ≤ β := mul_le_of_le_one_right hβ hC1
    show _ ≤ (1 + 12 * L * τ) * (24 * L * τ)
    nlinarith

end Split

end IspL2
end

end
end

section
section
/-!
# Lemma 3.2 (step) of the paper, assembled

Paper: "**Lemma 3.2 (step).** Let (K, t) be a block of dimension d, L = L(t), τ > 0, ‖t‖ + τ ≤ 1. There are D ≥ 3,
a block (K^D, S) and µ > 0 with:
(a) ‖S − t ⊗ 1‖ ≤ τ, hence ‖S‖ ≤ 1.
(b) *Reach.* If ‖v‖, ‖w‖ ≤ 2 and ‖V⁻v‖, ‖V⁺w‖ ≥ ½, some A ∈ I₁(S) has Re⟨Av, w⟩ ≥ µ.
(c) *Split.* For A± ∈ I₁(t) some G ∈ I₁(S) has ‖G − A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊‖ ≤ 24Lτ."

Lean: `lemma2`.  `K^D` is `Pw d K` with `D = d + 1` (so "D ≥ 3" is `2 ≤ d`), `t ⊗ 1` is `lift d t`,
`L(t)` is `Lconst t`, `Re⟨Av, w⟩` is `(⟪w, A v⟫_ℂ).re`, `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` is `sepOp d A₊ A₋`.
Here the block `(K, t)` has dimension `q`; the conclusion records the size `Q = q·D` of the block `(K^D, S)`,
which the Construction needs to iterate.  `τ ≤ 1`, needed where Lemma 3.1
(`τ ∈ (0, 1]`) and the estimates of (c) are invoked, follows from `‖t‖ + τ ≤ 1`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

private theorem step_eps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℂ] E)
    {σ : ℝ} (hσ : 0 < σ) : ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε • R‖ ≤ σ := by
  have hR : 0 < ‖R‖ + 1 := by positivity
  have he : 0 < σ / (‖R‖ + 1) := div_pos hσ hR
  refine ⟨((σ / (‖R‖ + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 he.ne', ?_⟩
  refine (ContinuousLinearMap.opNorm_smul_le _ R).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg he.le, div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith [norm_nonneg R]

/-- **Lemma 3.2 (step)** of the paper. -/
theorem lemma2_dev {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
      IsBlock S (q * (d + 1)) ∧
      -- (a)
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      -- (b) Reach
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      -- (c) Split
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd, hd1, u, hu0, hul, hur, hu⟩ := exists_multipliers q τ hτ
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hR⟩ := exists_S t q ht hq u hu (τ : ℂ) hη0
  obtain ⟨ε, hε0, hε⟩ := step_eps R hτ
  obtain ⟨hblock, hpow⟩ := hR ε hε0
  set S := lift d t + ε • R with hSdef
  have hsub : S - lift d t = ε • R := by rw [hSdef, add_sub_cancel_left]
  have ha : ‖S - lift d t‖ ≤ τ := by rw [hsub]; exact hε
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (lift d t)
    have := norm_lift_le (d := d) t
    linarith
  -- (b): qualitative statement, then compactness
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reach t q ht.pow_eq_zero hq hd u (τ : ℂ) ε S hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual S (Vminus d K) (Vplus d K) hqual
  refine ⟨d, by omega, S, μ, hμ, hblock, ha, hS1, hreach, fun Ap Am hAp hAm => ?_⟩
  exact split hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 hq hε0 hpow (Lconst t)
    (Lconst_spec t) Ap Am hAp hAm

end IspL2
end

end
end

section
open scoped InnerProductSpace
open IspL2

theorem solution {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
      IsBlock S (q * (d + 1)) ∧
      -- (a)
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      -- (b) Reach
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      -- (c) Split
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) := by
  apply IspL2.lemma2_dev <;> assumption

end
