-- Prove2me | solution 1 for HybridXorLift.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T02:24:49.084465+00:00
-- url     : https://prove2.me/submissions/86ecd1fe-728f-4833-b8a0-6eae1e0b64c3

import Mathlib
import Definitions.hex_27.hex_e3.Def_HybridXorLift_psi
import Definitions.hex_14.hex_f7.Def_HybridXorLift_likelihood
import Definitions.hex_0b.hex_5b.Def_HybridXorLift_cubeAvg
import Definitions.hex_2f.hex_ec.Def_HybridXorLift_delta
import Definitions.hex_78.hex_c0.Def_HybridXorLift_avgLikelihood
import Definitions.hex_a7.hex_59.Def_HybridXorLift_phi
import Definitions.hex_ec.hex_33.Def_HybridXorLift_queryWeightAt
import Definitions.hex_07.hex_bb.Def_HybridXorLift_encodeStep
import Definitions.hex_d4.hex_8e.Def_HybridXorLift_ParallelHybridAlg_histories
import Definitions.hex_ab.hex_fe.Def_HybridXorLift_ParallelHybridAlg_SlotsAtMost
import Definitions.hex_42.hex_dc.Def_HybridXorLift_potentialAt
import Definitions.hex_53.hex_5c.Def_HybridXorLift_simProb
import Definitions.hex_82.hex_9a.Def_HybridXorLift_IsGood
import Definitions.hex_27.hex_39.Def_HybridXorLift_ParallelHybridAlg_terminals
import Definitions.hex_be.hex_a8.Def_HybridXorLift_badProb
import Definitions.hex_b0.hex_0b.Def_HybridXorLift_revealed
import Definitions.hex_bb.hex_9f.Def_HybridXorLift_ParallelHybridAlg_cost
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_5f.hex_ea.Def_HybridXorLift_tvDist
import Definitions.hex_57.hex_f0.Def_NoPerfectRandComp_Reps
import Definitions.hex_8c.hex_6d.Def_HybridXorLift_xorComp
import Definitions.hex_f0.hex_1f.Def_HybridXorLift_ParallelHybridAlg_outProb
import Definitions.hex_a9.hex_9f.Def_HybridXorLift_HybridAlg_outProb
import Definitions.hex_01.hex_38.Def_HybridXorLift_HybridAlg_cost
import Definitions.hex_10.hex_1a.Def_HybridXorLift_HybridAlg_RoundsAtMost
import Definitions.hex_8a.hex_c3.Def_HybridXorLift_hybridQ

set_option autoImplicit false

namespace HybridXorLift
namespace L32

/-! ### Generic slicing along one position -/

section Generic

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos]

/-- flip the bit at position `p` -/
def flp (p : Pos) (x : Pos → Bool) : Pos → Bool := Function.update x p (!x p)

lemma flp_flp (p : Pos) (x : Pos → Bool) : flp p (flp p x) = x := by
  unfold flp
  funext q
  by_cases hq : q = p
  · subst hq; simp
  · simp [Function.update_of_ne hq]

def flpE (p : Pos) : (Pos → Bool) ≃ (Pos → Bool) :=
  ⟨flp p, flp p, flp_flp p, flp_flp p⟩

lemma sum_flp {R : Type} [AddCommMonoid R] (p : Pos) (f : (Pos → Bool) → R) :
    ∑ x, f (flp p x) = ∑ x, f x :=
  Equiv.sum_comp (flpE p) f

/-- independence of the bit at `p` -/
def Ind {R : Type} (p : Pos) (F : (Pos → Bool) → R) : Prop :=
  ∀ x b, F (Function.update x p b) = F x

lemma pair_sum {R : Type} [AddCommMonoid R] (p : Pos) (g : (Pos → Bool) → R) (x : Pos → Bool) :
    g x + g (flp p x) = ∑ b, g (Function.update x p b) := by
  rw [Fintype.sum_bool]
  unfold flp
  cases hx : x p
  · rw [show Function.update x p false = x by rw [← hx]; exact Function.update_eq_self p x]
    simp [add_comm]
  · rw [show Function.update x p true = x by rw [← hx]; exact Function.update_eq_self p x]
    simp

lemma two_sum {R : Type} [CommRing R] (p : Pos) (g F : (Pos → Bool) → R) (hF : Ind p F) :
    2 * ∑ x, g x * F x = ∑ x, (∑ b, g (Function.update x p b)) * F x := by
  have h1 : ∑ x, g x * F x = ∑ x, g (flp p x) * F x := by
    rw [← sum_flp p (fun x => g x * F x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold flp; rw [hF]
  rw [two_mul]
  conv_lhs => rw [show ∑ x, g x * F x + ∑ x, g x * F x =
    ∑ x, g x * F x + ∑ x, g (flp p x) * F x by rw [← h1]]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_mul, pair_sum]

lemma half_sum {R : Type} [CommRing R] (p : Pos) (H : (Pos → Bool) → R) (hH : Ind p H) (a : Bool) :
    ∑ y, H y = 2 * ∑ y, (if a = y p then H y else 0) := by
  have hsplit : ∑ y, H y = ∑ y, (if a = y p then H y else 0) + ∑ y, (if a = y p then 0 else H y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have h2 : ∑ y, (if a = y p then (0 : R) else H y) = ∑ y, (if a = y p then H y else 0) := by
    rw [← sum_flp p (fun y => if a = y p then (0 : R) else H y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : flp p y p = !y p := by simp [flp]
    have e2 : H (flp p y) = H y := by unfold flp; rw [hH]
    simp only [e1, e2]
    cases a <;> cases y p <;> simp
  rw [hsplit, h2, two_mul]

lemma ind_update {R : Type} (p : Pos) (F : (Pos → Bool) → R) (b : Bool) :
    Ind p (fun x => F (Function.update x p b)) := by
  intro x b'
  simp only [Function.update_idem]

/-! ### Kernels and quadratic forms -/

/-- the quadratic form of a real kernel -/
noncomputable def form (G : (Pos → Bool) → (Pos → Bool) → ℝ) (c : (Pos → Bool) → ℂ) : ℝ :=
  (∑ x, ∑ y, (starRingEnd ℂ) (c x) * (G x y : ℂ) * c y).re

lemma form_lin (G₁ G₂ : (Pos → Bool) → (Pos → Bool) → ℝ) (a b : ℝ) (c : (Pos → Bool) → ℂ) :
    form (fun x y => a * G₁ x y + b * G₂ x y) c = a * form G₁ c + b * form G₂ c := by
  unfold form
  have : ∀ x y, (starRingEnd ℂ) (c x) * ((a * G₁ x y + b * G₂ x y : ℝ) : ℂ) * c y =
      (a : ℂ) * ((starRingEnd ℂ) (c x) * (G₁ x y : ℂ) * c y) +
      (b : ℂ) * ((starRingEnd ℂ) (c x) * (G₂ x y : ℂ) * c y) := by
    intro x y; push_cast; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.re_ofReal_mul]

/-- the slicing operation `T(G, M)(x, y) = M(x_p, y_p) G(x[p:=0], y[p:=0])` -/
def Tk (p : Pos) (G : (Pos → Bool) → (Pos → Bool) → ℝ) (M : Bool → Bool → ℝ) :
    (Pos → Bool) → (Pos → Bool) → ℝ :=
  fun x y => M (x p) (y p) * G (Function.update x p false) (Function.update y p false)

lemma form_Tk (p : Pos) (G : (Pos → Bool) → (Pos → Bool) → ℝ) (hG : ∀ c, 0 ≤ form G c)
    (hloc : ∀ x y, x p ≠ y p → G x y = 0)
    (hinv : ∀ x y, x p = y p → G x y = G (Function.update x p false) (Function.update y p false))
    (u : Bool → ℝ) (c : (Pos → Bool) → ℂ) :
    0 ≤ form (Tk p G fun b b' => u b * u b') c := by
  set G₀ : (Pos → Bool) → (Pos → Bool) → ℝ :=
    fun x y => G (Function.update x p false) (Function.update y p false) with hG₀
  set e : (Pos → Bool) → ℂ := fun y => ∑ b, (u b : ℂ) * c (Function.update y p b) with he
  have he_ind : Ind p e := by
    intro y b'; simp only [he, Function.update_idem]
  have hconj_ind : Ind p (fun x => (starRingEnd ℂ) (e x)) := by
    intro y b'; simp only [he_ind y b']
  -- inner sums
  have hin : ∀ x, 2 * ∑ y, ((u (y p) : ℂ) * c y) * (G₀ x y : ℂ) = ∑ y, e y * (G₀ x y : ℂ) := by
    intro x
    rw [two_sum p (fun y => (u (y p) : ℂ) * c y) (fun y => (G₀ x y : ℂ))]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp [he]
    · intro y b; simp only [hG₀, Function.update_idem]
  have hout : ∀ F : (Pos → Bool) → ℂ, Ind p F →
      2 * ∑ x, ((starRingEnd ℂ) (c x) * (u (x p) : ℂ)) * F x =
        ∑ x, (starRingEnd ℂ) (e x) * F x := by
    intro F hF
    rw [two_sum p (fun x => (starRingEnd ℂ) (c x) * (u (x p) : ℂ)) F hF]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp [he, map_sum, mul_comm]
  -- the main identity
  have key : 4 * ∑ x, ∑ y, (starRingEnd ℂ) (c x) * ((Tk p G fun b b' => u b * u b') x y : ℂ) * c y =
      ∑ x, ∑ y, (starRingEnd ℂ) (e x) * (G₀ x y : ℂ) * e y := by
    have s1 : ∀ x, ∑ y, (starRingEnd ℂ) (c x) * ((Tk p G fun b b' => u b * u b') x y : ℂ) * c y =
        ((starRingEnd ℂ) (c x) * (u (x p) : ℂ)) *
          ∑ y, ((u (y p) : ℂ) * c y) * (G₀ x y : ℂ) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Tk, hG₀]; push_cast; ring
    simp only [s1]
    have s2 : (4 : ℂ) = 2 * 2 := by norm_num
    rw [s2, mul_assoc, Finset.mul_sum]
    simp only [show ∀ x, 2 * (((starRingEnd ℂ) (c x) * (u (x p) : ℂ)) *
        ∑ y, ((u (y p) : ℂ) * c y) * (G₀ x y : ℂ)) =
        ((starRingEnd ℂ) (c x) * (u (x p) : ℂ)) * ∑ y, e y * (G₀ x y : ℂ) from
      fun x => by rw [← hin x]; ring]
    rw [hout (fun x => ∑ y, e y * (G₀ x y : ℂ))]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    · intro x b
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hG₀, Function.update_idem]
  -- reduce to the form of G at e
  have key2 : ∑ x, ∑ y, (starRingEnd ℂ) (e x) * (G₀ x y : ℂ) * e y =
      2 * ∑ x, ∑ y, (starRingEnd ℂ) (e x) * (G x y : ℂ) * e y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [half_sum p (fun y => (starRingEnd ℂ) (e x) * (G₀ x y : ℂ) * e y) ?_ (x p)]
    · congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hxy
      · rw [hinv x y hxy]
      · rw [hloc x y hxy]; simp
    · intro y b
      simp only [hG₀, Function.update_idem, he_ind y b]
  have h4 : 4 * form (Tk p G fun b b' => u b * u b') c = 2 * form G e := by
    unfold form
    have := congrArg Complex.re key
    rw [key2] at this
    simpa [Complex.re_ofReal_mul] using this
  have := hG e
  linarith


lemma form_diag (d : (Pos → Bool) → ℝ) (c : (Pos → Bool) → ℂ) :
    form (fun x y => if x = y then d x else 0) c = ∑ x, d x * ‖c x‖ ^ 2 := by
  unfold form
  have : ∀ x, ∑ y, (starRingEnd ℂ) (c x) * (((if x = y then d x else 0 : ℝ)) : ℂ) * c y =
      ((d x * ‖c x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp only [if_pos rfl]
      push_cast
      rw [mul_comm ((starRingEnd ℂ) (c x)), mul_assoc, Complex.conj_mul']
    · intro y _ hy
      rw [if_neg (Ne.symm hy)]; simp
    · simp
  simp only [this]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-! ### The kernels -/

/-- one-bit kernel with parameter `τ` -/
noncomputable def Lk (τ : ℝ) (b b' : Bool) : ℝ := if b = b' then Real.cosh τ else -Real.sinh τ

/-- one-bit sign -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- one-bit diagonal sign kernel -/
def Zk (b b' : Bool) : ℝ := if b = b' then sg b else 0

noncomputable def KP (τ : ℝ) (P : Finset Pos) (x y : Pos → Bool) : ℝ :=
  if ∀ p ∉ P, x p = y p then ∏ p ∈ P, Lk τ (x p) (y p) else 0

def DP (P : Finset Pos) (x y : Pos → Bool) : ℝ :=
  if x = y then ∏ p ∈ P, sg (x p) else 0

lemma upd_ne {p q : Pos} (h : q ≠ p) (x : Pos → Bool) (b : Bool) :
    Function.update x p b q = x q := Function.update_of_ne h b x

lemma KP_loc (τ : ℝ) {P : Finset Pos} {p : Pos} (hp : p ∉ P) (x y : Pos → Bool) (h : x p ≠ y p) :
    KP τ P x y = 0 := by
  unfold KP
  rw [if_neg]
  intro hc; exact h (hc p hp)

lemma DP_loc {P : Finset Pos} {p : Pos} (x y : Pos → Bool) (h : x p ≠ y p) : DP P x y = 0 := by
  unfold DP
  rw [if_neg]
  intro hc; exact h (by rw [hc])

lemma prod_upd {P : Finset Pos} {p : Pos} (hp : p ∉ P) (f : Bool → Bool → ℝ) (x y : Pos → Bool) :
    ∏ q ∈ P, f (Function.update x p false q) (Function.update y p false q) =
      ∏ q ∈ P, f (x q) (y q) := by
  refine Finset.prod_congr rfl fun q hq => ?_
  have : q ≠ p := fun e => hp (e ▸ hq)
  rw [upd_ne this, upd_ne this]

lemma KP_inv (τ : ℝ) {P : Finset Pos} {p : Pos} (hp : p ∉ P) (x y : Pos → Bool) (h : x p = y p) :
    KP τ P x y = KP τ P (Function.update x p false) (Function.update y p false) := by
  unfold KP
  have hc : (∀ q ∉ P, x q = y q) ↔
      (∀ q ∉ P, Function.update x p false q = Function.update y p false q) := by
    constructor
    · intro hc q hq
      by_cases hqp : q = p
      · subst hqp; simp
      · rw [upd_ne hqp, upd_ne hqp]; exact hc q hq
    · intro hc q hq
      by_cases hqp : q = p
      · subst hqp; exact h
      · have := hc q hq; rwa [upd_ne hqp, upd_ne hqp] at this
  by_cases h1 : ∀ q ∉ P, x q = y q
  · rw [if_pos h1, if_pos (hc.1 h1), prod_upd hp]
  · rw [if_neg h1, if_neg (mt hc.2 h1)]

lemma upd_eq_iff {p : Pos} (x y : Pos → Bool) (h : x p = y p) :
    x = y ↔ Function.update x p false = Function.update y p false := by
  constructor
  · intro e; rw [e]
  · intro e
    funext q
    by_cases hqp : q = p
    · subst hqp; exact h
    · have := congrFun e q; rwa [upd_ne hqp, upd_ne hqp] at this

lemma DP_inv {P : Finset Pos} {p : Pos} (hp : p ∉ P) (x y : Pos → Bool) (h : x p = y p) :
    DP P x y = DP P (Function.update x p false) (Function.update y p false) := by
  unfold DP
  by_cases h1 : x = y
  · rw [if_pos h1, if_pos ((upd_eq_iff x y h).1 h1)]
    rw [prod_upd hp (fun b _ => sg b) x x]
  · rw [if_neg h1, if_neg (mt (upd_eq_iff x y h).2 h1)]

lemma KP_insert (τ : ℝ) {P : Finset Pos} {p : Pos} (hp : p ∉ P) (x y : Pos → Bool) :
    KP τ (insert p P) x y = Tk p (KP τ P) (Lk τ) x y := by
  unfold Tk KP
  have hc : (∀ q ∉ insert p P, x q = y q) ↔
      (∀ q ∉ P, Function.update x p false q = Function.update y p false q) := by
    constructor
    · intro hc q hq
      by_cases hqp : q = p
      · subst hqp; simp
      · rw [upd_ne hqp, upd_ne hqp]; exact hc q (by simp [hqp, hq])
    · intro hc q hq
      have hqp : q ≠ p := fun e => hq (e ▸ Finset.mem_insert_self p P)
      have := hc q (fun h' => hq (Finset.mem_insert_of_mem h'))
      rwa [upd_ne hqp, upd_ne hqp] at this
  by_cases h1 : ∀ q ∉ insert p P, x q = y q
  · rw [if_pos h1, if_pos (hc.1 h1), Finset.prod_insert hp, prod_upd hp]
  · rw [if_neg h1, if_neg (mt hc.2 h1), mul_zero]

lemma DP_insert {P : Finset Pos} {p : Pos} (hp : p ∉ P) (x y : Pos → Bool) :
    DP (insert p P) x y = Tk p (DP P) Zk x y := by
  unfold Tk
  by_cases hxy : x p = y p
  · rw [← DP_inv hp x y hxy]
    unfold DP Zk
    rw [if_pos hxy]
    by_cases h1 : x = y
    · rw [if_pos h1, if_pos h1, Finset.prod_insert hp]
    · rw [if_neg h1, if_neg h1, mul_zero]
  · rw [DP_loc x y hxy]
    unfold Zk; rw [if_neg hxy, zero_mul]

/-! ### Positivity of `K ± D` -/

lemma sinh_eq (τ : ℝ) (hτ : 0 ≤ τ) :
    Real.sqrt (Real.cosh τ + 1) * Real.sqrt (Real.cosh τ - 1) = Real.sinh τ := by
  have h1 : 1 ≤ Real.cosh τ := Real.one_le_cosh τ
  rw [← Real.sqrt_mul (by linarith)]
  have : (Real.cosh τ + 1) * (Real.cosh τ - 1) = Real.sinh τ ^ 2 := by
    have := Real.cosh_sq τ; nlinarith
  rw [this, Real.sqrt_sq (Real.sinh_nonneg_iff.2 hτ)]

lemma rank1_plus (τ : ℝ) (hτ : 0 ≤ τ) :
    (fun b b' => Lk τ b b' + Zk b b') = fun b b' =>
      (if b then -Real.sqrt (Real.cosh τ - 1) else Real.sqrt (Real.cosh τ + 1)) *
      (if b' then -Real.sqrt (Real.cosh τ - 1) else Real.sqrt (Real.cosh τ + 1)) := by
  have h1 : 1 ≤ Real.cosh τ := Real.one_le_cosh τ
  have hs := sinh_eq τ hτ
  have q1 := Real.mul_self_sqrt (show 0 ≤ Real.cosh τ + 1 by linarith)
  have q2 := Real.mul_self_sqrt (show 0 ≤ Real.cosh τ - 1 by linarith)
  funext b b'
  cases b <;> cases b' <;>
    simp only [Lk, Zk, sg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    linarith [q1, q2, hs]

lemma rank1_minus (τ : ℝ) (hτ : 0 ≤ τ) :
    (fun b b' => Lk τ b b' - Zk b b') = fun b b' =>
      (if b then -Real.sqrt (Real.cosh τ + 1) else Real.sqrt (Real.cosh τ - 1)) *
      (if b' then -Real.sqrt (Real.cosh τ + 1) else Real.sqrt (Real.cosh τ - 1)) := by
  have h1 : 1 ≤ Real.cosh τ := Real.one_le_cosh τ
  have hs := sinh_eq τ hτ
  have q1 := Real.mul_self_sqrt (show 0 ≤ Real.cosh τ + 1 by linarith)
  have q2 := Real.mul_self_sqrt (show 0 ≤ Real.cosh τ - 1 by linarith)
  funext b b'
  cases b <;> cases b' <;>
    simp only [Lk, Zk, sg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    linarith [q1, q2, hs]

theorem psd (τ : ℝ) (hτ : 0 ≤ τ) (P : Finset Pos) :
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ c, 0 ≤ form (fun x y => KP τ P x y + σ * DP P x y) c := by
  induction P using Finset.induction_on with
  | empty =>
    intro σ hσ c
    have hk : (fun x y => KP τ (∅ : Finset Pos) x y + σ * DP ∅ x y) =
        fun x y => if x = y then 1 + σ else 0 := by
      funext x y
      unfold KP DP
      by_cases h : x = y
      · subst h; simp
      · rw [if_neg h, if_neg h,
          if_neg (fun hc => h (funext fun q => hc q (Finset.notMem_empty q)))]
        simp
    rw [hk, form_diag]
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg _ (sq_nonneg _)
    rcases hσ with rfl | rfl <;> norm_num
  | insert p P hp ih =>
    intro σ hσ c
    have hσ' : -σ = 1 ∨ -σ = -1 := by
      rcases hσ with rfl | rfl <;> simp
    have hk : (fun x y => KP τ (insert p P) x y + σ * DP (insert p P) x y) =
        fun x y => (1 / 2 : ℝ) * Tk p (fun x y => KP τ P x y + σ * DP P x y)
            (fun b b' => Lk τ b b' + Zk b b') x y +
          (1 / 2 : ℝ) * Tk p (fun x y => KP τ P x y + -σ * DP P x y)
            (fun b b' => Lk τ b b' - Zk b b') x y := by
      funext x y
      rw [KP_insert τ hp, DP_insert hp]
      unfold Tk
      ring
    rw [hk, form_lin]
    have hG : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ (u : Bool → ℝ),
        0 ≤ form (Tk p (fun x y => KP τ P x y + s * DP P x y) fun b b' => u b * u b') c := by
      intro s hs u
      refine form_Tk p _ (ih s hs) ?_ ?_ u c
      · intro x y hxy
        beta_reduce
        rw [KP_loc τ hp x y hxy, DP_loc x y hxy]; ring
      · intro x y hxy
        beta_reduce
        rw [← KP_inv τ hp x y hxy, ← DP_inv hp x y hxy]
    have h1 := hG σ hσ (fun b => if b then -Real.sqrt (Real.cosh τ - 1) else Real.sqrt (Real.cosh τ + 1))
    have h2 := hG (-σ) hσ' (fun b => if b then -Real.sqrt (Real.cosh τ + 1) else Real.sqrt (Real.cosh τ - 1))
    rw [← rank1_plus τ hτ] at h1
    rw [← rank1_minus τ hτ] at h2
    linarith

theorem core (τ : ℝ) (hτ : 0 ≤ τ) (P : Finset Pos) (c : (Pos → Bool) → ℂ) :
    |∑ x, (∏ p ∈ P, sg (x p)) * ‖c x‖ ^ 2| ≤ form (KP τ P) c := by
  have hD : form (DP P) c = ∑ x, (∏ p ∈ P, sg (x p)) * ‖c x‖ ^ 2 := form_diag _ c
  have e : ∀ σ : ℝ, form (fun x y => KP τ P x y + σ * DP P x y) c =
      form (KP τ P) c + σ * form (DP P) c := by
    intro σ
    have := form_lin (KP τ P) (DP P) 1 σ c
    simp only [one_mul] at this
    exact this
  have h1 := psd τ hτ P 1 (Or.inl rfl) c
  have h2 := psd τ hτ P (-1) (Or.inr rfl) c
  rw [e] at h1 h2
  rw [← hD, abs_le]
  constructor <;> linarith

lemma sum_Lk (τ : ℝ) (b : Bool) : ∑ b', Lk τ b b' = Real.cosh τ - Real.sinh τ := by
  rw [Fintype.sum_bool]
  cases b <;> simp only [Lk, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> ring

theorem KP_rowsum (τ : ℝ) (P : Finset Pos) :
    ∀ x, ∑ y, KP τ P x y = (Real.cosh τ - Real.sinh τ) ^ P.card := by
  induction P using Finset.induction_on with
  | empty =>
    intro x
    simp only [Finset.card_empty, pow_zero]
    unfold KP
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      rw [if_neg]
      intro hc; exact hy (funext fun q => (hc q (Finset.notMem_empty q)).symm)
    · simp
  | insert p P hp ih =>
    intro x
    set x₀ := Function.update x p false
    have hF : Ind p (fun y => KP τ P x₀ (Function.update y p false)) := ind_update p _ false
    have hsum : ∑ y, KP τ P x₀ (Function.update y p false) = 2 * ∑ y, KP τ P x₀ y := by
      rw [half_sum p _ hF false]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y p = false
      · rw [if_pos hy.symm, show Function.update y p false = y by
          rw [← hy]; exact Function.update_eq_self p y]
      · rw [if_neg (Ne.symm hy), KP_loc τ hp x₀ y (by simp only [x₀, Function.update_self]; exact Ne.symm hy)]
    have h2 := two_sum p (fun y => Lk τ (x p) (y p)) _ hF
    simp only [Function.update_self, sum_Lk] at h2
    have e : ∑ y, KP τ (insert p P) x y = ∑ y, Lk τ (x p) (y p) * KP τ P x₀ (Function.update y p false) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [KP_insert τ hp]; rfl
    rw [e, Finset.card_insert_of_notMem hp, pow_succ]
    rw [← Finset.mul_sum, hsum, ih x₀] at h2
    linarith

end Generic

end L32
end HybridXorLift

/-! ### Specialization to the hybrid-XOR setting -/

namespace HybridXorLift
namespace L32

variable {n r : ℕ}

lemma gamma_eq (q : ℕ) (I : Finset (Fin n)) (x y : Fin n × Fin r → Bool) :
    gammaKernel q I x y = KP (1 / (2 * (q : ℝ))) (I ×ˢ (Finset.univ : Finset (Fin r))) x y := by
  unfold gammaKernel KP
  have hc : (∀ i ∉ I, ∀ j, x (i, j) = y (i, j)) ↔
      (∀ p ∉ I ×ˢ (Finset.univ : Finset (Fin r)), x p = y p) := by
    constructor
    · intro h p hp
      have : p.1 ∉ I := by simpa [Finset.mem_product] using hp
      exact h p.1 this p.2
    · intro h i hi j
      exact h (i, j) (by simp [Finset.mem_product, hi])
  by_cases h1 : ∀ i ∉ I, ∀ j, x (i, j) = y (i, j)
  · rw [if_pos h1, if_pos (hc.1 h1), Finset.prod_product]
    rfl
  · rw [if_neg h1, if_neg (mt hc.2 h1)]

lemma sg_add (a b : Bool) : sg (a + b) = sg a * sg b := by
  have h1 : (false + false : Bool) = false := rfl
  have h2 : (true + true : Bool) = false := rfl
  have h3 : (true + false : Bool) = true := rfl
  have h4 : (false + true : Bool) = true := rfl
  cases a <;> cases b <;> norm_num [sg, h1, h2, h3, h4]

lemma sg_sum {ι : Type} (s : Finset ι) (f : ι → Bool) : sg (∑ j ∈ s, f j) = ∏ j ∈ s, sg (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add, ih]

lemma chi_eq (I : Finset (Fin n)) (x : Fin n × Fin r → Bool) :
    (∏ i ∈ I, if outer x i then (-1 : ℝ) else 1) =
      ∏ p ∈ I ×ˢ (Finset.univ : Finset (Fin r)), sg (x p) := by
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => ?_
  show sg (blockParity r fun j => x (i, j)) = _
  unfold blockParity
  rw [sg_sum]

lemma outer_add_e (hr : 1 ≤ r) (x : Fin n × Fin r → Bool) (a : Fin n → Bool) (i : Fin n) :
    outer (x + fun p => if p.2 = (⟨0, hr⟩ : Fin r) then a p.1 else 0) i = outer x i + a i := by
  unfold outer blockParity
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  simp

lemma bool_add_cancel (a b : Bool) : a + (a + b) = b := by
  cases a <;> cases b <;> rfl

lemma bool_add_self (a : Bool) : a + a = 0 := by cases a <;> rfl

lemma fibre_card (hr : 1 ≤ r) (z z' : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n × Fin r → Bool => outer x = z).card =
      (Finset.univ.filter fun x : Fin n × Fin r → Bool => outer x = z').card := by
  set e : Fin n × Fin r → Bool := fun p => if p.2 = (⟨0, hr⟩ : Fin r) then (z p.1 + z' p.1) else 0
  have hee : ∀ x : Fin n × Fin r → Bool, x + e + e = x := by
    intro x; funext p; simp only [Pi.add_apply]; rw [add_assoc, bool_add_self, add_zero]
  refine Finset.card_nbij' (fun x => x + e) (fun x => x + e) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    funext i
    rw [outer_add_e hr x (fun i => z i + z' i) i, hx, bool_add_cancel]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    funext i
    rw [outer_add_e hr x (fun i => z i + z' i) i, hx]
    cases z i <;> cases z' i <;> rfl
  · intro x _; exact hee x
  · intro x _; exact hee x

lemma exists_fibre (hr : 1 ≤ r) (ζ : Fin n → Bool) : ∃ x : Fin n × Fin r → Bool, outer x = ζ := by
  refine ⟨fun p => if p.2 = (⟨0, hr⟩ : Fin r) then ζ p.1 else 0, ?_⟩
  funext i
  have := outer_add_e hr (0 : Fin n × Fin r → Bool) ζ i
  rw [zero_add] at this
  rw [this]
  unfold outer blockParity
  simp

lemma ampl_nil {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} (A : ParallelHybridAlg ι α)
    (x : ι → Bool) : A.ampl x [] = 1 := by
  cases A <;> rfl


/-- the parity-correlation bound (3.10), for every history -/
theorem corr {α : Type} (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I : Finset (Fin n)) (ζ : Fin n → Bool) (h : List (Step (Fin n × Fin r))) :
    |cubeAvg Iᶜ ζ (fun z => (∏ i ∈ I, if z i then (-1 : ℝ) else 1) * likelihood A h z)| ≤
      psi A q I ζ h := by
  classical
  set X := Finset.univ.filter fun x : Fin n × Fin r → Bool => ∀ i ∉ I, outer x i = ζ i with hX
  set Z := Finset.univ.filter fun z : Fin n → Bool => ∀ i ∈ Iᶜ, z i = ζ i with hZ
  set F : ℝ := ((Finset.univ.filter fun x : Fin n × Fin r → Bool => outer x = ζ).card : ℝ) with hF
  set P := I ×ˢ (Finset.univ : Finset (Fin r))
  set τ : ℝ := 1 / (2 * (q : ℝ))
  set χ : (Fin n → Bool) → ℝ := fun z => ∏ i ∈ I, if z i then (-1 : ℝ) else 1 with hχ
  set c : (Fin n × Fin r → Bool) → ℂ := fun x => if x ∈ X then A.ampl x h else 0 with hc
  have hmaps : ∀ x ∈ X, outer x ∈ Z := by
    intro x hx
    simp only [hX, hZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hx ⊢
    exact hx
  have hfib : ∀ z ∈ Z, (X.filter fun x => outer x = z) =
      Finset.univ.filter fun x : Fin n × Fin r → Bool => outer x = z := by
    intro z hz
    ext x
    simp only [hX, hZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hz ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun i hi => by rw [h]; exact hz i hi, h⟩
  -- the cardinality of X
  have hcardX : (X.card : ℝ) = F * Z.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl (fun z hz => by rw [hfib z hz, fibre_card hr z ζ])]
    rw [Finset.sum_const, smul_eq_mul]
    push_cast; ring
  -- left-hand side
  have hL : cubeAvg Iᶜ ζ (fun z => χ z * likelihood A h z) =
      (∑ x, (∏ p ∈ P, sg (x p)) * ‖c x‖ ^ 2) / X.card := by
    unfold cubeAvg likelihood fibreAvg pathProb
    rw [← hZ]
    have e1 : ∀ z ∈ Z, χ z * ((∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin r → Bool => outer x = z),
        ‖A.ampl x h‖ ^ 2) /
        ((Finset.univ.filter fun x : Fin n × Fin r → Bool => outer x = z).card : ℝ)) =
        (∑ x ∈ X.filter (fun x => outer x = z), χ (outer x) * ‖A.ampl x h‖ ^ 2) / F := by
      intro z hz
      rw [fibre_card hr z ζ, ← hF, hfib z hz, mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_div, Finset.sum_fiberwise_of_maps_to hmaps]
    rw [div_div, hcardX, mul_comm F]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx' : (∀ i ∉ I, outer x i = ζ i) ↔ x ∈ X := by simp [hX]
    by_cases hx : x ∈ X
    · rw [if_pos (hx'.2 hx)]
      simp only [hc, if_pos hx, hχ]
      rw [chi_eq]
    · rw [if_neg (mt hx'.1 hx)]
      simp [hc, hx]
  -- right-hand side
  have hR : psi A q I ζ h = (X.card : ℝ)⁻¹ * form (KP τ P) c := by
    unfold psi form
    rw [← hX]
    have e2 : ∑ x ∈ X, ∑ y ∈ X, (starRingEnd ℂ) (A.ampl x h) * ((gammaKernel q I x y : ℝ) : ℂ) *
        A.ampl y h = ∑ x, ∑ y, (starRingEnd ℂ) (c x) * ((KP τ P x y : ℝ) : ℂ) * c y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_filter]
      by_cases hx : x ∈ X
      · rw [if_pos (by simpa [hX] using hx)]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ X
        · rw [if_pos (by simpa [hX] using hy)]
          simp only [hc, if_pos hx, if_pos hy, gamma_eq]
          rfl
        · rw [if_neg (by simpa [hX] using hy)]
          simp [hc, hy]
      · rw [if_neg (by simpa [hX] using hx)]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hc, hx]
    rw [e2, show ((X.card : ℂ))⁻¹ = (((X.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have hτ : 0 ≤ τ := by positivity
  show |cubeAvg Iᶜ ζ (fun z => χ z * likelihood A h z)| ≤ _
  rw [hL, hR, abs_div, Nat.abs_cast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (core τ hτ P c) (by positivity)

/-- the initial value (3.9) -/
theorem init {α : Type} (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I : Finset (Fin n)) (ζ : Fin n → Bool) :
    psi A q I ζ [] = Real.exp (-((r : ℝ) * I.card / (2 * (q : ℝ)))) := by
  classical
  set X := Finset.univ.filter fun x : Fin n × Fin r → Bool => ∀ i ∉ I, outer x i = ζ i with hX
  set P := I ×ˢ (Finset.univ : Finset (Fin r))
  set τ : ℝ := 1 / (2 * (q : ℝ))
  have hrow : ∀ x ∈ X, ∑ y ∈ X, gammaKernel q I x y = (Real.cosh τ - Real.sinh τ) ^ P.card := by
    intro x hx
    rw [← KP_rowsum τ P x]
    simp only [gamma_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    unfold KP
    rw [if_neg]
    intro hc
    apply hy
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i hi
    rw [← hx i hi]
    unfold outer
    congr 1
    funext j
    exact (hc (i, j) (by simp [P, Finset.mem_product, hi])).symm
  obtain ⟨x0, hx0⟩ := exists_fibre hr ζ
  have hX0 : x0 ∈ X := by
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i _; rw [hx0]
  have hXc : (X.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x0, hX0⟩).ne'
  unfold psi
  rw [← hX]
  simp only [ampl_nil, map_one, one_mul, mul_one]
  rw [show (∑ x ∈ X, ∑ y ∈ X, ((gammaKernel q I x y : ℝ) : ℂ)) =
      ((∑ x ∈ X, ∑ y ∈ X, gammaKernel q I x y : ℝ) : ℂ) by push_cast; rfl]
  rw [show ((X.card : ℂ))⁻¹ = (((X.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hXc,
    one_mul, Real.cosh_sub_sinh, ← Real.exp_nat_mul]
  congr 1
  simp only [P, τ, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

end L32

theorem lemma_3_2' {n r : ℕ} {α : Type} (hr : 1 ≤ r) (q : ℕ)
    (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I : Finset (Fin n)) (ζ : Fin n → Bool)
    (h : List (Step (Fin n × Fin r))) :
    0 ≤ psi A q I ζ h ∧
    psi A q I ζ [] = Real.exp (-((r : ℝ) * I.card / (2 * (q : ℝ)))) ∧
    |cubeAvg Iᶜ ζ (fun z => (∏ i ∈ I, if z i then (-1 : ℝ) else 1) * likelihood A h z)| ≤
      psi A q I ζ h :=
  ⟨le_trans (abs_nonneg _) (L32.corr hr q A I ζ h), L32.init hr q A I ζ, L32.corr hr q A I ζ h⟩

end HybridXorLift


namespace HybridXorLift
namespace L33

variable {n : ℕ}

/-- the subcube average is a ratio over the subcube `W` -/
lemma card_sub (S : Finset (Fin n)) (a b : Fin n → Bool) :
    (Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ S, w i = a i).card =
      (Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ S, w i = b i).card := by
  have hee : ∀ x : Fin n → Bool, x + (a + b) + (a + b) = x := by
    intro x; funext i; simp only [Pi.add_apply]; rw [add_assoc, L32.bool_add_self, add_zero]
  refine Finset.card_nbij' (fun x => x + (a + b)) (fun x => x + (a + b)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro i hi
    simp only [Pi.add_apply]; rw [hx i hi, ← add_assoc, L32.bool_add_self, zero_add]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro i hi
    simp only [Pi.add_apply]; rw [hx i hi, add_comm (a i), ← add_assoc, L32.bool_add_self, zero_add]
  · intro x _; exact hee x
  · intro x _; exact hee x

lemma card_W (J : Finset (Fin n)) (ξ : Fin n → Bool) :
    (Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ J, w i = ξ i).card = 2 ^ Jᶜ.card := by
  rw [← Fintype.card_subtype]
  let e : {z : Fin n → Bool // ∀ i ∈ J, z i = ξ i} ≃ ({i : Fin n // i ∉ J} → Bool) :=
    { toFun := fun z i => z.1 i.1
      invFun := fun g => ⟨fun i => if h : i ∈ J then ξ i else g ⟨i, h⟩, by
        intro i hi; simp [hi]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ J
        · simp [hi, z.2 i hi]
        · simp [hi]
      right_inv := by
        intro g
        funext i
        simp [i.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  congr 2
  ext i; simp

lemma sg_mul_self (a : Bool) : L32.sg a * L32.sg a = 1 := by cases a <;> norm_num [L32.sg]

lemma sg_abs (a : Bool) : |L32.sg a| = 1 := by cases a <;> norm_num [L32.sg]

/-- the character `χ_I(z) = ∏_{i ∈ I} (−1)^{z_i}` -/
def chi (I : Finset (Fin n)) (z : Fin n → Bool) : ℝ := ∏ i ∈ I, L32.sg (z i)

lemma chi_abs (I : Finset (Fin n)) (z : Fin n → Bool) : |chi I z| = 1 := by
  unfold chi; rw [Finset.abs_prod]; simp [sg_abs]

/-- Fourier inversion on the subcube `W = {z : z_J = ξ}` -/
lemma inversion (J : Finset (Fin n)) (ξ : Fin n → Bool) (f : (Fin n → Bool) → ℝ)
    (z : Fin n → Bool) (hz : ∀ i ∈ J, z i = ξ i) :
    ∑ I ∈ Jᶜ.powerset, chi I z * cubeAvg J ξ (fun w => chi I w * f w) = f z := by
  classical
  set W := Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ J, w i = ξ i with hW
  unfold cubeAvg
  rw [← hW, card_W J ξ]
  simp only [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ w ∈ W, ∑ I ∈ Jᶜ.powerset, chi I z * (chi I w * f w) =
      if w = z then 2 ^ Jᶜ.card * f z else 0 := by
    intro w hw
    have hw' : ∀ i ∈ J, w i = ξ i := by simpa [hW] using hw
    have e1 : ∑ I ∈ Jᶜ.powerset, chi I z * (chi I w * f w) =
        (∏ i ∈ Jᶜ, (1 + L32.sg (z i) * L32.sg (w i))) * f w := by
      rw [Finset.prod_one_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      unfold chi; rw [Finset.prod_mul_distrib]; ring
    rw [e1]
    by_cases hwz : w = z
    · subst hwz
      rw [if_pos rfl]
      simp [sg_mul_self]
      norm_num
    · rw [if_neg hwz]
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ z i := by
        by_contra hc; push_neg at hc; exact hwz (funext hc)
      have hiJ : i ∈ Jᶜ := by
        rw [Finset.mem_compl]; intro hJ; exact hi (by rw [hw' i hJ, hz i hJ])
      rw [Finset.prod_eq_zero hiJ, zero_mul]
      revert hi; cases w i <;> cases z i <;> norm_num [L32.sg]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  have hzW : z ∈ W := by simpa [hW] using hz
  rw [if_pos hzW]
  have : (2 : ℝ) ^ Jᶜ.card ≠ 0 := by positivity
  push_cast
  field_simp

/-- tower property: averaging over the finer subcubes `{w : w_{Ī} = ζ_{Ī}}` -/
lemma tower (J I : Finset (Fin n)) (hIJ : I ⊆ Jᶜ) (ξ : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    cubeAvg J ξ (fun ζ => cubeAvg Iᶜ ζ g) = cubeAvg J ξ g := by
  classical
  set W := Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ J, w i = ξ i with hW
  set N : ℕ := (Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ Iᶜ, w i = ξ i).card with hN
  have hJI : J ⊆ Iᶜ := by
    intro i hi; rw [Finset.mem_compl]; intro hI
    exact (Finset.mem_compl.1 (hIJ hI)) hi
  have hNpos : (N : ℝ) ≠ 0 := by
    have : 0 < N := Finset.card_pos.2 ⟨ξ, by simp⟩
    exact_mod_cast this.ne'
  unfold cubeAvg
  rw [← hW]
  have e1 : ∀ ζ : Fin n → Bool,
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => ∀ i ∈ Iᶜ, w i = ζ i), g w) /
        ((Finset.univ.filter fun w : Fin n → Bool => ∀ i ∈ Iᶜ, w i = ζ i).card : ℝ) =
      (∑ w, if (∀ i ∈ Iᶜ, w i = ζ i) then g w else 0) / N := by
    intro ζ
    rw [card_sub Iᶜ ζ ξ, ← hN, Finset.sum_filter]
  simp only [e1]
  rw [← Finset.sum_div, Finset.sum_comm]
  have e2 : ∀ w, ∑ ζ ∈ W, (if (∀ i ∈ Iᶜ, w i = ζ i) then g w else 0) =
      if w ∈ W then (N : ℝ) * g w else 0 := by
    intro w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hw : w ∈ W
    · rw [if_pos hw]
      congr 2
      rw [hN, card_sub Iᶜ ξ w]
      congr 1
      ext ζ
      rw [hW] at hw ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      constructor
      · intro h i hi; exact (h.2 i hi).symm
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => (h i hi).symm⟩
        rw [← hw i hi, h i (hJI hi)]
    · rw [if_neg hw]
      have hc0 : (W.filter fun ζ => ∀ i ∈ Iᶜ, w i = ζ i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ζ hζ h; apply hw
        rw [hW] at hζ ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ ⊢
        intro i hi; rw [h i (hJI hi)]; exact hζ i hi
      rw [hc0]; simp
  simp only [e2]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  field_simp

lemma avg_abs (J : Finset (Fin n)) (ξ : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    |cubeAvg J ξ g| ≤ cubeAvg J ξ (fun z => |g z|) := by
  unfold cubeAvg
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma avg_mono (J : Finset (Fin n)) (ξ : Fin n → Bool) (g g' : (Fin n → Bool) → ℝ)
    (h : ∀ z, g z ≤ g' z) : cubeAvg J ξ g ≤ cubeAvg J ξ g' := by
  unfold cubeAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (Nat.cast_nonneg _)

end L33

theorem lemma_3_3' {n r : ℕ} {α : Type} (hr : 1 ≤ r) (q : ℕ)
    (A : ParallelHybridAlg (Fin n × Fin r) α)
    (h : List (Step (Fin n × Fin r)))
    (J : Finset (Fin n)) (ξ z : Fin n → Bool) (hz : ∀ i ∈ J, z i = ξ i) :
    |likelihood A h z - avgLikelihood A h J ξ| ≤ delta A q J ξ h := by
  classical
  set f := fun w => likelihood A h w with hf
  have hinv := L33.inversion J ξ f z hz
  have hempty : ∅ ∈ Jᶜ.powerset := Finset.empty_mem_powerset _
  rw [← Finset.sum_filter_add_sum_filter_not Jᶜ.powerset (·.Nonempty)] at hinv
  have h0 : ∑ I ∈ Jᶜ.powerset.filter (fun I => ¬ I.Nonempty),
      L33.chi I z * cubeAvg J ξ (fun w => L33.chi I w * f w) = avgLikelihood A h J ξ := by
    rw [show Jᶜ.powerset.filter (fun I => ¬ I.Nonempty) = {∅} by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · intro h; subst h; exact ⟨Finset.empty_subset _, rfl⟩]
    simp [L33.chi, avgLikelihood, hf]
  rw [h0] at hinv
  have hdiff : likelihood A h z - avgLikelihood A h J ξ =
      ∑ I ∈ Jᶜ.powerset.filter (·.Nonempty),
        L33.chi I z * cubeAvg J ξ (fun w => L33.chi I w * f w) := by
    rw [show likelihood A h z = f z from rfl]; linarith
  rw [hdiff]
  unfold delta
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun I hI => ?_)
  have hIJ : I ⊆ Jᶜ := Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1
  rw [abs_mul, L33.chi_abs, one_mul, ← L33.tower J I hIJ ξ]
  refine le_trans (L33.avg_abs J ξ _) (L33.avg_mono J ξ _ _ fun ζ => ?_)
  have := (lemma_3_2' hr q A I ζ h).2.2
  convert this using 3
  funext w
  simp [L33.chi, L32.sg, hf]

end HybridXorLift


/-! ## Lemma 3.4 -/

namespace HybridXorLift
namespace L32

section G2

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos]

/-- mixed kernel: `Z` on the positions of `Q`, `L` on those of `R`, equality elsewhere -/
noncomputable def TQ (τ : ℝ) (Q R : Finset Pos) (x y : Pos → Bool) : ℝ :=
  if ∀ p ∉ Q ∪ R, x p = y p then (∏ p ∈ Q, Zk (x p) (y p)) * ∏ p ∈ R, Lk τ (x p) (y p) else 0

lemma TQ_empty (τ : ℝ) (Q : Finset Pos) (x y : Pos → Bool) : TQ τ Q ∅ x y = DP Q x y := by
  unfold TQ DP
  simp only [Finset.union_empty, Finset.prod_empty, mul_one]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl]
    exact Finset.prod_congr rfl fun p _ => by simp [Zk]
  · rw [if_neg hxy]
    by_cases hc : ∀ p ∉ Q, x p = y p
    · rw [if_pos hc]
      obtain ⟨p, hp⟩ : ∃ p, x p ≠ y p := by
        by_contra h
        simp only [ne_eq, not_exists, not_not] at h
        exact hxy (funext h)
      have hpQ : p ∈ Q := by
        by_contra h; exact hp (hc p h)
      exact Finset.prod_eq_zero hpQ (by simp [Zk, hp])
    · rw [if_neg hc]

lemma TQ_loc (τ : ℝ) {Q R : Finset Pos} {p : Pos} (hp : p ∉ Q ∪ R) (x y : Pos → Bool)
    (h : x p ≠ y p) : TQ τ Q R x y = 0 := by
  unfold TQ
  rw [if_neg]
  intro hc; exact h (hc p hp)

lemma cond_upd {S : Finset Pos} {p : Pos} (hp : p ∉ S) (x y : Pos → Bool) (h : x p = y p) :
    (∀ q ∉ S, x q = y q) ↔
      (∀ q ∉ S, Function.update x p false q = Function.update y p false q) := by
  constructor
  · intro hc q hq
    by_cases hqp : q = p
    · subst hqp; simp
    · rw [upd_ne hqp, upd_ne hqp]; exact hc q hq
  · intro hc q hq
    by_cases hqp : q = p
    · subst hqp; exact h
    · have := hc q hq; rwa [upd_ne hqp, upd_ne hqp] at this

lemma TQ_inv (τ : ℝ) {Q R : Finset Pos} {p : Pos} (hp : p ∉ Q ∪ R) (x y : Pos → Bool)
    (h : x p = y p) :
    TQ τ Q R x y = TQ τ Q R (Function.update x p false) (Function.update y p false) := by
  have hpQ : p ∉ Q := fun h' => hp (Finset.mem_union_left _ h')
  have hpR : p ∉ R := fun h' => hp (Finset.mem_union_right _ h')
  unfold TQ
  have hc := cond_upd hp x y h
  by_cases h1 : ∀ q ∉ Q ∪ R, x q = y q
  · rw [if_pos h1, if_pos (hc.1 h1), prod_upd hpQ, prod_upd hpR]
  · rw [if_neg h1, if_neg (mt hc.2 h1)]

lemma TQ_insert (τ : ℝ) {Q R : Finset Pos} {p : Pos} (hp : p ∉ Q ∪ R) (x y : Pos → Bool) :
    TQ τ Q (insert p R) x y = Tk p (TQ τ Q R) (Lk τ) x y := by
  have hpQ : p ∉ Q := fun h' => hp (Finset.mem_union_left _ h')
  have hpR : p ∉ R := fun h' => hp (Finset.mem_union_right _ h')
  unfold Tk TQ
  rw [Finset.union_insert]
  have hc : (∀ q ∉ insert p (Q ∪ R), x q = y q) ↔
      (∀ q ∉ Q ∪ R, Function.update x p false q = Function.update y p false q) := by
    constructor
    · intro hc q hq
      by_cases hqp : q = p
      · subst hqp; simp
      · rw [upd_ne hqp, upd_ne hqp]; exact hc q (by simp [hqp]; simpa using hq)
    · intro hc q hq
      have hqp : q ≠ p := by rintro rfl; exact hq (Finset.mem_insert_self _ _)
      have := hc q (fun h' => hq (Finset.mem_insert_of_mem h'))
      rwa [upd_ne hqp, upd_ne hqp] at this
  by_cases h1 : ∀ q ∉ insert p (Q ∪ R), x q = y q
  · rw [if_pos h1, if_pos (hc.1 h1), Finset.prod_insert hpR, prod_upd hpQ, prod_upd hpR]
    ring
  · rw [if_neg h1, if_neg (mt hc.2 h1), mul_zero]

theorem psd2 (τ : ℝ) (hτ : 0 ≤ τ) (Q R : Finset Pos) (hQR : Disjoint Q R) :
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ c,
      0 ≤ form (fun x y => KP τ (Q ∪ R) x y + σ * TQ τ Q R x y) c := by
  induction R using Finset.induction_on with
  | empty =>
    intro σ hσ c
    have := psd τ hτ Q σ hσ c
    convert this using 2
    funext x y
    rw [Finset.union_empty, TQ_empty]
  | insert p R hp ih =>
    intro σ hσ c
    have hpQ : p ∉ Q := fun h' => Finset.disjoint_left.1 hQR h' (Finset.mem_insert_self p R)
    have hQR' : Disjoint Q R := Finset.disjoint_of_subset_right (Finset.subset_insert p R) hQR
    have hpQR : p ∉ Q ∪ R := by simp [hpQ, hp]
    set G := fun x y => KP τ (Q ∪ R) x y + σ * TQ τ Q R x y with hGdef
    have hk : (fun x y => KP τ (Q ∪ insert p R) x y + σ * TQ τ Q (insert p R) x y) =
        fun x y => (1 / 2 : ℝ) * Tk p G (fun b b' => Lk τ b b' + Zk b b') x y +
          (1 / 2 : ℝ) * Tk p G (fun b b' => Lk τ b b' - Zk b b') x y := by
      funext x y
      rw [Finset.union_insert, KP_insert τ hpQR, TQ_insert τ hpQR]
      simp only [Tk, hGdef]
      ring
    rw [hk, form_lin]
    have hG : ∀ (u : Bool → ℝ), 0 ≤ form (Tk p G fun b b' => u b * u b') c := by
      intro u
      refine form_Tk p _ (ih hQR' σ hσ) ?_ ?_ u c
      · intro x y hxy
        show KP τ (Q ∪ R) x y + σ * TQ τ Q R x y = 0
        rw [KP_loc τ hpQR x y hxy, TQ_loc τ hpQR x y hxy]; ring
      · intro x y hxy
        show KP τ (Q ∪ R) x y + σ * TQ τ Q R x y =
          KP τ (Q ∪ R) (Function.update x p false) (Function.update y p false) +
            σ * TQ τ Q R (Function.update x p false) (Function.update y p false)
        rw [← KP_inv τ hpQR x y hxy, ← TQ_inv τ hpQR x y hxy]
    have h1 := hG (fun b => if b then -Real.sqrt (Real.cosh τ - 1) else Real.sqrt (Real.cosh τ + 1))
    have h2 := hG (fun b => if b then -Real.sqrt (Real.cosh τ + 1) else Real.sqrt (Real.cosh τ - 1))
    rw [← rank1_plus τ hτ] at h1
    rw [← rank1_minus τ hτ] at h2
    linarith

theorem core2 (τ : ℝ) (hτ : 0 ≤ τ) (Q R : Finset Pos) (hQR : Disjoint Q R)
    (c : (Pos → Bool) → ℂ) : |form (TQ τ Q R) c| ≤ form (KP τ (Q ∪ R)) c := by
  have e : ∀ σ : ℝ, form (fun x y => KP τ (Q ∪ R) x y + σ * TQ τ Q R x y) c =
      form (KP τ (Q ∪ R)) c + σ * form (TQ τ Q R) c := by
    intro σ
    have := form_lin (KP τ (Q ∪ R)) (TQ τ Q R) 1 σ c
    simp only [one_mul] at this
    exact this
  have h1 := psd2 τ hτ Q R hQR 1 (Or.inl rfl) c
  have h2 := psd2 τ hτ Q R hQR (-1) (Or.inr rfl) c
  rw [e] at h1 h2
  rw [abs_le]
  constructor <;> linarith

lemma TQ_eq (τ : ℝ) {Q R : Finset Pos} (hQR : Disjoint Q R) (x y : Pos → Bool) :
    TQ τ Q R x y = (∏ p ∈ Q, sg (x p)) * KP τ R x y := by
  unfold TQ KP
  by_cases h : ∀ p ∉ R, x p = y p
  · have h' : ∀ p ∉ Q ∪ R, x p = y p := fun p hp => h p (fun h'' => hp (Finset.mem_union_right _ h''))
    rw [if_pos h', if_pos h]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have : x p = y p := h p (Finset.disjoint_left.1 hQR hp)
    simp [Zk, this]
  · rw [if_neg h, mul_zero]
    obtain ⟨p, hpR, hp⟩ : ∃ p, p ∉ R ∧ x p ≠ y p := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact h hc
    by_cases hpQ : p ∈ Q
    · split_ifs
      · rw [Finset.prod_eq_zero hpQ (by simp [Zk, hp]), zero_mul]
      · rfl
    · rw [if_neg]
      intro hc; exact hp (hc p (by simp [hpQ, hpR]))

end G2

variable {n r : ℕ}

/-- the register `X_{I,ζ}` -/
def Xf (I : Finset (Fin n)) (ζ : Fin n → Bool) : Finset (Fin n × Fin r → Bool) :=
  Finset.univ.filter fun x : Fin n × Fin r → Bool => ∀ j ∉ I, outer x j = ζ j

lemma psi_eq {α : Type} (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I : Finset (Fin n)) (ζ : Fin n → Bool) (h : List (Step (Fin n × Fin r))) :
    psi A q I ζ h = (((Xf (r := r) I ζ).card : ℕ) : ℝ)⁻¹ *
      form (KP (1 / (2 * (q : ℝ))) (I ×ˢ (Finset.univ : Finset (Fin r))))
        (fun x => if x ∈ (Xf (r := r) I ζ : Finset (Fin n × Fin r → Bool)) then A.ampl x h else 0) := by
  classical
  set X : Finset (Fin n × Fin r → Bool) := Xf (r := r) I ζ with hX
  set c : (Fin n × Fin r → Bool) → ℂ := fun x => if x ∈ X then A.ampl x h else 0 with hc
  unfold psi form
  have hX' : (Finset.univ.filter fun x : Fin n × Fin r → Bool => ∀ i ∉ I, outer x i = ζ i) = X := rfl
  rw [hX']
  have e2 : ∑ x ∈ X, ∑ y ∈ X, (starRingEnd ℂ) (A.ampl x h) * ((gammaKernel q I x y : ℝ) : ℂ) *
      A.ampl y h = ∑ x, ∑ y, (starRingEnd ℂ) (c x) *
        ((KP (1 / (2 * (q : ℝ))) (I ×ˢ (Finset.univ : Finset (Fin r))) x y : ℝ) : ℂ) * c y := by
    rw [← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ X)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp only [hc, if_pos hx, if_pos hy, gamma_eq]
      · intro y _ hy; simp [hc, hy]
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hc, hx]
  rw [e2, show ((X.card : ℂ))⁻¹ = (((X.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

lemma Xf_card (hr : 1 ≤ r) (I : Finset (Fin n)) (a a' : Fin n → Bool) :
    (Xf (r := r) I a).card = (Xf (r := r) I a').card := by
  set e : Fin n × Fin r → Bool := fun p => if p.2 = (⟨0, hr⟩ : Fin r) then (a p.1 + a' p.1) else 0
  have hee : ∀ x : Fin n × Fin r → Bool, x + e + e = x := by
    intro x; funext p; simp only [Pi.add_apply]; rw [add_assoc, bool_add_self, add_zero]
  refine Finset.card_nbij' (fun x => x + e) (fun x => x + e) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Xf, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro j hj
    rw [outer_add_e hr x (fun i => a i + a' i) j, hx j hj, bool_add_cancel]
  · intro x hx
    simp only [Xf, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro j hj
    rw [outer_add_e hr x (fun i => a i + a' i) j, hx j hj]
    cases a j <;> cases a' j <;> rfl
  · intro x _; exact hee x
  · intro x _; exact hee x

lemma Xf_pos (hr : 1 ≤ r) (I : Finset (Fin n)) (a : Fin n → Bool) :
    ((Xf (r := r) I a).card : ℝ) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_fibre (r := r) hr a
  have : x ∈ Xf (r := r) I a := by simp [Xf, hx]
  exact_mod_cast (Finset.card_pos.2 ⟨x, this⟩).ne'

lemma chi_block (i : Fin n) (x : Fin n × Fin r → Bool) :
    (∏ p ∈ ({i} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin r)), sg (x p)) = sg (outer x i) := by
  rw [Finset.prod_product, Finset.prod_singleton]
  show _ = sg (blockParity r fun j => x (i, j))
  unfold blockParity
  rw [sg_sum]

lemma KP_outer (τ : ℝ) {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (x y : Fin n × Fin r → Bool)
    (hK : KP τ (I ×ˢ (Finset.univ : Finset (Fin r))) x y ≠ 0) : outer x i = outer y i := by
  unfold KP at hK
  split_ifs at hK with hc
  · unfold outer
    congr 1
    funext j
    exact hc (i, j) (by simp [Finset.mem_product, hi])
  · exact absurd rfl hK

/-- the pointwise conditioning bound `|Ψ_{I,ζ1} − Ψ_{I,ζ0}| ≤ 2 Ψ_{I∪{i},ζ}` -/
theorem pointwise {α : Type} (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I : Finset (Fin n)) (i : Fin n) (hi : i ∉ I) (ζ : Fin n → Bool)
    (h : List (Step (Fin n × Fin r))) :
    |psi A q I (Function.update ζ i true) h - psi A q I (Function.update ζ i false) h| ≤
      2 * psi A q (insert i I) ζ h := by
  classical
  set τ : ℝ := 1 / (2 * (q : ℝ))
  have hτ : 0 ≤ τ := by positivity
  set P := I ×ˢ (Finset.univ : Finset (Fin r))
  set B := ({i} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin r))
  set X' : Finset (Fin n × Fin r → Bool) := Xf (insert i I) ζ
  set X0 : Finset (Fin n × Fin r → Bool) := Xf I (Function.update ζ i false)
  set X1 : Finset (Fin n × Fin r → Bool) := Xf I (Function.update ζ i true)
  have hmem : ∀ (b : Bool) (x : Fin n × Fin r → Bool),
      x ∈ (Xf I (Function.update ζ i b) : Finset (Fin n × Fin r → Bool)) ↔
        x ∈ X' ∧ outer x i = b := by
    intro b x
    simp only [X', Xf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · intro hx
      refine ⟨fun j hj => ?_, ?_⟩
      · have := hx j hj.2; rwa [Function.update_of_ne hj.1] at this
      · have := hx i hi; rwa [Function.update_self] at this
    · rintro ⟨hx, hxi⟩ j hj
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, hxi]
      · rw [Function.update_of_ne hji]; exact hx j ⟨hji, hj⟩
  set c0 : (Fin n × Fin r → Bool) → ℂ := fun x => if x ∈ X0 then A.ampl x h else 0
  set c1 : (Fin n × Fin r → Bool) → ℂ := fun x => if x ∈ X1 then A.ampl x h else 0
  set c' : (Fin n × Fin r → Bool) → ℂ := fun x => if x ∈ X' then A.ampl x h else 0
  have hdisj : Disjoint B P := by
    rw [Finset.disjoint_left]
    intro p hpB hpP
    simp only [B, P, Finset.mem_product, Finset.mem_singleton] at hpB hpP
    exact hi (hpB.1 ▸ hpP.1)
  have hBP : B ∪ P = (insert i I) ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext p
    simp only [B, P, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_univ, and_true]
  -- the mixed form splits into the two halves
  have hsplit : form (TQ τ B P) c' = form (KP τ P) c0 - form (KP τ P) c1 := by
    unfold form
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [TQ_eq τ hdisj, chi_block]
    by_cases hK : KP τ P x y = 0
    · simp [hK]
    · have hxy := KP_outer τ hi x y hK
      have m0 : ∀ x, x ∈ X0 ↔ x ∈ X' ∧ outer x i = false := hmem false
      have m1 : ∀ x, x ∈ X1 ↔ x ∈ X' ∧ outer x i = true := hmem true
      simp only [c0, c1, c', m0, m1]
      by_cases hx : x ∈ X' <;> by_cases hy : y ∈ X' <;> cases hb : outer x i <;>
        cases hb' : outer y i <;> simp only [hb, hb', Bool.false_eq_true, Bool.true_eq_false] at hxy <;> simp [hx, hy, hb, hb', sg]
  have hc0 : psi A q I (Function.update ζ i false) h = ((X0.card : ℕ) : ℝ)⁻¹ * form (KP τ P) c0 :=
    psi_eq q A I _ h
  have hc1 : psi A q I (Function.update ζ i true) h = ((X1.card : ℕ) : ℝ)⁻¹ * form (KP τ P) c1 :=
    psi_eq q A I _ h
  have hc' : psi A q (insert i I) ζ h = ((X'.card : ℕ) : ℝ)⁻¹ * form (KP τ (B ∪ P)) c' := by
    rw [hBP]; exact psi_eq q A (insert i I) ζ h
  have hcard01 : X1.card = X0.card := Xf_card hr I _ _
  have hcard' : (X'.card : ℝ) = 2 * X0.card := by
    have := Finset.card_filter_add_card_filter_not (s := X') (fun x => outer x i = true)
    have e1 : X'.filter (fun x => outer x i = true) = X1 := by
      ext x; rw [Finset.mem_filter, hmem true x]
    have e0 : X'.filter (fun x => ¬ outer x i = true) = X0 := by
      ext x; rw [Finset.mem_filter, hmem false x]; simp
    rw [e1, e0, hcard01] at this
    rw [← this]; push_cast; ring
  have hM : ((X0.card : ℕ) : ℝ) ≠ 0 := Xf_pos hr I _
  have hcore := core2 τ hτ B P hdisj c'
  rw [hsplit] at hcore
  rw [hc0, hc1, hc', hcard01, hcard', ← mul_sub, abs_mul, abs_inv, Nat.abs_cast]
  rw [abs_sub_comm] at hcore
  have hpos : (0 : ℝ) < X0.card := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hM)
  calc _ ≤ ((X0.card : ℕ) : ℝ)⁻¹ * form (KP τ (B ∪ P)) c' :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = _ := by rw [mul_inv]; field_simp


lemma psi_upd {α : Type} (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I : Finset (Fin n)) (i : Fin n) (ζ : Fin n → Bool) (b : Bool)
    (h : List (Step (Fin n × Fin r))) :
    psi A q (insert i I) (Function.update ζ i b) h = psi A q (insert i I) ζ h := by
  have hX : Xf (r := r) (insert i I) (Function.update ζ i b) = Xf (r := r) (insert i I) ζ := by
    ext x
    simp only [Xf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx j hj
      have hji : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self i I)
      rw [hx j hj, Function.update_of_ne hji]
    · intro hx j hj
      have hji : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self i I)
      rw [hx j hj, Function.update_of_ne hji]
  rw [psi_eq, psi_eq, hX]

end L32

theorem lemma_3_4' {n r : ℕ} {α : Type} (hr : 1 ≤ r) (q : ℕ)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (J : Finset (Fin n)) (ξ : Fin n → Bool) (I : Finset (Fin n))
    (i : Fin n) (hi : i ∉ I ∪ J) (b : Bool) :
    |phi A q I (insert i J) (Function.update ξ i b) h - phi A q I J ξ h| ≤
      phi A q (insert i I) J ξ h := by
  classical
  have hiI : i ∉ I := fun h' => hi (Finset.mem_union_left _ h')
  have hiJ : i ∉ J := fun h' => hi (Finset.mem_union_right _ h')
  set g : (Fin n → Bool) → ℝ := fun ζ => psi A q I ζ h with hg
  set g' : (Fin n → Bool) → ℝ := fun ζ => psi A q (insert i I) ζ h with hg'
  set W := Finset.univ.filter fun ζ : Fin n → Bool => ∀ j ∈ J, ζ j = ξ j with hW
  set Wb : Bool → Finset (Fin n → Bool) := fun c =>
    Finset.univ.filter fun ζ : Fin n → Bool => ∀ j ∈ insert i J, ζ j = Function.update ξ i c j
    with hWb
  have memW : ∀ c ζ, ζ ∈ Wb c ↔ ζ ∈ W ∧ ζ i = c := by
    intro c ζ
    simp only [hWb, hW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      forall_eq_or_imp, Function.update_self]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, h1⟩
      have hji : j ≠ i := fun e => hiJ (e ▸ hj)
      rw [h2 j hj, Function.update_of_ne hji]
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun j hj => ?_⟩
      have hji : j ≠ i := fun e => hiJ (e ▸ hj)
      rw [h1 j hj, Function.update_of_ne hji]
  set N := (Wb false).card with hN
  have hN1 : (Wb true).card = N := L33.card_sub _ _ _
  have hWsplit : ∀ f : (Fin n → Bool) → ℝ, ∑ ζ ∈ W, f ζ = ∑ ζ ∈ Wb true, f ζ + ∑ ζ ∈ Wb false, f ζ := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not W (fun ζ => ζ i = true)]
    congr 1
    · congr 1; ext ζ; rw [Finset.mem_filter, memW]
    · congr 1; ext ζ; rw [Finset.mem_filter, memW]; simp
  have hWcard : W.card = 2 * N := by
    rw [← Finset.card_filter_add_card_filter_not (s := W) (fun ζ => ζ i = true)]
    have e1 : W.filter (fun ζ => ζ i = true) = Wb true := by
      ext ζ; rw [Finset.mem_filter, memW]
    have e0 : W.filter (fun ζ => ¬ ζ i = true) = Wb false := by
      ext ζ; rw [Finset.mem_filter, memW]; simp
    rw [e1, e0, hN1]; ring
  have hNpos : (0 : ℝ) < N := by
    have : Function.update ξ i false ∈ Wb false := by simp [hWb]
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  -- shifting `W₀ → W₁`
  have hshift : ∀ f : (Fin n → Bool) → ℝ,
      ∑ ζ ∈ Wb true, f ζ = ∑ ζ ∈ Wb false, f (Function.update ζ i true) := by
    intro f
    symm
    refine Finset.sum_nbij' (fun ζ => Function.update ζ i true) (fun ζ => Function.update ζ i false)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ζ hζ
      rw [memW] at hζ ⊢
      refine ⟨?_, by simp⟩
      simp only [hW, Finset.mem_filter, Finset.mem_univ, true_and] at hζ ⊢
      intro j hj
      have hji : j ≠ i := fun e => hiJ (e ▸ hj)
      rw [Function.update_of_ne hji]; exact hζ.1 j hj
    · intro ζ hζ
      rw [memW] at hζ ⊢
      refine ⟨?_, by simp⟩
      simp only [hW, Finset.mem_filter, Finset.mem_univ, true_and] at hζ ⊢
      intro j hj
      have hji : j ≠ i := fun e => hiJ (e ▸ hj)
      rw [Function.update_of_ne hji]; exact hζ.1 j hj
    · intro ζ hζ
      rw [memW] at hζ
      simp only [Function.update_idem]
      rw [← hζ.2]; exact Function.update_eq_self i ζ
    · intro ζ hζ
      rw [memW] at hζ
      simp only [Function.update_idem]
      rw [← hζ.2]; exact Function.update_eq_self i ζ
  -- the averages
  have hphib : ∀ c, phi A q I (insert i J) (Function.update ξ i c) h =
      (∑ ζ ∈ Wb c, g ζ) / ((Wb c).card : ℝ) := fun c => rfl
  have hphi : phi A q I J ξ h = (∑ ζ ∈ W, g ζ) / (W.card : ℝ) := rfl
  have hphi' : phi A q (insert i I) J ξ h = (∑ ζ ∈ W, g' ζ) / (W.card : ℝ) := rfl
  have hg'sum : ∑ ζ ∈ W, g' ζ = 2 * ∑ ζ ∈ Wb false, g' ζ := by
    rw [hWsplit, hshift]
    have : ∀ ζ, g' (Function.update ζ i true) = g' ζ := fun ζ => L32.psi_upd q A I i ζ true h
    simp only [this]; ring
  set S1 := ∑ ζ ∈ Wb true, g ζ
  set S0 := ∑ ζ ∈ Wb false, g ζ
  set T := ∑ ζ ∈ Wb false, g' ζ
  have hD : |S1 - S0| ≤ 2 * T := by
    simp only [S1, S0, T]
    rw [hshift, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ζ hζ => ?_)
    rw [memW] at hζ
    have := L32.pointwise hr q A I i hiI ζ h
    have e : Function.update ζ i false = ζ := by rw [← hζ.2]; exact Function.update_eq_self i ζ
    rw [e] at this
    exact this
  rw [hphi, hphi', hWsplit, hg'sum, hWcard, hphib]
  push_cast
  have hcb : ((Wb b).card : ℝ) = N := by cases b <;> simp [hN1, hN]
  rw [hcb]
  cases b
  · rw [show S0 / (N : ℝ) - (S1 + S0) / (2 * N) = -((S1 - S0) / (2 * N)) by field_simp; ring,
      abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [show S1 / (N : ℝ) - (S1 + S0) / (2 * N) = (S1 - S0) / (2 * N) by field_simp; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end HybridXorLift


/-! ## Lemma 4.1 -/

namespace HybridXorLift
namespace L41

open L32

section G3

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos]

/-- product kernel with per-position `2 × 2` factors -/
noncomputable def PK (f : Pos → Bool → Bool → ℝ) (P : Finset Pos) (x y : Pos → Bool) : ℝ :=
  if ∀ p ∉ P, x p = y p then ∏ p ∈ P, f p (x p) (y p) else 0

lemma PK_loc (f : Pos → Bool → Bool → ℝ) {P : Finset Pos} {p : Pos} (hp : p ∉ P)
    (x y : Pos → Bool) (h : x p ≠ y p) : PK f P x y = 0 := by
  unfold PK; rw [if_neg]; intro hc; exact h (hc p hp)

lemma prod_upd' {P : Finset Pos} {p : Pos} (hp : p ∉ P) (f : Pos → Bool → Bool → ℝ)
    (x y : Pos → Bool) :
    ∏ q ∈ P, f q (Function.update x p false q) (Function.update y p false q) =
      ∏ q ∈ P, f q (x q) (y q) := by
  refine Finset.prod_congr rfl fun q hq => ?_
  have : q ≠ p := fun e => hp (e ▸ hq)
  rw [upd_ne this, upd_ne this]

lemma PK_inv (f : Pos → Bool → Bool → ℝ) {P : Finset Pos} {p : Pos} (hp : p ∉ P)
    (x y : Pos → Bool) (h : x p = y p) :
    PK f P x y = PK f P (Function.update x p false) (Function.update y p false) := by
  unfold PK
  have hc := cond_upd hp x y h
  by_cases h1 : ∀ q ∉ P, x q = y q
  · rw [if_pos h1, if_pos (hc.1 h1), prod_upd' hp]
  · rw [if_neg h1, if_neg (mt hc.2 h1)]

lemma PK_insert (f : Pos → Bool → Bool → ℝ) {P : Finset Pos} {p : Pos} (hp : p ∉ P)
    (x y : Pos → Bool) : PK f (insert p P) x y = Tk p (PK f P) (f p) x y := by
  unfold Tk PK
  have hc : (∀ q ∉ insert p P, x q = y q) ↔
      (∀ q ∉ P, Function.update x p false q = Function.update y p false q) := by
    constructor
    · intro hc q hq
      by_cases hqp : q = p
      · subst hqp; simp
      · rw [upd_ne hqp, upd_ne hqp]; exact hc q (by simp [hqp, hq])
    · intro hc q hq
      have hqp : q ≠ p := by rintro rfl; exact hq (Finset.mem_insert_self _ _)
      have := hc q (fun h' => hq (Finset.mem_insert_of_mem h'))
      rwa [upd_ne hqp, upd_ne hqp] at this
  by_cases h1 : ∀ q ∉ insert p P, x q = y q
  · rw [if_pos h1, if_pos (hc.1 h1), Finset.prod_insert hp, prod_upd' hp]
  · rw [if_neg h1, if_neg (mt hc.2 h1), mul_zero]

lemma PK_empty (f : Pos → Bool → Bool → ℝ) (x y : Pos → Bool) :
    PK f ∅ x y = if x = y then 1 else 0 := by
  unfold PK
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]; intro hc; exact h (funext fun q => hc q (Finset.notMem_empty q))

lemma Tk_add (p : Pos) (G : (Pos → Bool) → (Pos → Bool) → ℝ) (M₁ M₂ : Bool → Bool → ℝ) :
    Tk p G (fun b b' => M₁ b b' + M₂ b b') =
      fun x y => 1 * Tk p G M₁ x y + 1 * Tk p G M₂ x y := by
  funext x y; unfold Tk; ring

/-- slicing a nice PSD kernel by a sum of two rank-one `2 × 2` kernels -/
lemma form_Tk2 (p : Pos) (G : (Pos → Bool) → (Pos → Bool) → ℝ) (hG : ∀ c, 0 ≤ form G c)
    (hloc : ∀ x y, x p ≠ y p → G x y = 0)
    (hinv : ∀ x y, x p = y p → G x y = G (Function.update x p false) (Function.update y p false))
    (u v : Bool → ℝ) (c : (Pos → Bool) → ℂ) :
    0 ≤ form (Tk p G fun b b' => u b * u b' + v b * v b') c := by
  rw [Tk_add, form_lin]
  have h1 := form_Tk p G hG hloc hinv u c
  have h2 := form_Tk p G hG hloc hinv v c
  linarith

lemma PK_psd (f : Pos → Bool → Bool → ℝ)
    (hf : ∀ p, ∃ u v : Bool → ℝ, f p = fun b b' => u b * u b' + v b * v b') (P : Finset Pos) :
    ∀ c, 0 ≤ form (PK f P) c := by
  induction P using Finset.induction_on with
  | empty =>
    intro c
    have : PK f (∅ : Finset Pos) = fun x y => if x = y then (1 : ℝ) else 0 := by
      funext x y; exact PK_empty f x y
    rw [this, form_diag]
    exact Finset.sum_nonneg fun x _ => by positivity
  | insert p P hp ih =>
    intro c
    obtain ⟨u, v, huv⟩ := hf p
    have : PK f (insert p P) = Tk p (PK f P) (f p) := by
      funext x y; exact PK_insert f hp x y
    rw [this, huv]
    exact form_Tk2 p _ ih (PK_loc f hp) (PK_inv f hp) u v c

/-- `Z L Z` -/
noncomputable def Lz (τ : ℝ) (b b' : Bool) : ℝ := sg b * Lk τ b b' * sg b'

noncomputable def Mk (τ : ℝ) (S : Finset Pos) (p : Pos) : Bool → Bool → ℝ :=
  if p ∈ S then Lz τ else Lk τ

lemma sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma Lk_dec (τ : ℝ) (hτ : 0 ≤ τ) : ∃ u v : Bool → ℝ, Lk τ = fun b b' => u b * u b' + v b * v b' := by
  set u₁ : Bool → ℝ := fun b => if b then -Real.sqrt (Real.cosh τ - 1) else Real.sqrt (Real.cosh τ + 1)
  set u₂ : Bool → ℝ := fun b => if b then -Real.sqrt (Real.cosh τ + 1) else Real.sqrt (Real.cosh τ - 1)
  refine ⟨fun b => u₁ b / Real.sqrt 2, fun b => u₂ b / Real.sqrt 2, ?_⟩
  funext b b'
  have h1 := congrFun (congrFun (rank1_plus τ hτ) b) b'
  have h2 := congrFun (congrFun (rank1_minus τ hτ) b) b'
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [u₁, u₂]
  linarith

lemma scale_dec (a : ℝ) (ha : 0 ≤ a) (f : Bool → Bool → ℝ)
    (hf : ∃ u v : Bool → ℝ, f = fun b b' => u b * u b' + v b * v b') :
    ∃ u v : Bool → ℝ, (fun b b' => a * f b b') = fun b b' => u b * u b' + v b * v b' := by
  obtain ⟨u, v, huv⟩ := hf
  refine ⟨fun b => Real.sqrt a * u b, fun b => Real.sqrt a * v b, ?_⟩
  funext b b'
  rw [huv]
  have := Real.mul_self_sqrt ha
  simp only
  linear_combination (-(u b * u b' + v b * v b')) * this

lemma Lz_dec (τ : ℝ) (hτ : 0 ≤ τ) : ∃ u v : Bool → ℝ, Lz τ = fun b b' => u b * u b' + v b * v b' := by
  obtain ⟨u, v, huv⟩ := Lk_dec τ hτ
  refine ⟨fun b => sg b * u b, fun b => sg b * v b, ?_⟩
  funext b b'
  unfold Lz; rw [huv]; ring

lemma sinh_cosh_id (τ : ℝ) :
    (Real.exp (2 * τ) + 1) * Real.sinh τ = (Real.exp (2 * τ) - 1) * Real.cosh τ := by
  rw [Real.sinh_eq, Real.cosh_eq, show 2 * τ = τ + τ by ring, Real.exp_add, Real.exp_neg]
  have : Real.exp τ ≠ 0 := Real.exp_ne_zero τ
  field_simp

lemma gap_dec (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ u v : Bool → ℝ, (fun b b' => Real.exp (2 * τ) * Lk τ b b' - Lz τ b b') =
      fun b b' => u b * u b' + v b * v b' := by
  set K := (Real.exp (2 * τ) - 1) * Real.cosh τ
  have hK : 0 ≤ K := by
    have : 1 ≤ Real.exp (2 * τ) := Real.one_le_exp (by linarith)
    have := Real.cosh_pos τ
    exact mul_nonneg (by linarith) this.le
  refine ⟨fun b => if b then -Real.sqrt K else Real.sqrt K, fun _ => 0, ?_⟩
  have hsq : Real.sqrt K * Real.sqrt K = (Real.exp (2 * τ) - 1) * Real.cosh τ :=
    Real.mul_self_sqrt hK
  have hid := sinh_cosh_id τ
  funext b b'
  cases b <;> cases b' <;>
    simp only [Lz, Lk, sg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    first | linear_combination (-1 : ℝ) * hsq | linear_combination hsq - hid

lemma Mk_dec (τ : ℝ) (hτ : 0 ≤ τ) (S : Finset Pos) (p : Pos) :
    ∃ u v : Bool → ℝ, Mk τ S p = fun b b' => u b * u b' + v b * v b' := by
  unfold Mk; split_ifs
  · exact Lz_dec τ hτ
  · exact Lk_dec τ hτ

theorem gap (τ : ℝ) (hτ : 0 ≤ τ) (S P : Finset Pos) :
    ∀ c, 0 ≤ form (fun x y => Real.exp (2 * τ * (S ∩ P).card) * PK (fun _ => Lk τ) P x y +
      (-1) * PK (Mk τ S) P x y) c := by
  induction P using Finset.induction_on with
  | empty =>
    intro c
    have : (fun x y => Real.exp (2 * τ * (S ∩ (∅ : Finset Pos)).card) *
        PK (fun _ => Lk τ) (∅ : Finset Pos) x y + (-1) * PK (Mk τ S) ∅ x y) =
        fun x y => if x = y then (0 : ℝ) else 0 := by
      funext x y
      rw [PK_empty, PK_empty]
      split_ifs <;> simp
    rw [this, form_diag]
    simp
  | insert p P hp ih =>
    intro c
    set E := Real.exp (2 * τ * (S ∩ P).card)
    set G : (Pos → Bool) → (Pos → Bool) → ℝ :=
      fun x y => E * PK (fun _ => Lk τ) P x y + (-1) * PK (Mk τ S) P x y with hG
    have hGloc : ∀ x y, x p ≠ y p → G x y = 0 := by
      intro x y hxy
      simp only [hG]
      rw [PK_loc _ hp x y hxy, PK_loc _ hp x y hxy]; ring
    have hGinv : ∀ x y, x p = y p →
        G x y = G (Function.update x p false) (Function.update y p false) := by
      intro x y hxy
      simp only [hG]
      rw [← PK_inv _ hp x y hxy, ← PK_inv _ hp x y hxy]
    by_cases hpS : p ∈ S
    · have hcard : (S ∩ insert p P).card = (S ∩ P).card + 1 := by
        rw [Finset.inter_insert_of_mem hpS, Finset.card_insert_of_notMem]
        intro h'; exact hp (Finset.mem_inter.1 h').2
      have hk : (fun x y => Real.exp (2 * τ * (S ∩ insert p P).card) *
          PK (fun _ => Lk τ) (insert p P) x y + (-1) * PK (Mk τ S) (insert p P) x y) =
          fun x y => 1 * Tk p G (fun b b' => Real.exp (2 * τ) * Lk τ b b') x y +
            1 * Tk p (PK (Mk τ S) P) (fun b b' => Real.exp (2 * τ) * Lk τ b b' - Lz τ b b') x y := by
        funext x y
        rw [PK_insert _ hp, PK_insert _ hp, hcard]
        simp only [Tk, hG, Mk, if_pos hpS, E]
        push_cast
        rw [show 2 * τ * ((S ∩ P).card + 1 : ℝ) = 2 * τ * (S ∩ P).card + 2 * τ by ring, Real.exp_add]
        ring
      rw [hk, form_lin]
      obtain ⟨u, v, huv⟩ := scale_dec (Real.exp (2 * τ)) (Real.exp_pos _).le _ (Lk_dec τ hτ)
      obtain ⟨u', v', huv'⟩ := gap_dec τ hτ
      have h1 : 0 ≤ form (Tk p G (fun b b' => Real.exp (2 * τ) * Lk τ b b')) c := by
        rw [huv]; exact form_Tk2 p G ih hGloc hGinv u v c
      have h2 : 0 ≤ form (Tk p (PK (Mk τ S) P)
          (fun b b' => Real.exp (2 * τ) * Lk τ b b' - Lz τ b b')) c := by
        rw [huv']
        exact form_Tk2 p _ (PK_psd _ (Mk_dec τ hτ S) P) (PK_loc _ hp) (PK_inv _ hp) u' v' c
      linarith
    · have hcard : (S ∩ insert p P) = S ∩ P := Finset.inter_insert_of_notMem hpS
      have hk : (fun x y => Real.exp (2 * τ * (S ∩ insert p P).card) *
          PK (fun _ => Lk τ) (insert p P) x y + (-1) * PK (Mk τ S) (insert p P) x y) =
          Tk p G (Lk τ) := by
        funext x y
        rw [PK_insert _ hp, PK_insert _ hp, hcard]
        simp only [Tk, hG, Mk, if_neg hpS, E]
        ring
      rw [hk]
      obtain ⟨u, v, huv⟩ := Lk_dec τ hτ
      rw [huv]
      exact form_Tk2 p G ih hGloc hGinv u v c

theorem gap' (τ : ℝ) (hτ : 0 ≤ τ) (S P : Finset Pos) (c : (Pos → Bool) → ℂ) :
    form (PK (Mk τ S) P) c ≤ Real.exp (2 * τ * (S ∩ P).card) * form (KP τ P) c := by
  have h := gap τ hτ S P c
  rw [form_lin] at h
  have : KP τ P = PK (fun _ => Lk τ) P := rfl
  rw [this]
  linarith

/-- conjugating by the character `∏_{p ∈ S} (−1)^{x_p}` -/
lemma form_conj (τ : ℝ) (S P : Finset Pos) (c : (Pos → Bool) → ℂ) :
    form (KP τ P) (fun x => ((∏ p ∈ S, sg (x p) : ℝ) : ℂ) * c x) = form (PK (Mk τ S) P) c := by
  unfold form
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have key : (∏ p ∈ S, sg (x p)) * KP τ P x y * (∏ p ∈ S, sg (y p)) = PK (Mk τ S) P x y := by
    unfold KP PK
    by_cases hc : ∀ p ∉ P, x p = y p
    · rw [if_pos hc, if_pos hc]
      have e1 : ∀ p, sg (x p) * sg (y p) = if p ∈ P then sg (x p) * sg (y p) else 1 := by
        intro p
        split_ifs with hp
        · rfl
        · rw [hc p hp]; cases y p <;> norm_num [sg]
      have e2 : (∏ p ∈ S, sg (x p)) * (∏ p ∈ S, sg (y p)) = ∏ p ∈ S ∩ P, (sg (x p) * sg (y p)) := by
        rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun p _ => e1 p), ← Finset.prod_filter,
          Finset.filter_mem_eq_inter]
      rw [show (∏ p ∈ S, sg (x p)) * (∏ p ∈ P, Lk τ (x p) (y p)) * (∏ p ∈ S, sg (y p)) =
        ((∏ p ∈ S, sg (x p)) * (∏ p ∈ S, sg (y p))) * (∏ p ∈ P, Lk τ (x p) (y p)) by ring, e2]
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.prod_filter,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold Mk Lz
      split_ifs <;> ring
    · rw [if_neg hc, if_neg hc]; ring
  rw [← key]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

end G3


section Tree

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}

lemma decode_encode (k w : ℕ) (y : (Fin k → ι × Bool) × Fin w) :
    decodeStep k w (encodeStep y) = some y := by
  unfold decodeStep encodeStep
  have h : (List.ofFn y.1).length = k ∧ (y.2 : ℕ) < w := ⟨List.length_ofFn, y.2.2⟩
  rw [dif_pos h]
  congr 1
  refine Prod.ext ?_ (Fin.ext rfl)
  funext l
  simp

lemma ampl_append : ∀ (h : List (Step ι)) (A : ParallelHybridAlg ι α) (k w : ℕ)
    (S : ParallelSub ι k w) (next : (Fin k → ι × Bool) × Fin w → ParallelHybridAlg ι α),
    A.nodeAt h = some (.round k w S next) →
    ∀ (x : ι → Bool) (y : (Fin k → ι × Bool) × Fin w),
      A.ampl x (h ++ [encodeStep y]) =
        A.ampl x h * inner ℂ (QAlgorithms.ket y) (S.finalState x) := by
  intro h
  induction h with
  | nil =>
    intro A k w S next hA x y
    simp only [ParallelHybridAlg.nodeAt, Option.some.injEq] at hA
    subst hA
    simp only [List.nil_append, ParallelHybridAlg.ampl, decode_encode, L32.ampl_nil, mul_one,
      one_mul]
  | cons u l ih =>
    intro A k w S next hA x y
    cases A with
    | halt a => simp [ParallelHybridAlg.nodeAt] at hA
    | round k' w' S' next' =>
      simp only [ParallelHybridAlg.nodeAt] at hA
      simp only [List.cons_append, ParallelHybridAlg.ampl]
      cases hd : decodeStep k' w' u with
      | none => rw [hd] at hA; simp at hA
      | some y' =>
        rw [hd] at hA
        simp only at hA
        simp only
        rw [ih (next' y') k w S next hA x y]
        ring

lemma k_le : ∀ (h : List (Step ι)) (A : ParallelHybridAlg ι α) (q k w : ℕ)
    (S : ParallelSub ι k w) (next : (Fin k → ι × Bool) × Fin w → ParallelHybridAlg ι α),
    A.SlotsAtMost q → A.nodeAt h = some (.round k w S next) → k ≤ q := by
  intro h
  induction h with
  | nil =>
    intro A q k w S next hq hA
    simp only [ParallelHybridAlg.nodeAt, Option.some.injEq] at hA
    subst hA
    exact hq.1
  | cons u l ih =>
    intro A q k w S next hq hA
    cases A with
    | halt a => simp [ParallelHybridAlg.nodeAt] at hA
    | round k' w' S' next' =>
      simp only [ParallelHybridAlg.nodeAt] at hA
      cases hd : decodeStep k' w' u with
      | none => rw [hd] at hA; simp at hA
      | some y' =>
        rw [hd] at hA
        exact ih (next' y') q k w S next (hq.2 y') hA

end Tree

lemma inner_ket {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (QAlgorithms.ket y) ψ = ψ y := by
  unfold QAlgorithms.ket
  rw [EuclideanSpace.inner_single_left]
  simp

lemma sum_conj_act {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (f g : ι → ℂ) :
    ∑ y, (starRingEnd ℂ) (V.mulVec f y) * V.mulVec g y = ∑ z, (starRingEnd ℂ) (f z) * g z := by
  have hV' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hentry : ∀ z w, ∑ y, (starRingEnd ℂ) (V y z) * V y w = if z = w then 1 else 0 := by
    intro z w
    have := congrFun (congrFun hV' z) w
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z]
  · rw [← Finset.sum_congr rfl (fun y _ => by ring :
      ∀ y ∈ Finset.univ, (starRingEnd ℂ) (f z) * g z * ((starRingEnd ℂ) (V y z) * V y z) =
        (starRingEnd ℂ) (V y z) * (starRingEnd ℂ) (f z) * (V y z * g z)),
      ← Finset.mul_sum, hentry, if_pos rfl, mul_one]
  · intro w _ hw
    rw [← Finset.sum_congr rfl (fun y _ => by ring :
      ∀ y ∈ Finset.univ, (starRingEnd ℂ) (f z) * g w * ((starRingEnd ℂ) (V y z) * V y w) =
        (starRingEnd ℂ) (V y z) * (starRingEnd ℂ) (f z) * (V y w * g w)),
      ← Finset.mul_sum, hentry, if_neg (Ne.symm hw), mul_zero]
  · simp

/-- the real oracle sign of a slot configuration -/
def osg {ι : Type} {k : ℕ} (a : Fin k → ι × Bool) (x : ι → Bool) : ℝ :=
  ∏ l, (if (a l).2 && x (a l).1 then (-1 : ℝ) else 1)

lemma oracle_act {ι : Type} [Fintype ι] [DecidableEq ι] (k w : ℕ) (x : ι → Bool)
    (st : EuclideanSpace ℂ ((Fin k → ι × Bool) × Fin w)) (p : (Fin k → ι × Bool) × Fin w) :
    (QAlgorithms.act (parallelOracle k w x) st) p = (osg p.1 x : ℂ) * st p := by
  unfold QAlgorithms.act parallelOracle osg
  simp only [WithLp.ofLp_toLp, Matrix.mulVec_diagonal]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- Parseval for the outcomes of a parallel subroutine -/
lemma outcome_parseval {ι : Type} [Fintype ι] [DecidableEq ι] {k w : ℕ} (S : ParallelSub ι k w)
    (x x' : ι → Bool) :
    ∑ y, (starRingEnd ℂ) (S.finalState x y) * S.finalState x' y =
      ∑ p, ((‖S.start p‖ ^ 2 * osg p.1 x * osg p.1 x' : ℝ) : ℂ) := by
  unfold ParallelSub.finalState
  simp only [QAlgorithms.act, WithLp.ofLp_toLp]
  rw [sum_conj_act _ S.V.2]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := oracle_act k w x S.start p
  have h2 := oracle_act k w x' S.start p
  simp only [QAlgorithms.act, WithLp.ofLp_toLp] at h1 h2
  rw [h1, h2]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  rw [← Complex.conj_mul']
  ring


section Count

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- number of active slots addressing position `pos` -/
def cnt {k : ℕ} (a : Fin k → ι × Bool) (pos : ι) : ℕ :=
  (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1 = pos).card

/-- positions addressed an odd number of times -/
def Sa {k : ℕ} (a : Fin k → ι × Bool) : Finset ι := Finset.univ.filter fun pos => Odd (cnt a pos)

lemma sg_pow (b : Bool) (m : ℕ) : sg b ^ m = if Odd m then sg b else 1 := by
  cases b
  · simp [sg]
  · simp only [sg, if_true]
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, if_neg (Nat.not_odd_iff_even.2 hm)]
    · rw [hm.neg_one_pow, if_pos hm]

lemma osg_eq {k : ℕ} (a : Fin k → ι × Bool) (x : ι → Bool) :
    osg a x = ∏ pos ∈ Sa a, sg (x pos) := by
  unfold osg
  have e1 : ∀ l, (if (a l).2 && x (a l).1 then (-1 : ℝ) else 1) =
      if (a l).2 = true then sg (x (a l).1) else 1 := by
    intro l; cases (a l).2 <;> cases x (a l).1 <;> simp [sg]
  simp only [e1]
  rw [← Finset.prod_filter, ← Finset.prod_fiberwise (Finset.univ.filter fun l => (a l).2 = true)
    (fun l => (a l).1)]
  unfold Sa
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun pos _ => ?_
  rw [Finset.prod_congr rfl (fun l hl => by rw [(Finset.mem_filter.1 hl).2]), Finset.prod_const,
    Finset.filter_filter, ← sg_pow]
  rfl

end Count

variable {n r : ℕ}

lemma Sa_card {k : ℕ} (a : Fin k → (Fin n × Fin r) × Bool) (I : Finset (Fin n)) :
    (Sa a ∩ I ×ˢ (Finset.univ : Finset (Fin r))).card ≤
      (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 ∈ I).card := by
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun l =>
    (a l).2 = true ∧ (a l).1.1 ∈ I).image (fun l => (a l).1)) ?_) Finset.card_image_le
  intro pos hpos
  rw [Finset.mem_inter, Sa, Finset.mem_filter, Finset.mem_product] at hpos
  obtain ⟨⟨_, hodd⟩, hI, _⟩ := hpos
  have hne : cnt a pos ≠ 0 := by
    intro h0; rw [h0] at hodd; exact (Nat.not_odd_zero) hodd
  obtain ⟨l, hl⟩ := Finset.card_ne_zero.1 hne
  rw [Finset.mem_filter] at hl
  rw [Finset.mem_image]
  refine ⟨l, ?_, hl.2.2⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, hl.2.1, ?_⟩
  rw [hl.2.2]; exact hI

lemma count_sum {k : ℕ} (a : Fin k → (Fin n × Fin r) × Bool) (I : Finset (Fin n)) :
    ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 ∈ I).card : ℝ) =
      ∑ i ∈ I, ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => (a l).1.1) (t := I)
    (fun l hl => (Finset.mem_filter.1 hl).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 2
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hi⟩, h3⟩

lemma exp_le (q m : ℕ) (hq : 1 ≤ q) (hm : m ≤ q) :
    Real.exp (2 * (1 / (2 * (q : ℝ))) * m) ≤ 1 + 2 * m / q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  set t : ℝ := m / q with ht
  have e : 2 * (1 / (2 * (q : ℝ))) * m = t := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hqpos]; exact_mod_cast hm
  rw [e]
  have h := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht0]; exact ht1)
  have h2 := (abs_le.1 h).2
  have : 2 * (m : ℝ) / q = 2 * t := by rw [ht]; ring
  rw [this]
  nlinarith

lemma start_sum {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w) :
    ∑ p, ‖S.start p‖ ^ 2 = 1 := by
  have h2 : ‖S.start‖ ^ 2 = 1 := by rw [S.start_unit]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  exact h2

lemma kp_nonneg (τ : ℝ) (hτ : 0 ≤ τ) (P : Finset (Fin n × Fin r)) (c : (Fin n × Fin r → Bool) → ℂ) :
    0 ≤ form (KP τ P) c := le_trans (abs_nonneg _) (core τ hτ P c)

/-- one-subroutine growth of a single potential `Ψ_{I,ζ}` -/
theorem step {α : Type} (q : ℕ) (hq : 1 ≤ q) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (h : List (Step (Fin n × Fin r))) (k w : ℕ) (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (hh : A.nodeAt h = some (.round k w S next)) (hk : k ≤ q)
    (I : Finset (Fin n)) (ζ : Fin n → Bool) :
    ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, psi A q I ζ (h ++ [encodeStep y]) ≤
      (1 + (2 / (q : ℝ)) * ∑ i ∈ I, S.queryWeight i) * psi A q I ζ h := by
  classical
  set τ : ℝ := 1 / (2 * (q : ℝ)) with hτdef
  have hτ : 0 ≤ τ := by positivity
  set P := I ×ˢ (Finset.univ : Finset (Fin r))
  set X : Finset (Fin n × Fin r → Bool) := Xf I ζ
  set c : (Fin n × Fin r → Bool) → ℂ := fun x => if x ∈ X then A.ampl x h else 0 with hc
  set K := KP τ P
  set M : ℝ := ((X.card : ℕ) : ℝ)
  have hpsi : psi A q I ζ h = M⁻¹ * form K c := psi_eq q A I ζ h
  have hpsiy : ∀ y, psi A q I ζ (h ++ [encodeStep y]) =
      M⁻¹ * form K (fun x => c x * S.finalState x y) := by
    intro y
    rw [psi_eq]
    congr 2
    funext x
    simp only [hc]
    split_ifs
    · rw [ampl_append h A k w S next hh x y, inner_ket]
    · simp
  -- the outcome sum of the forms
  have hsum : ∑ y, form K (fun x => c x * S.finalState x y) =
      ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
        ‖S.start p‖ ^ 2 * form K (fun x => ((osg p.1 x : ℝ) : ℂ) * c x) := by
    unfold form
    rw [← Complex.re_sum]
    simp only [← Complex.re_ofReal_mul]
    rw [← Complex.re_sum]
    congr 1
    have L : ∀ x x', ∑ y, (starRingEnd ℂ) (c x * S.finalState x y) * (K x x' : ℂ) *
        (c x' * S.finalState x' y) =
        ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w, ((‖S.start p‖ ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ) (((osg p.1 x : ℝ) : ℂ) * c x) * (K x x' : ℂ) *
            (((osg p.1 x' : ℝ) : ℂ) * c x')) := by
      intro x x'
      have hp := outcome_parseval S x x'
      have e1 : ∑ y, (starRingEnd ℂ) (c x * S.finalState x y) * (K x x' : ℂ) *
          (c x' * S.finalState x' y) = ((starRingEnd ℂ) (c x) * (K x x' : ℂ) * c x') *
            ∑ y, (starRingEnd ℂ) (S.finalState x y) * S.finalState x' y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [map_mul]; ring
      rw [e1, hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    calc ∑ y, ∑ x, ∑ x', (starRingEnd ℂ) (c x * S.finalState x y) * (K x x' : ℂ) *
          (c x' * S.finalState x' y)
        = ∑ x, ∑ x', ∑ y, (starRingEnd ℂ) (c x * S.finalState x y) * (K x x' : ℂ) *
          (c x' * S.finalState x' y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ x, ∑ x', ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w, ((‖S.start p‖ ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ) (((osg p.1 x : ℝ) : ℂ) * c x) * (K x x' : ℂ) *
            (((osg p.1 x' : ℝ) : ℂ) * c x')) := by
          simp only [L]
      _ = _ := by
          rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
          simp only [Finset.mul_sum]
  -- the bound for one slot configuration
  set cI : (Fin k → (Fin n × Fin r) × Bool) → ℝ := fun a =>
    ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 ∈ I).card : ℝ) with hcI
  have hK0 : 0 ≤ form K c := kp_nonneg τ hτ P c
  have hcfg : ∀ a : Fin k → (Fin n × Fin r) × Bool,
      form K (fun x => ((osg a x : ℝ) : ℂ) * c x) ≤ (1 + (2 / (q : ℝ)) * cI a) * form K c := by
    intro a
    have e : (fun x => ((osg a x : ℝ) : ℂ) * c x) =
        fun x => ((∏ pos ∈ Sa a, sg (x pos) : ℝ) : ℂ) * c x := by
      funext x; rw [osg_eq]
    rw [e, form_conj τ (Sa a) P c]
    refine le_trans (gap' τ hτ (Sa a) P c) (mul_le_mul_of_nonneg_right ?_ hK0)
    have hm := Sa_card a I
    have hck : (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 ∈ I).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp
    have h1 := exp_le q (Sa a ∩ P).card hq (le_trans hm (le_trans hck hk))
    rw [hτdef]
    refine le_trans h1 ?_
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have : ((Sa a ∩ P).card : ℝ) ≤ cI a := by simp only [hcI]; exact_mod_cast hm
    rw [show (2 : ℝ) * ((Sa a ∩ P).card : ℝ) / q = 2 / q * ((Sa a ∩ P).card : ℝ) by ring]
    gcongr
  have hweights : ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
      ‖S.start p‖ ^ 2 * (1 + (2 / (q : ℝ)) * cI p.1) =
      1 + (2 / (q : ℝ)) * ∑ i ∈ I, S.queryWeight i := by
    have e1 : ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
        ‖S.start p‖ ^ 2 * (1 + (2 / (q : ℝ)) * cI p.1) =
        ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w, ‖S.start p‖ ^ 2 +
          (2 / (q : ℝ)) * ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
            ‖S.start p‖ ^ 2 * cI p.1 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [e1, start_sum]
    congr 2
    unfold ParallelSub.queryWeight
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hcI]
    rw [← Finset.sum_mul, ← Finset.mul_sum, count_sum]
  calc ∑ y, psi A q I ζ (h ++ [encodeStep y])
      = M⁻¹ * ∑ y, form K (fun x => c x * S.finalState x y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => hpsiy y
    _ = M⁻¹ * ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
        ‖S.start p‖ ^ 2 * form K (fun x => ((osg p.1 x : ℝ) : ℂ) * c x) := by rw [hsum]
    _ ≤ M⁻¹ * ∑ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
        ‖S.start p‖ ^ 2 * ((1 + (2 / (q : ℝ)) * cI p.1) * form K c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcfg p.1) (by positivity)
    _ = (1 + (2 / (q : ℝ)) * ∑ i ∈ I, S.queryWeight i) * psi A q I ζ h := by
        rw [hpsi, ← hweights]
        simp only [← mul_assoc, ← Finset.sum_mul]
        ring

end L41

theorem lemma_4_1' {n r : ℕ} {α : Type} (q : ℕ) (hq : 1 ≤ q)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q)
    (h : List (Step (Fin n × Fin r))) (k w : ℕ) (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (hh : A.nodeAt h = some (.round k w S next))
    (J : Finset (Fin n)) (ξ : Fin n → Bool) (I : Finset (Fin n)) :
    ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, phi A q I J ξ (h ++ [encodeStep y]) ≤
      (1 + (2 / (q : ℝ)) * ∑ i ∈ I, queryWeightAt A h i) * phi A q I J ξ h := by
  have hk : k ≤ q := L41.k_le h A q k w S next hA hh
  have hqw : ∀ i, queryWeightAt A h i = S.queryWeight i := by
    intro i; unfold queryWeightAt; rw [hh]
  simp only [hqw]
  set C := 1 + (2 / (q : ℝ)) * ∑ i ∈ I, S.queryWeight i
  unfold phi cubeAvg
  rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun ζ _ => L41.step q hq A h k w S next hh hk I ζ

end HybridXorLift



set_option autoImplicit false

namespace HybridXorLift
namespace L42

variable {n r : ℕ} {α : Type}

lemma theta_pos (A : ParallelHybridAlg (Fin n × Fin r) α) (q : ℕ)
    (h : List (Step (Fin n × Fin r))) (i : Fin n) : 0 < theta A q h i := Real.exp_pos _

lemma phi_nonneg (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (I J : Finset (Fin n)) (ξ : Fin n → Bool) (h : List (Step (Fin n × Fin r))) :
    0 ≤ phi A q I J ξ h := by
  unfold phi cubeAvg
  exact div_nonneg (Finset.sum_nonneg fun ζ _ => (lemma_3_2' hr q A I ζ h).1) (Nat.cast_nonneg _)

lemma prod_nonneg' (A : ParallelHybridAlg (Fin n × Fin r) α) (q : ℕ)
    (h : List (Step (Fin n × Fin r))) (I : Finset (Fin n)) :
    0 ≤ ∏ i ∈ I, theta A q h i := Finset.prod_nonneg fun i _ => (theta_pos A q h i).le

lemma wP_nonneg (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (J : Finset (Fin n)) (ξ : Fin n → Bool) (h : List (Step (Fin n × Fin r))) :
    0 ≤ weightedPotential A q J ξ h :=
  Finset.sum_nonneg fun I _ => mul_nonneg (prod_nonneg' A q h I) (phi_nonneg hr q A I J ξ h)

lemma pot_nonneg (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (z : Fin n → Bool) (h : List (Step (Fin n × Fin r))) : 0 ≤ potentialAt A q z h :=
  wP_nonneg hr q A _ z h

lemma theta_ge_one (A : ParallelHybridAlg (Fin n × Fin r) α) (q : ℕ)
    (h : List (Step (Fin n × Fin r))) (i : Fin n) (hi : i ∉ revealed A h) :
    1 ≤ theta A q h i := by
  unfold revealed at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
  unfold theta
  apply Real.one_le_exp
  apply mul_nonneg (by positivity)
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith

lemma delta_le (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (z : Fin n → Bool) (h : List (Step (Fin n × Fin r))) :
    delta A q (revealed A h) z h ≤ potentialAt A q z h := by
  unfold delta potentialAt weightedPotential
  apply Finset.sum_le_sum
  intro I hI
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI
  have h1 : 1 ≤ ∏ i ∈ I, theta A q h i := by
    calc (1 : ℝ) = ∏ i ∈ I, (1 : ℝ) := Finset.prod_const_one.symm
      _ ≤ ∏ i ∈ I, theta A q h i := Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun i hi => theta_ge_one A q h i (Finset.mem_compl.1 (hI.1 hi)))
  exact le_mul_of_one_le_left (phi_nonneg hr q A I _ z h) h1

lemma qW_nonneg (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (i : Fin n) : 0 ≤ queryWeightAt A h i := by
  unfold queryWeightAt
  split
  · unfold ParallelSub.queryWeight
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _) (Nat.cast_nonneg _)
  · exact le_refl 0

lemma cum_snoc (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (u : Step (Fin n × Fin r)) (i : Fin n) :
    cumWeight A (h ++ [u]) i = cumWeight A h i + queryWeightAt A h i := by
  unfold cumWeight
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [List.take_append_of_le_length (by simp at ht; omega)]
  · rw [List.take_left]

lemma theta_snoc (A : ParallelHybridAlg (Fin n × Fin r) α) (q : ℕ)
    (h : List (Step (Fin n × Fin r))) (u : Step (Fin n × Fin r)) (i : Fin n) :
    theta A q (h ++ [u]) i =
      theta A q h i * Real.exp (-(2 / (q : ℝ)) * queryWeightAt A h i) := by
  unfold theta
  rw [cum_snoc, ← Real.exp_add]
  congr 1
  ring

lemma rev_snoc (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (u : Step (Fin n × Fin r)) :
    revealed A (h ++ [u]) = Finset.univ.filter
      (fun i => (r : ℝ) / 100 ≤ cumWeight A h i + queryWeightAt A h i) := by
  unfold revealed
  simp only [cum_snoc]

lemma reveal_one (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (h : List (Step (Fin n × Fin r))) (z : Fin n → Bool) (J : Finset (Fin n)) (i : Fin n)
    (hiJ : i ∉ J) (hθ : 1 ≤ theta A q h i) :
    weightedPotential A q (insert i J) z h ≤ weightedPotential A q J z h := by
  classical
  unfold weightedPotential
  set f : Finset (Fin n) → ℝ := fun I => (∏ j ∈ I, theta A q h j) * phi A q I J z h with hf
  set T' := (insert i J)ᶜ.powerset.filter (·.Nonempty) with hT'
  set T := Jᶜ.powerset.filter (·.Nonempty) with hT
  have hf0 : ∀ I, 0 ≤ f I := fun I => mul_nonneg (prod_nonneg' A q h I) (phi_nonneg hr q A I J z h)
  have hmT' : ∀ I ∈ T', i ∉ I ∧ (∀ j ∈ I, j ∉ J) ∧ I.Nonempty := by
    intro I hI
    simp only [hT', Finset.mem_filter, Finset.mem_powerset] at hI
    refine ⟨fun hi => ?_, fun j hj hjJ => ?_, hI.2⟩
    · have := hI.1 hi; simp at this
    · have := hI.1 hj; simp [hjJ] at this
  -- step 1
  have step1 : ∑ I ∈ T', (∏ j ∈ I, theta A q h j) * phi A q I (insert i J) z h ≤
      ∑ I ∈ T', (f I + f (insert i I)) := by
    apply Finset.sum_le_sum
    intro I hI
    obtain ⟨hiI, _, _⟩ := hmT' I hI
    have hi : i ∉ I ∪ J := by
      rw [Finset.mem_union]; rintro (h1 | h1)
      · exact hiI h1
      · exact hiJ h1
    have h34 := lemma_3_4' hr q A h J z I i hi (z i)
    rw [Function.update_eq_self] at h34
    have h34' := (abs_le.1 h34).2
    have hP := prod_nonneg' A q h I
    have hφ := phi_nonneg hr q A (insert i I) J z h
    simp only [hf]
    rw [Finset.prod_insert hiI]
    calc (∏ j ∈ I, theta A q h j) * phi A q I (insert i J) z h
        ≤ (∏ j ∈ I, theta A q h j) * (phi A q I J z h + phi A q (insert i I) J z h) :=
          mul_le_mul_of_nonneg_left (by linarith) hP
      _ = (∏ j ∈ I, theta A q h j) * phi A q I J z h +
            1 * (∏ j ∈ I, theta A q h j) * phi A q (insert i I) J z h := by ring
      _ ≤ (∏ j ∈ I, theta A q h j) * phi A q I J z h +
            theta A q h i * (∏ j ∈ I, theta A q h j) * phi A q (insert i I) J z h := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hP) hφ
          linarith
  -- step 2
  have hinj : Set.InjOn (insert i) (T' : Set (Finset (Fin n))) := by
    intro I1 h1 I2 h2 he
    have a1 := (hmT' I1 h1).1
    have a2 := (hmT' I2 h2).1
    rw [← Finset.erase_insert a1, ← Finset.erase_insert a2]
    exact congrArg (fun s => Finset.erase s i) he
  have hdisj : Disjoint T' (T'.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro I hI hI'
    obtain ⟨I0, _, rfl⟩ := Finset.mem_image.1 hI'
    exact (hmT' _ hI).1 (Finset.mem_insert_self _ _)
  have hsub : T' ∪ T'.image (insert i) ⊆ T := by
    intro I hI
    simp only [hT, Finset.mem_filter, Finset.mem_powerset]
    rcases Finset.mem_union.1 hI with hI | hI
    · obtain ⟨_, hJ, hne⟩ := hmT' I hI
      exact ⟨fun j hj => Finset.mem_compl.2 (hJ j hj), hne⟩
    · obtain ⟨I0, hI0, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨_, hJ, _⟩ := hmT' I0 hI0
      refine ⟨fun j hj => ?_, Finset.insert_nonempty _ _⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_compl.2 hiJ
      · exact Finset.mem_compl.2 (hJ j hj)
  calc _ ≤ ∑ I ∈ T', (f I + f (insert i I)) := step1
    _ = ∑ I ∈ T', f I + ∑ I ∈ T'.image (insert i), f I := by
        rw [Finset.sum_add_distrib, Finset.sum_image (fun a ha b hb e => hinj ha hb e)]
    _ = ∑ I ∈ T' ∪ T'.image (insert i), f I := (Finset.sum_union hdisj).symm
    _ ≤ ∑ I ∈ T, f I := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => hf0 I)

lemma reveal_many (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (h : List (Step (Fin n × Fin r))) (z : Fin n → Bool) (J R : Finset (Fin n))
    (hR : ∀ i ∈ R, 1 ≤ theta A q h i) :
    weightedPotential A q (R ∪ J) z h ≤ weightedPotential A q J z h := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert a R ha ih =>
    have ih' := ih (fun i hi => hR i (Finset.mem_insert_of_mem hi))
    rw [Finset.insert_union]
    by_cases hm : a ∈ R ∪ J
    · rw [Finset.insert_eq_of_mem hm]; exact ih'
    · exact le_trans (reveal_one hr q A h z _ a hm (hR a (Finset.mem_insert_self _ _))) ih'

/-- (4.11) -/
lemma part1 (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (hA : A.SlotsAtMost q) (z : Fin n → Bool) (h : List (Step (Fin n × Fin r))) (k w : ℕ)
    (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (hh : A.nodeAt h = some (.round k w S next)) :
    ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, potentialAt A q z (h ++ [encodeStep y]) ≤
      potentialAt A q z h := by
  classical
  set Jp := Finset.univ.filter
    (fun i => (r : ℝ) / 100 ≤ cumWeight A h i + queryWeightAt A h i) with hJp
  have hJJ : revealed A h ⊆ Jp := by
    intro i hi
    simp only [revealed, hJp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith [qW_nonneg A h i]
  unfold potentialAt
  simp only [rev_snoc]
  have hmain : ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
      weightedPotential A q Jp z (h ++ [encodeStep y]) ≤ weightedPotential A q Jp z h := by
    unfold weightedPotential
    simp only [theta_snoc, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro I _
    set Θ := ∏ i ∈ I, theta A q h i with hΘdef
    set E := ∏ i ∈ I, Real.exp (-(2 / (q : ℝ)) * queryWeightAt A h i) with hEdef
    set x := (2 / (q : ℝ)) * ∑ i ∈ I, queryWeightAt A h i with hx
    have hE : E = Real.exp (-x) := by
      rw [hEdef, ← Real.exp_sum]
      congr 1
      simp only [hx, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    have h41 := lemma_4_1' q hq A hA h k w S next hh Jp z I
    have hxle : Real.exp (-x) * (1 + x) ≤ 1 := by
      have := Real.add_one_le_exp x
      calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hΘ : 0 ≤ Θ := prod_nonneg' A q h I
    have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
    calc ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
          Θ * E * phi A q I Jp z (h ++ [encodeStep y])
        = Θ * E * ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
            phi A q I Jp z (h ++ [encodeStep y]) := by rw [Finset.mul_sum]
      _ ≤ Θ * E * ((1 + x) * phi A q I Jp z h) :=
          mul_le_mul_of_nonneg_left h41 (mul_nonneg hΘ hE0)
      _ = Θ * (E * (1 + x)) * phi A q I Jp z h := by ring
      _ ≤ Θ * 1 * phi A q I Jp z h := by
          gcongr
          · exact phi_nonneg hr q A I Jp z h
          · rw [hE]; exact hxle
      _ = Θ * phi A q I Jp z h := by ring
  refine le_trans hmain ?_
  have hsplit : Jp = (Jp \ revealed A h) ∪ revealed A h :=
    (Finset.sdiff_union_of_subset hJJ).symm
  rw [hsplit]
  exact reveal_many hr q A h z _ _ fun i hi =>
    theta_ge_one A q h i (Finset.mem_sdiff.1 hi).2

/-! ### The history tree -/

lemma nodeAt_append : ∀ (p : List (Step (Fin n × Fin r))) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (l : List (Step (Fin n × Fin r))),
    A.nodeAt (p ++ l) = (A.nodeAt p).bind (fun N => N.nodeAt l)
  | [], A, l => by simp [ParallelHybridAlg.nodeAt]
  | u :: p, .halt a, l => by simp [ParallelHybridAlg.nodeAt]
  | u :: p, .round k w S next, l => by
      simp only [List.cons_append, ParallelHybridAlg.nodeAt]
      cases decodeStep k w u with
      | none => rfl
      | some y => exact nodeAt_append p (next y) l

lemma hist_node (A : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ h, h ∈ A.histories → ∃ N, A.nodeAt h = some N := by
  induction A with
  | halt a =>
    intro h hm
    simp only [ParallelHybridAlg.histories, Finset.mem_singleton] at hm
    subst hm; exact ⟨_, rfl⟩
  | round k w S next ih =>
    intro h hm
    simp only [ParallelHybridAlg.histories, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image] at hm
    rcases hm with rfl | ⟨y, l, hl, rfl⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨N, hN⟩ := ih y l hl
      refine ⟨N, ?_⟩
      simp only [ParallelHybridAlg.nodeAt, L41.decode_encode]
      exact hN

lemma encode_of_decode {k w : ℕ} (u : Step (Fin n × Fin r))
    (y : (Fin k → (Fin n × Fin r) × Bool) × Fin w) (hd : decodeStep k w u = some y) :
    u = encodeStep y := by
  unfold decodeStep at hd
  split at hd
  · rename_i hc
    obtain rfl := Option.some.inj hd
    obtain ⟨l, m⟩ := u
    simp only [encodeStep]
    refine Prod.ext ?_ rfl
    apply List.ext_get
    · simp [hc.1]
    · intro i h1 h2; simp
  · cases hd

lemma sum_biUnion_le {γ β : Type} [DecidableEq γ] [DecidableEq β] (s : Finset γ) (t : γ → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

lemma antichain (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (hA : A.SlotsAtMost q) (z : Fin n → Bool) (N : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ p : List (Step (Fin n × Fin r)), A.nodeAt p = some N →
    ∀ S : Finset (List (Step (Fin n × Fin r))), (∀ h ∈ S, h ∈ A.histories ∧ p <+: h) →
      (∀ h ∈ S, ∀ h' ∈ S, h <+: h' → h = h') →
      ∑ h ∈ S, potentialAt A q z h ≤ potentialAt A q z p := by
  classical
  have single : ∀ (p : List (Step (Fin n × Fin r))) (S : Finset (List (Step (Fin n × Fin r)))),
      S ⊆ {p} → ∑ h ∈ S, potentialAt A q z h ≤ potentialAt A q z p := by
    intro p S hS
    calc ∑ h ∈ S, potentialAt A q z h ≤ ∑ h ∈ ({p} : Finset _), potentialAt A q z h :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => pot_nonneg hr q A z _)
      _ = _ := Finset.sum_singleton _ _
  induction N with
  | halt a =>
    intro p hp S hS _
    apply single
    intro h hh
    obtain ⟨hmem, t, rfl⟩ := hS h hh
    cases t with
    | nil => simp
    | cons u l =>
      obtain ⟨M, hM⟩ := hist_node A _ hmem
      rw [nodeAt_append, hp] at hM
      simp [ParallelHybridAlg.nodeAt] at hM
  | round k w S0 next ih =>
    intro p hp S hS hanti
    by_cases hpS : p ∈ S
    · apply single
      intro h hh
      rw [Finset.mem_singleton]
      exact (hanti p hpS h hh (hS h hh).2).symm
    · set Sy : (Fin k → (Fin n × Fin r) × Bool) × Fin w → Finset (List (Step (Fin n × Fin r))) :=
        fun y => S.filter (fun h => p ++ [encodeStep y] <+: h) with hSy
      have hcover : S ⊆ Finset.univ.biUnion Sy := by
        intro h hh
        obtain ⟨hmem, t, ht⟩ := hS h hh
        subst ht
        cases t with
        | nil => rw [List.append_nil] at hh; exact absurd hh hpS
        | cons u l =>
          obtain ⟨M, hM⟩ := hist_node A _ hmem
          rw [nodeAt_append, hp] at hM
          simp only [Option.bind_some, ParallelHybridAlg.nodeAt] at hM
          cases hd : decodeStep k w u with
          | none => rw [hd] at hM; cases hM
          | some y =>
            rw [Finset.mem_biUnion]
            refine ⟨y, Finset.mem_univ _, ?_⟩
            rw [hSy, Finset.mem_filter]
            refine ⟨hh, ?_⟩
            rw [encode_of_decode u y hd]
            exact ⟨l, by simp⟩
      have hnode : ∀ y, A.nodeAt (p ++ [encodeStep y]) = some (next y) := by
        intro y
        rw [nodeAt_append, hp]
        simp [ParallelHybridAlg.nodeAt, L41.decode_encode]
      calc ∑ h ∈ S, potentialAt A q z h
          ≤ ∑ h ∈ Finset.univ.biUnion Sy, potentialAt A q z h :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => pot_nonneg hr q A z _)
        _ ≤ ∑ y, ∑ h ∈ Sy y, potentialAt A q z h :=
            sum_biUnion_le _ _ _ (fun _ => pot_nonneg hr q A z _)
        _ ≤ ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
              potentialAt A q z (p ++ [encodeStep y]) := by
            apply Finset.sum_le_sum
            intro y _
            apply ih y (p ++ [encodeStep y]) (hnode y) (Sy y)
            · intro h hh
              rw [hSy, Finset.mem_filter] at hh
              exact ⟨(hS h hh.1).1, hh.2⟩
            · intro h hh h' hh'
              rw [hSy, Finset.mem_filter] at hh hh'
              exact hanti h hh.1 h' hh'.1
        _ ≤ potentialAt A q z p := part1 hr q hq A hA z p k w S0 next hp

/-! ### (iii) -/

lemma rev_nil (hr : 1 ≤ r) (A : ParallelHybridAlg (Fin n × Fin r) α) : revealed A [] = ∅ := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  unfold revealed at hi
  rw [Finset.mem_filter] at hi
  have h0 : cumWeight A [] i = 0 := by simp [cumWeight]
  linarith [hi.2]

lemma part3 (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (z : Fin n → Bool) :
    potentialAt A q z [] = (1 + Real.exp (2 - 0.48 * (r : ℝ) / (q : ℝ))) ^ n - 1 := by
  classical
  unfold potentialAt weightedPotential
  rw [rev_nil hr A, Finset.compl_empty]
  set t := Real.exp (2 - 0.48 * (r : ℝ) / (q : ℝ)) with ht
  have hq' : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hterm : ∀ I : Finset (Fin n),
      (∏ i ∈ I, theta A q [] i) * phi A q I ∅ z [] = t ^ I.card := by
    intro I
    have hθ : ∀ i, theta A q [] i = Real.exp ((2 / (q : ℝ)) * ((r : ℝ) / 100 + q)) := by
      intro i
      unfold theta cumWeight
      simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero]
    have hφ : phi A q I ∅ z [] = Real.exp (-((r : ℝ) * I.card / (2 * (q : ℝ)))) := by
      unfold phi cubeAvg
      simp only [(lemma_3_2' hr q A I _ []).2.1]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (0 : ℝ) < ((Finset.univ.filter
          (fun z' : Fin n → Bool => ∀ i ∈ (∅ : Finset (Fin n)), z' i = z i)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨z, by simp⟩
      field_simp
    rw [Finset.prod_congr rfl (fun i _ => hθ i), Finset.prod_const, hφ, ← Real.exp_nat_mul,
      ← Real.exp_add, ht, ← Real.exp_nat_mul]
    congr 1
    field_simp
    norm_num
    ring
  rw [Finset.sum_congr rfl (fun I _ => hterm I)]
  have hall : ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ I.card = (1 + t) ^ n := by
    have := Finset.sum_pow_mul_eq_add_pow t 1 (Finset.univ : Finset (Fin n))
    simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at this
    rw [this, add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun I : Finset (Fin n) => I.Nonempty)] at hall
  have hnot : (Finset.univ : Finset (Fin n)).powerset.filter (fun I => ¬ I.Nonempty) = {∅} := by
    ext I; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.sum_singleton, Finset.card_empty, pow_zero] at hall
  linarith

end L42

theorem lemma_4_2' {n r : ℕ} {α : Type} (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q) (z : Fin n → Bool) :
    (∀ (h : List (Step (Fin n × Fin r))) (k w : ℕ) (S : ParallelSub (Fin n × Fin r) k w)
      (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α),
      A.nodeAt h = some (.round k w S next) →
      ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, potentialAt A q z (h ++ [encodeStep y]) ≤
        potentialAt A q z h) ∧
    (∀ S : Finset (List (Step (Fin n × Fin r))), S ⊆ A.histories →
      (∀ h ∈ S, ∀ h' ∈ S, h <+: h' → h = h') →
      ∑ h ∈ S, delta A q (revealed A h) z h ≤ potentialAt A q z []) ∧
    potentialAt A q z [] = (1 + Real.exp (2 - 0.48 * (r : ℝ) / (q : ℝ))) ^ n - 1 := by
  refine ⟨fun h k w S next hh => L42.part1 hr q hq A hA z h k w S next hh, ?_,
    L42.part3 hr q hq A z⟩
  intro S hS hanti
  calc ∑ h ∈ S, delta A q (revealed A h) z h ≤ ∑ h ∈ S, potentialAt A q z h :=
        Finset.sum_le_sum fun h _ => L42.delta_le hr q A z h
    _ ≤ potentialAt A q z [] :=
        L42.antichain hr q hq A hA z A [] (by cases A <;> rfl) S (fun h hh => ⟨hS hh, List.nil_prefix⟩) hanti

end HybridXorLift


set_option autoImplicit false

namespace HybridXorLift
namespace L51

variable {n r : ℕ} {α : Type}

lemma avg_close (hr : 1 ≤ r) (q : ℕ) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (h : List (Step (Fin n × Fin r))) (J J' : Finset (Fin n)) (hJJ : J ⊆ J')
    (z : Fin n → Bool) :
    |avgLikelihood A h J' z - avgLikelihood A h J z| ≤ delta A q J z h := by
  set a := avgLikelihood A h J z
  set D := delta A q J z h
  set W := Finset.univ.filter (fun w : Fin n → Bool => ∀ i ∈ J', w i = z i) with hWdef
  have hpt : ∀ w ∈ W, a - D ≤ likelihood A h w ∧ likelihood A h w ≤ a + D := by
    intro w hw
    simp only [hWdef, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h1 := abs_le.1 (lemma_3_3' hr q A h J z w (fun i hi => hw i (hJJ hi)))
    constructor <;> linarith [h1.1, h1.2]
  have hW : (0 : ℝ) < W.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨z, by simp [hWdef]⟩
  have hs1 : (W.card : ℝ) * (a - D) ≤ ∑ w ∈ W, likelihood A h w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => (hpt w hw).1
  have hs2 : ∑ w ∈ W, likelihood A h w ≤ (W.card : ℝ) * (a + D) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => (hpt w hw).2
  have e : avgLikelihood A h J' z = (∑ w ∈ W, likelihood A h w) / W.card := rfl
  rw [abs_le, e]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hW]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hW]; linarith

end L51

theorem lemma_5_1' {n r : ℕ} {α : Type} (hr : 1 ≤ r) (q : ℕ)
    (A : ParallelHybridAlg (Fin n × Fin r) α)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (z : Fin n → Bool)
    (l : List (Step (Fin n × Fin r))) :
    ((∀ t < l.length, 0 < avgLikelihood A (l.take t) (revealedNext A (l.take t)) z) →
      simProb A z l = avgLikelihood A l (revealed A l) z *
        ∏ t ∈ Finset.range l.length,
          avgLikelihood A (l.take t) (revealed A (l.take t)) z /
            avgLikelihood A (l.take t) (revealed A (l.take (t + 1))) z) ∧
    ((∀ t ≤ l.length, IsGood A q η z (l.take t)) →
      (∀ t < l.length, 0 < avgLikelihood A (l.take t) (revealedNext A (l.take t)) z) ∧
      (0 < likelihood A l z → ((1 + η) ^ (n + 1))⁻¹ * likelihood A l z ≤ simProb A z l)) := by
  classical
  set m := l.length with hm
  set a : ℕ → ℝ := fun t => avgLikelihood A (l.take t) (revealed A (l.take t)) z with ha
  set b : ℕ → ℝ := fun t => avgLikelihood A (l.take t) (revealed A (l.take (t + 1))) z with hb
  have htake : ∀ t, ∀ ht : t < m, l.take (t + 1) = l.take t ++ [l[t]'(hm ▸ ht)] := by
    intro t ht
    rw [List.take_add_one, List.getElem?_eq_getElem ht]
    rfl
  have hJ : ∀ t < m, revealedNext A (l.take t) = revealed A (l.take (t + 1)) := by
    intro t ht
    rw [htake t ht, L42.rev_snoc]
    rfl
  have hsim : simProb A z l = ∏ t ∈ Finset.range m, a (t + 1) / b t := by
    unfold simProb
    apply Finset.prod_congr rfl
    intro t ht
    rw [hJ t (Finset.mem_range.1 ht)]
  have hm_take : l.take m = l := List.take_length
  have ha0 : a 0 = 1 := by
    show avgLikelihood A (l.take 0) (revealed A (l.take 0)) z = 1
    rw [List.take_zero, L42.rev_nil hr]
    unfold avgLikelihood cubeAvg
    have hl1 : ∀ w : Fin n → Bool, likelihood A [] w = 1 := by
      intro w
      unfold likelihood fibreAvg pathProb
      simp only [L32.ampl_nil, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      obtain ⟨x, hx⟩ := L32.exists_fibre hr w
      have : (0 : ℝ) < (Finset.univ.filter
          (fun x : Fin n × Fin r → Bool => outer x = w)).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨x, by simp [hx]⟩
      exact div_self this.ne'
    simp only [hl1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (0 : ℝ) < (Finset.univ.filter
        (fun w : Fin n → Bool => ∀ i ∈ (∅ : Finset (Fin n)), w i = z i)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨z, by simp⟩
    exact div_self this.ne'
  have ham : a m = avgLikelihood A l (revealed A l) z := by
    show avgLikelihood A (l.take m) (revealed A (l.take m)) z = _
    rw [hm_take]
  have h52 : simProb A z l = a m * ∏ t ∈ Finset.range m, a t / b t := by
    rw [hsim, Finset.prod_div_distrib, Finset.prod_div_distrib]
    have : ∏ t ∈ Finset.range m, a (t + 1) = a m * ∏ t ∈ Finset.range m, a t := by
      have h1 := Finset.prod_range_succ' a m
      have h2 := Finset.prod_range_succ a m
      rw [ha0, mul_one] at h1
      rw [← h1, h2, mul_comm]
    rw [this, mul_div_assoc]
  refine ⟨fun _ => by rw [h52, ham], fun hgood => ?_⟩
  have hDnn : ∀ t, 0 ≤ delta A q (revealed A (l.take t)) z (l.take t) := fun t =>
    Finset.sum_nonneg fun I _ => L42.phi_nonneg hr q A _ _ z _
  have hgood' : ∀ t ≤ m, delta A q (revealed A (l.take t)) z (l.take t) < η * a t :=
    fun t ht => hgood t ht
  have hapos : ∀ t ≤ m, 0 < a t := by
    intro t ht
    have h1 := hgood' t ht
    have h2 := hDnn t
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hmono : ∀ t < m, revealed A (l.take t) ⊆ revealed A (l.take (t + 1)) := by
    intro t ht i hi
    rw [htake t ht, L42.rev_snoc]
    simp only [revealed, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith [L42.qW_nonneg A (l.take t) i]
  have hclose : ∀ t < m, |b t - a t| ≤ delta A q (revealed A (l.take t)) z (l.take t) :=
    fun t ht => L51.avg_close hr q A _ _ _ (hmono t ht) z
  have hbpos : ∀ t < m, 0 < b t := by
    intro t ht
    have h1 := (abs_le.1 (hclose t ht)).1
    have h2 := hgood' t ht.le
    have h3 := mul_pos (sub_pos.2 hη1) (hapos t ht.le)
    linarith
  refine ⟨fun t ht => by rw [hJ t ht]; exact hbpos t ht, fun _ => ?_⟩
  have hratio : ∀ t < m, (if revealed A (l.take (t + 1)) = revealed A (l.take t) then (1 : ℝ)
      else (1 + η)⁻¹) ≤ a t / b t := by
    intro t ht
    split_ifs with he
    · have : b t = a t := by
        show avgLikelihood A (l.take t) (revealed A (l.take (t + 1))) z =
          avgLikelihood A (l.take t) (revealed A (l.take t)) z
        rw [he]
      rw [this, div_self (hapos t ht.le).ne']
    · rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (hbpos t ht)]
      have h1 := (abs_le.1 (hclose t ht)).2
      have h2 := hgood' t ht.le
      nlinarith
  have hcount : ∀ k ≤ m, ((Finset.range k).filter
      (fun t => ¬ revealed A (l.take (t + 1)) = revealed A (l.take t))).card ≤
        (revealed A (l.take k)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.range_add_one, Finset.filter_insert]
      have hsub := hmono k (by omega)
      have ih' := ih (by omega)
      by_cases hne : revealed A (l.take (k + 1)) = revealed A (l.take k)
      · rw [if_neg (not_not.2 hne)]
        have := Finset.card_le_card hsub
        omega
      · rw [if_pos hne, Finset.card_insert_of_notMem (by simp)]
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => hne e.symm⟩)
        omega
  have hcn : ((Finset.range m).filter
      (fun t => ¬ revealed A (l.take (t + 1)) = revealed A (l.take t))).card ≤ n := by
    have := hcount m le_rfl
    have h2 := Finset.card_le_univ (revealed A (l.take m))
    simp only [Fintype.card_fin] at h2
    omega
  have hprod : ((1 + η)⁻¹) ^ n ≤ ∏ t ∈ Finset.range m, a t / b t := by
    calc ((1 + η)⁻¹) ^ n ≤ ((1 + η)⁻¹) ^ ((Finset.range m).filter
          (fun t => ¬ revealed A (l.take (t + 1)) = revealed A (l.take t))).card :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hcn
      _ = ∏ t ∈ Finset.range m, (if revealed A (l.take (t + 1)) = revealed A (l.take t)
            then (1 : ℝ) else (1 + η)⁻¹) := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      _ ≤ ∏ t ∈ Finset.range m, a t / b t :=
          Finset.prod_le_prod (fun t _ => by split_ifs <;> positivity)
            (fun t ht => hratio t (Finset.mem_range.1 ht))
  have hL := (abs_le.1 (lemma_3_3' hr q A l (revealed A l) z z (fun _ _ => rfl))).2
  have hgm := hgood' m le_rfl
  rw [hm_take] at hgm
  rw [← ham] at hL
  have ham0 := hapos m le_rfl
  rw [h52]
  calc ((1 + η) ^ (n + 1))⁻¹ * likelihood A l z ≤ ((1 + η) ^ (n + 1))⁻¹ * ((1 + η) * a m) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((1 + η)⁻¹) ^ n * a m := by
        rw [pow_succ, mul_inv, inv_pow]
        field_simp
    _ ≤ a m * ∏ t ∈ Finset.range m, a t / b t := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hprod ham0.le

end HybridXorLift


set_option autoImplicit false

namespace HybridXorLift
namespace L52

variable {n r : ℕ} {α : Type}

lemma osg_sq {ι : Type} {k : ℕ} (a : Fin k → ι × Bool) (x : ι → Bool) :
    L41.osg a x * L41.osg a x = 1 := by
  unfold L41.osg
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro l _
  split_ifs <;> norm_num

lemma out_mass {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w) (x : Fin n × Fin r → Bool) :
    ∑ y, ‖inner ℂ (QAlgorithms.ket y) (S.finalState x)‖ ^ 2 = 1 := by
  simp only [L41.inner_ket]
  have h := L41.outcome_parseval S x x
  have h2 : ∀ p : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
      ‖S.start p‖ ^ 2 * L41.osg p.1 x * L41.osg p.1 x = ‖S.start p‖ ^ 2 := by
    intro p; rw [mul_assoc, osg_sq, mul_one]
  simp only [h2] at h
  rw [← Complex.ofReal_sum, L41.start_sum] at h
  apply Complex.ofReal_injective
  push_cast
  calc ∑ y, ((‖S.finalState x y‖ : ℂ)) ^ 2
      = ∑ y, (starRingEnd ℂ) (S.finalState x y) * S.finalState x y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Complex.conj_mul']
    _ = 1 := by rw [h]; simp

lemma term_mass (x : Fin n × Fin r → Bool) (N : ParallelHybridAlg (Fin n × Fin r) α) :
    ∑ l ∈ N.terminals, ‖N.ampl x l‖ ^ 2 = 1 := by
  induction N with
  | halt a => simp [ParallelHybridAlg.terminals, ParallelHybridAlg.ampl]
  | round k w S next ih =>
    rw [ParallelHybridAlg.terminals, Finset.sum_biUnion]
    · calc ∑ y, ∑ l ∈ (next y).terminals.image (List.cons (encodeStep y)),
            ‖(ParallelHybridAlg.round k w S next).ampl x l‖ ^ 2
          = ∑ y, ‖inner ℂ (QAlgorithms.ket y) (S.finalState x)‖ ^ 2 *
              ∑ l ∈ (next y).terminals, ‖(next y).ampl x l‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.sum_image (fun a _ b _ e => List.cons_injective e), Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l _
            simp only [ParallelHybridAlg.ampl, L41.decode_encode, norm_mul, mul_pow]
        _ = 1 := by simp only [ih, mul_one]; exact out_mass S x
    · intro y _ y' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨b, _, he⟩ := Finset.mem_image.1 h2
      have he' := (List.cons.inj he).1
      apply hne
      have := congrArg (decodeStep k w) he'
      rw [L41.decode_encode, L41.decode_encode] at this
      exact (Option.some.inj this).symm

lemma ampl_append_gen (x : Fin n × Fin r → Bool) : ∀ (h : List (Step (Fin n × Fin r)))
    (A N : ParallelHybridAlg (Fin n × Fin r) α) (l : List (Step (Fin n × Fin r))),
    A.nodeAt h = some N → A.ampl x (h ++ l) = A.ampl x h * N.ampl x l
  | [], A, N, l, hN => by
      simp only [ParallelHybridAlg.nodeAt, Option.some.injEq] at hN
      subst hN; simp [L32.ampl_nil]
  | u :: h, .halt a, N, l, hN => by simp [ParallelHybridAlg.nodeAt] at hN
  | u :: h, .round k w S next, N, l, hN => by
      simp only [ParallelHybridAlg.nodeAt] at hN
      simp only [List.cons_append, ParallelHybridAlg.ampl]
      cases hd : decodeStep k w u with
      | none => rw [hd] at hN; cases hN
      | some y =>
        rw [hd] at hN
        dsimp only
        rw [ampl_append_gen x h (next y) N l hN, mul_assoc]

lemma term_ext : ∀ (h : List (Step (Fin n × Fin r)))
    (A N : ParallelHybridAlg (Fin n × Fin r) α) (l : List (Step (Fin n × Fin r))),
    A.nodeAt h = some N → h ++ l ∈ A.terminals → l ∈ N.terminals
  | [], A, N, l, hN, hl => by
      simp only [ParallelHybridAlg.nodeAt, Option.some.injEq] at hN
      subst hN; simpa using hl
  | u :: h, .halt a, N, l, hN, _ => by simp [ParallelHybridAlg.nodeAt] at hN
  | u :: h, .round k w S next, N, l, hN, hl => by
      simp only [ParallelHybridAlg.nodeAt] at hN
      simp only [List.cons_append, ParallelHybridAlg.terminals, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image] at hl
      obtain ⟨y, l', hl', he⟩ := hl
      obtain ⟨h1, h2⟩ := List.cons.inj he
      subst h1; subst h2
      rw [L41.decode_encode] at hN
      exact term_ext h (next y) N l hN hl'

lemma take_hist (A : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ l ∈ A.terminals, ∀ t : ℕ, l.take t ∈ A.histories := by
  induction A with
  | halt a =>
    intro l hl t
    simp only [ParallelHybridAlg.terminals, Finset.mem_singleton] at hl
    subst hl; simp [ParallelHybridAlg.histories]
  | round k w S next ih =>
    intro l hl t
    simp only [ParallelHybridAlg.terminals, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hl
    obtain ⟨y, l', hl', rfl⟩ := hl
    cases t with
    | zero => simp [ParallelHybridAlg.histories]
    | succ t =>
      simp only [List.take_succ_cons, ParallelHybridAlg.histories, Finset.mem_insert,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      right
      exact ⟨y, l'.take t, ih y l' hl' t, rfl⟩

lemma lik_nonneg (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (z : Fin n → Bool) : 0 ≤ likelihood A h z := by
  unfold likelihood fibreAvg pathProb
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma ext_lik (A N : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (hN : A.nodeAt h = some N) (z : Fin n → Bool) :
    ∑ L ∈ A.terminals.filter (fun L => h <+: L), likelihood A L z ≤ likelihood A h z := by
  classical
  have hx : ∀ x : Fin n × Fin r → Bool,
      ∑ L ∈ A.terminals.filter (fun L => h <+: L), ‖A.ampl x L‖ ^ 2 ≤ ‖A.ampl x h‖ ^ 2 := by
    intro x
    have hsub : A.terminals.filter (fun L => h <+: L) ⊆ N.terminals.image (fun l => h ++ l) := by
      intro L hL
      rw [Finset.mem_filter] at hL
      obtain ⟨hm, l, rfl⟩ := hL
      exact Finset.mem_image.2 ⟨l, term_ext h A N l hN hm, rfl⟩
    calc _ ≤ ∑ L ∈ N.terminals.image (fun l => h ++ l), ‖A.ampl x L‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ l ∈ N.terminals, ‖A.ampl x (h ++ l)‖ ^ 2 :=
          Finset.sum_image (fun a _ b _ e => List.append_cancel_left e)
      _ = ‖A.ampl x h‖ ^ 2 * ∑ l ∈ N.terminals, ‖N.ampl x l‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [ampl_append_gen x h A N l hN, norm_mul, mul_pow]
      _ = _ := by rw [term_mass, mul_one]
  unfold likelihood fibreAvg pathProb
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x _ => hx x

/-- bad terminal mass ≤ (1 + 1/η) F_z(∅) -/
lemma bad_sum (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (hA : A.SlotsAtMost q) (z : Fin n → Bool) (η : ℝ) (hη : 0 < η)
    (T : Finset (List (Step (Fin n × Fin r)))) (hT : T ⊆ A.terminals)
    (hbad : ∀ l ∈ T, ∃ t, t ≤ l.length ∧ ¬ IsGood A q η z (l.take t)) :
    ∑ l ∈ T, likelihood A l z ≤ (1 + 1 / η) * potentialAt A q z [] := by
  classical
  let f : List (Step (Fin n × Fin r)) → List (Step (Fin n × Fin r)) := fun l =>
    if hl : ∃ t, t ≤ l.length ∧ ¬ IsGood A q η z (l.take t) then l.take (Nat.find hl) else l
  have hf : ∀ l ∈ T, ∃ k ≤ l.length, f l = l.take k ∧ ¬ IsGood A q η z (l.take k) ∧
      ∀ t ≤ l.length, ¬ IsGood A q η z (l.take t) → k ≤ t := by
    intro l hl
    have hex := hbad l hl
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, by simp only [f, dif_pos hex],
      (Nat.find_spec hex).2, fun t ht hb => Nat.find_min' hex ⟨ht, hb⟩⟩
  have hfpre : ∀ l ∈ T, f l <+: l := by
    intro l hl
    obtain ⟨k, _, he, _⟩ := hf l hl
    rw [he]; exact List.take_prefix _ _
  have hfbad : ∀ l ∈ T, ¬ IsGood A q η z (f l) := by
    intro l hl
    obtain ⟨k, _, he, hb, _⟩ := hf l hl
    rw [he]; exact hb
  set S := T.image f with hS
  have hShist : S ⊆ A.histories := by
    intro h hh
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨k, _, he, _⟩ := hf l hl
    rw [he]; exact take_hist A l (hT hl) k
  have hanti : ∀ h ∈ S, ∀ h' ∈ S, h <+: h' → h = h' := by
    intro h hh h' hh' hpre
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hh'
    have hpre' : f l <+: l' := hpre.trans (hfpre l' hl')
    have hlen : (f l).length ≤ l'.length := hpre'.length_le
    have heq : f l = l'.take (f l).length := List.prefix_iff_eq_take.1 hpre'
    have hb' : ¬ IsGood A q η z (l'.take (f l).length) := heq ▸ hfbad l hl
    obtain ⟨k', hk', he', _, hmin⟩ := hf l' hl'
    have h1 := hmin _ hlen hb'
    have h2 : (f l').length ≤ (f l).length := by
      rw [he', List.length_take]; omega
    exact hpre.eq_of_length (le_antisymm hpre.length_le h2)
  have h42 := (lemma_4_2' hr q hq A hA z).2.1 S hShist hanti
  have hper : ∀ h ∈ S, likelihood A h z ≤ (1 + 1 / η) * delta A q (revealed A h) z h := by
    intro h hh
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hh
    have hb := hfbad l hl
    unfold IsGood at hb
    rw [not_lt] at hb
    have h33 := (abs_le.1 (lemma_3_3' hr q A (f l) (revealed A (f l)) z z (fun _ _ => rfl))).2
    have ha : avgLikelihood A (f l) (revealed A (f l)) z ≤ delta A q (revealed A (f l)) z (f l) / η := by
      rw [le_div_iff₀ hη]; linarith
    have : (1 + 1 / η) * delta A q (revealed A (f l)) z (f l) =
        delta A q (revealed A (f l)) z (f l) + delta A q (revealed A (f l)) z (f l) / η := by
      ring
    linarith
  calc ∑ l ∈ T, likelihood A l z
      = ∑ h ∈ S, ∑ l ∈ T.filter (fun l => f l = h), likelihood A l z :=
        (Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_image_of_mem f hl)
          (fun l => likelihood A l z)).symm
    _ ≤ ∑ h ∈ S, likelihood A h z := by
        apply Finset.sum_le_sum
        intro h hh
        obtain ⟨N, hN⟩ := L42.hist_node A h (hShist hh)
        refine le_trans ?_ (ext_lik A N h hN z)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          rw [Finset.mem_filter] at hl ⊢
          refine ⟨hT hl.1, ?_⟩
          rw [← hl.2]; exact hfpre l hl.1
        · intro l _ _; exact lik_nonneg A l z
    _ ≤ ∑ h ∈ S, (1 + 1 / η) * delta A q (revealed A h) z h := Finset.sum_le_sum hper
    _ = (1 + 1 / η) * ∑ h ∈ S, delta A q (revealed A h) z h := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + 1 / η) * potentialAt A q z [] :=
        mul_le_mul_of_nonneg_left h42 (by positivity)

lemma t_bound (n r q : ℕ) (hq : 1 ≤ q) (hrq : 100 * (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ r) :
    Real.exp (2 - 0.48 * (r : ℝ) / (q : ℝ)) ≤ Real.exp 2 / ((n : ℝ) + 2) ^ 48 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog : 48 * Real.log ((n : ℝ) + 2) ≤ 0.48 * (r : ℝ) / q := by
    rw [le_div_iff₀ hq']; nlinarith
  have he : Real.exp (48 * Real.log ((n : ℝ) + 2)) = ((n : ℝ) + 2) ^ 48 := by
    rw [show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hm]
  calc Real.exp (2 - 0.48 * (r : ℝ) / q) ≤ Real.exp (2 - 48 * Real.log ((n : ℝ) + 2)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 2 / ((n : ℝ) + 2) ^ 48 := by rw [Real.exp_sub, he]

lemma numeric (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.exp 2 / ((n : ℝ) + 2) ^ 48) :
    (1 + 1000 * ((n : ℝ) + 1)) * ((1 + t) ^ n - 1) < 1 / 1000 := by
  set m : ℝ := (n : ℝ) + 2 with hmdef
  have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm3 : 2 ≤ m := by linarith
  have hmpos : 0 < m := by linarith
  have he2 : Real.exp 2 < 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hm46 : (2 : ℝ) ^ 46 ≤ m ^ 46 := pow_le_pow_left₀ (by norm_num) hm3 46
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := (n : ℝ) * t with hxdef
  have hx0 : 0 ≤ x := mul_nonneg hn0 ht0
  have hm48pos : 0 < m ^ 48 := by positivity
  have htm : t * m ^ 48 ≤ Real.exp 2 := by rwa [le_div_iff₀ hm48pos] at ht
  have hxle : x * m ^ 48 ≤ 8 * m := by
    calc x * m ^ 48 = n * (t * m ^ 48) := by ring
      _ ≤ n * Real.exp 2 := mul_le_mul_of_nonneg_left htm hn0
      _ ≤ 8 * m := by nlinarith
  have hpow : (1 + t) ^ n ≤ Real.exp x := by
    calc (1 + t) ^ n ≤ (Real.exp t) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
      _ = Real.exp x := by rw [hxdef, Real.exp_nat_mul]
  have hbig : 16016000 * m ^ 2 < m ^ 48 := by
    have hm2 : 0 < m ^ 2 := by positivity
    have : m ^ 48 = m ^ 2 * m ^ 46 := by ring
    rw [this]
    have h3 : (16016000 : ℝ) < 2 ^ 46 := by norm_num
    nlinarith
  have hx1 : x ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have h1 : 1 * m ^ 48 < x * m ^ 48 := mul_lt_mul_of_pos_right hc hm48pos
    have h3 : 2 * m ≤ m ^ 2 := by nlinarith
    linarith
  have hexp : Real.exp x - 1 ≤ 2 * x := by
    have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_of_nonneg hx0] at h
    linarith [(abs_le.1 h).2]
  have h1 : 2002000 * m * x * m ^ 48 ≤ 16016000 * m ^ 2 := by
    have := mul_le_mul_of_nonneg_left hxle (by positivity : (0 : ℝ) ≤ 2002000 * m)
    calc 2002000 * m * x * m ^ 48 = 2002000 * m * (x * m ^ 48) := by ring
      _ ≤ 2002000 * m * (8 * m) := this
      _ = 16016000 * m ^ 2 := by ring
  have h2 : 2002000 * m * x < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have : 1 * m ^ 48 ≤ 2002000 * m * x * m ^ 48 := mul_le_mul_of_nonneg_right hc hm48pos.le
    linarith
  have hc : 0 < 1 + 1000 * ((n : ℝ) + 1) := by positivity
  calc (1 + 1000 * ((n : ℝ) + 1)) * ((1 + t) ^ n - 1)
      ≤ (1 + 1000 * ((n : ℝ) + 1)) * (2 * x) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ ≤ (1001 * m) * (2 * x) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2002000 * m * x) / 1000 := by ring
    _ < 1 / 1000 := by linarith

end L52

theorem lemma_5_2' {n r : ℕ} {α : Type} (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q)
    (hrq : 100 * (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ r) (z : Fin n → Bool) :
    badProb A q z < 1 / 1000 := by
  classical
  unfold badProb
  have hη : (0 : ℝ) < 1 / (1000 * ((n : ℝ) + 1)) := by positivity
  refine lt_of_le_of_lt (L52.bad_sum hr q hq A hA z _ hη _ (Finset.filter_subset _ _) ?_) ?_
  · intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨t, ht, hb⟩ := hl.2
    exact ⟨t, ht, hb⟩
  · rw [(lemma_4_2' hr q hq A hA z).2.2, one_div_one_div]
    exact L52.numeric n _ (Real.exp_pos _).le (L52.t_bound n r q hq hrq)

end HybridXorLift


namespace HybridXorLift
namespace E49

variable {n r : ℕ} {α : Type}

lemma start_norm {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w) :
    ∑ a : Fin k → (Fin n × Fin r) × Bool, ∑ v : Fin w, ‖S.start (a, v)‖ ^ 2 = 1 := by
  have h := S.start_unit
  have h2 : ‖S.start‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h2
  exact h2

lemma sum_queryWeight {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w) :
    ∑ i : Fin n, S.queryWeight i ≤ k := by
  unfold ParallelSub.queryWeight
  rw [Finset.sum_comm]
  have key : ∀ a : Fin k → (Fin n × Fin r) × Bool,
      ∑ i : Fin n, (∑ v : Fin w, ‖S.start (a, v)‖ ^ 2) *
        ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℝ) ≤
      (∑ v : Fin w, ‖S.start (a, v)‖ ^ 2) * k := by
    intro a
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun v _ => sq_nonneg _)
    have hc : ∑ i : Fin n, (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card =
        (Finset.univ.filter fun l => (a l).2 = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun l => (a l).1.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1; ext l; simp
    have hle : (Finset.univ.filter fun l => (a l).2 = true).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp
    calc ∑ i : Fin n, ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℝ)
        = ((∑ i : Fin n, (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ k := by rw [hc]; exact_mod_cast hle
  calc _ ≤ ∑ a : Fin k → (Fin n × Fin r) × Bool, (∑ v : Fin w, ‖S.start (a, v)‖ ^ 2) * k :=
        Finset.sum_le_sum fun a _ => key a
    _ = k := by rw [← Finset.sum_mul, start_norm, one_mul]

/-- total query weight along a list -/
noncomputable def F (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r))) : ℝ :=
  ∑ t ∈ Finset.range h.length, ∑ i : Fin n, queryWeightAt A (h.take t) i

lemma qW_nil_round {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (i : Fin n) : queryWeightAt (.round k w S next) [] i = S.queryWeight i := by
  unfold queryWeightAt; rfl

lemma qW_nil_halt (a : α) (i : Fin n) :
    queryWeightAt (.halt a : ParallelHybridAlg (Fin n × Fin r) α) [] i = 0 := by
  unfold queryWeightAt; rfl

lemma qW_cons_halt (a : α) (u : Step (Fin n × Fin r)) (l : List (Step (Fin n × Fin r)))
    (i : Fin n) : queryWeightAt (.halt a : ParallelHybridAlg (Fin n × Fin r) α) (u :: l) i = 0 := by
  unfold queryWeightAt; rfl

lemma qW_cons_round {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (u : Step (Fin n × Fin r)) (l : List (Step (Fin n × Fin r))) (i : Fin n) :
    queryWeightAt (.round k w S next) (u :: l) i =
      match decodeStep k w u with
      | some y => queryWeightAt (next y) l i
      | none => 0 := by
  unfold queryWeightAt
  simp only [ParallelHybridAlg.nodeAt]
  cases decodeStep k w u with
  | none => rfl
  | some y => rfl

lemma F_cons (A : ParallelHybridAlg (Fin n × Fin r) α) (u : Step (Fin n × Fin r))
    (l : List (Step (Fin n × Fin r))) :
    F A (u :: l) = ∑ i : Fin n, queryWeightAt A [] i +
      ∑ t ∈ Finset.range l.length, ∑ i : Fin n, queryWeightAt A (u :: l.take t) i := by
  unfold F
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  rfl

lemma F_le (A : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ h : List (Step (Fin n × Fin r)), F A h ≤ A.cost := by
  induction A with
  | halt a =>
    intro h
    cases h with
    | nil => simp [F]
    | cons u l =>
      rw [F_cons]
      simp [qW_nil_halt, qW_cons_halt, ParallelHybridAlg.cost]
  | round k w S next ih =>
    intro h
    cases h with
    | nil => unfold F; simp
    | cons u l =>
      rw [F_cons]
      simp only [qW_nil_round, qW_cons_round]
      have h0 := sum_queryWeight S
      have hrest : ∑ t ∈ Finset.range l.length, ∑ i : Fin n,
          (match decodeStep k w u with
            | some y => queryWeightAt (next y) (l.take t) i
            | none => 0) ≤
          ((Finset.univ.sup fun y => (next y).cost : ℕ) : ℝ) := by
        cases hd : decodeStep k w u with
        | none => simp
        | some y =>
          simp only
          calc _ = F (next y) l := rfl
            _ ≤ (next y).cost := ih y l
            _ ≤ _ := by exact_mod_cast Finset.le_sup (f := fun y => (next y).cost) (Finset.mem_univ y)
      simp only [ParallelHybridAlg.cost]
      push_cast
      linarith

end E49

theorem eq_4_9' {n r : ℕ} {α : Type} (hr : 1 ≤ r)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r))) :
    (revealed A h).card ≤ 100 * A.cost / r := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hsum : ∑ i : Fin n, cumWeight A h i ≤ A.cost := by
    unfold cumWeight
    rw [Finset.sum_comm]
    exact E49.F_le A h
  have hnn : ∀ i, 0 ≤ cumWeight A h i := by
    intro i
    unfold cumWeight
    apply Finset.sum_nonneg
    intro t _
    unfold queryWeightAt
    split
    · unfold ParallelSub.queryWeight
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hrev : ((revealed A h).card : ℝ) * ((r : ℝ) / 100) ≤ ∑ i : Fin n, cumWeight A h i := by
    calc ((revealed A h).card : ℝ) * ((r : ℝ) / 100) = ∑ i ∈ revealed A h, (r : ℝ) / 100 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ revealed A h, cumWeight A h i := by
          apply Finset.sum_le_sum
          intro i hi
          unfold revealed at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
      _ ≤ ∑ i : Fin n, cumWeight A h i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
  have : ((revealed A h).card : ℝ) * r ≤ 100 * A.cost := by nlinarith
  exact_mod_cast this

end HybridXorLift



set_option autoImplicit false

namespace HybridXorLift
namespace L53

open QAlgorithms

variable {n r : ℕ} {α : Type}

section QT
variable {O : Type}

/-- query the positions of `Q` one by one, then continue with the knowledge updated -/
noncomputable def qt (cont : (Fin n → Bool) → PMF (DecisionTree (Fin n) Bool O)) :
    List (Fin n) → (Fin n → Bool) → PMF (DecisionTree (Fin n) Bool O)
  | [], ξ => cont ξ
  | i :: Q, ξ => (qt cont Q (Function.update ξ i false)).bind fun t0 =>
      (qt cont Q (Function.update ξ i true)).bind fun t1 =>
        PMF.pure (.node i fun b => if b then t1 else t0)

def upd (ξ : Fin n → Bool) (Q : List (Fin n)) (z : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ Q then z j else ξ j

lemma qt_law (cont : (Fin n → Bool) → PMF (DecisionTree (Fin n) Bool O)) (z : Fin n → Bool) :
    ∀ (Q : List (Fin n)) (ξ : Fin n → Bool),
      (qt cont Q ξ).map (fun t => t.eval z) = (cont (upd ξ Q z)).map (fun t => t.eval z)
  | [], ξ => by
      have : upd ξ [] z = ξ := by funext j; simp [upd]
      rw [this]; rfl
  | i :: Q, ξ => by
      simp only [qt, PMF.map_bind, PMF.pure_map]
      have e : ∀ t0 t1 : DecisionTree (Fin n) Bool O,
          (DecisionTree.node i (fun b => if b then t1 else t0)).eval z =
            if z i then t1.eval z else t0.eval z := by
        intro t0 t1
        simp only [DecisionTree.eval]
        cases z i <;> rfl
      simp only [e]
      have hupd : ∀ b : Bool, z i = b →
          upd (Function.update ξ i b) Q z = upd ξ (i :: Q) z := by
        intro b hb
        funext j
        simp only [upd, List.mem_cons]
        by_cases hj : j = i
        · subst hj; simp [hb]
        · simp [hj]
      cases hz : z i with
      | true =>
        simp only [if_true]
        rw [PMF.bind_const]
        rw [← hupd true hz, ← qt_law cont z Q (Function.update ξ i true)]
        rfl
      | false =>
        simp only [Bool.false_eq_true, if_false, PMF.bind_const]
        rw [← hupd false hz, ← qt_law cont z Q (Function.update ξ i false)]
        rfl

lemma qt_queries (cont : (Fin n → Bool) → PMF (DecisionTree (Fin n) Bool O)) (c B : ℕ)
    (hc : ∀ ξ', ∀ t ∈ (cont ξ').support, ∀ x, t.queries x + c ≤ B) :
    ∀ (Q : List (Fin n)) (ξ : Fin n → Bool), ∀ t ∈ (qt cont Q ξ).support, ∀ x,
      t.queries x + c ≤ B + Q.length
  | [], ξ => by
      intro t ht x
      simp only [qt] at ht
      simpa using hc ξ t ht x
  | i :: Q, ξ => by
      intro t ht x
      simp only [qt, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at ht
      obtain ⟨t0, h0, t1, h1, rfl⟩ := ht
      have a0 := qt_queries cont c B hc Q _ t0 h0 x
      have a1 := qt_queries cont c B hc Q _ t1 h1 x
      simp only [DecisionTree.queries, List.length_cons]
      cases x i <;> simp <;> omega

lemma qt_out (cont : (Fin n → Bool) → PMF (DecisionTree (Fin n) Bool O)) (P : O → Prop)
    (hc : ∀ ξ', ∀ t ∈ (cont ξ').support, ∀ x, P (t.eval x)) :
    ∀ (Q : List (Fin n)) (ξ : Fin n → Bool), ∀ t ∈ (qt cont Q ξ).support, ∀ x, P (t.eval x)
  | [], ξ => by
      intro t ht x
      simp only [qt] at ht
      exact hc ξ t ht x
  | i :: Q, ξ => by
      intro t ht x
      simp only [qt, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at ht
      obtain ⟨t0, h0, t1, h1, rfl⟩ := ht
      simp only [DecisionTree.eval]
      cases x i
      · exact qt_out cont P hc Q _ t0 h0 x
      · exact qt_out cont P hc Q _ t1 h1 x

end QT

/-- normalized PMF from nonnegative weights -/
noncomputable def npmf {Y : Type} [Fintype Y] (c : Y → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hs : 0 < ∑ y, c y) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (c y / ∑ y, c y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => div_nonneg (hc y) hs.le), ← Finset.sum_div,
      div_self hs.ne', ENNReal.ofReal_one])

lemma npmf_toReal {Y : Type} [Fintype Y] (c : Y → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hs : 0 < ∑ y, c y) (y : Y) : (npmf c hc hs y).toReal = c y / ∑ y, c y := by
  simp only [npmf, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hc y) hs.le)

lemma avg_nonneg (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (J : Finset (Fin n)) (ξ : Fin n → Bool) : 0 ≤ avgLikelihood A h J ξ := by
  unfold avgLikelihood cubeAvg
  exact div_nonneg (Finset.sum_nonneg fun w _ => L52.lik_nonneg A h w) (Nat.cast_nonneg _)

noncomputable def newQ (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r))) :
    List (Fin n) := (revealedNext A h \ revealed A h).toList

/-- the simulator (Algorithm 1) as a randomized decision tree, started at the subtree `N`
sitting at history `h`, with knowledge `ξ` of the outer string -/
noncomputable def sim (A : ParallelHybridAlg (Fin n × Fin r) α) :
    ParallelHybridAlg (Fin n × Fin r) α → List (Step (Fin n × Fin r)) → (Fin n → Bool) →
      PMF (DecisionTree (Fin n) Bool (Option {l // l ∈ A.terminals}))
  | .halt _, h, _ => PMF.pure (.leaf (if hh : h ∈ A.terminals then some ⟨h, hh⟩ else none))
  | .round k w _ next, h, ξ =>
      qt (fun ξ' =>
        if hs : 0 < ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
            avgLikelihood A (h ++ [encodeStep y]) (revealedNext A h) ξ' then
          (npmf (fun y => avgLikelihood A (h ++ [encodeStep y]) (revealedNext A h) ξ')
            (fun y => avg_nonneg A _ _ _) hs).bind fun y => sim A (next y) (h ++ [encodeStep y]) ξ'
        else PMF.pure (.leaf none)) (newQ A h) ξ

lemma revNext_eq (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (u : Step (Fin n × Fin r)) : revealed A (h ++ [u]) = revealedNext A h := by
  rw [L42.rev_snoc]; rfl

lemma rev_sub (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r))) :
    revealed A h ⊆ revealedNext A h := by
  intro i hi
  simp only [revealed, revealedNext, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  linarith [L42.qW_nonneg A h i]

lemma node_child (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    {k w : ℕ} {S : ParallelSub (Fin n × Fin r) k w}
    {next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α}
    (hN : A.nodeAt h = some (.round k w S next)) (y : (Fin k → (Fin n × Fin r) × Bool) × Fin w) :
    A.nodeAt (h ++ [encodeStep y]) = some (next y) := by
  rw [L42.nodeAt_append, hN]
  simp [ParallelHybridAlg.nodeAt, L41.decode_encode]

lemma sim_queries (hr : 1 ≤ r) (A : ParallelHybridAlg (Fin n × Fin r) α)
    (N : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ (h : List (Step (Fin n × Fin r))) (ξ : Fin n → Bool), A.nodeAt h = some N →
      ∀ t ∈ (sim A N h ξ).support, ∀ x,
        t.queries x + (revealed A h).card ≤ 100 * A.cost / r := by
  induction N with
  | halt a =>
    intro h ξ _ t ht x
    simp only [sim, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    simp only [DecisionTree.queries, zero_add]
    exact eq_4_9' hr A h
  | round k w S next ih =>
    intro h ξ hN t ht x
    have hJJ := rev_sub A h
    have hQ : (newQ A h).length + (revealed A h).card = (revealedNext A h).card := by
      unfold newQ
      rw [Finset.length_toList, Finset.card_sdiff_of_subset hJJ]
      have := Finset.card_le_card hJJ
      omega
    have hJp : (revealedNext A h).card ≤ 100 * A.cost / r := by
      rw [← revNext_eq A h ([], 0)]; exact eq_4_9' hr A _
    have hc : ∀ ξ', ∀ t ∈ ((fun ξ' =>
        if hs : 0 < ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w,
            avgLikelihood A (h ++ [encodeStep y]) (revealedNext A h) ξ' then
          (npmf (fun y => avgLikelihood A (h ++ [encodeStep y]) (revealedNext A h) ξ')
            (fun y => avg_nonneg A _ _ _) hs).bind fun y => sim A (next y) (h ++ [encodeStep y]) ξ'
        else PMF.pure (.leaf none)) ξ').support, ∀ x,
          t.queries x + (revealedNext A h).card ≤ 100 * A.cost / r := by
      intro ξ' t ht x
      try dsimp only at ht
      split_ifs at ht with hs
      · rw [PMF.mem_support_bind_iff] at ht
        obtain ⟨y, _, ht⟩ := ht
        have := ih y (h ++ [encodeStep y]) ξ' (node_child A h hN y) t ht x
        rwa [revNext_eq] at this
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
        subst ht
        simpa [DecisionTree.queries] using hJp
    have := qt_queries _ _ _ hc (newQ A h) ξ t ht x
    omega

lemma sim_out (A : ParallelHybridAlg (Fin n × Fin r) α) (N : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ (h : List (Step (Fin n × Fin r))) (ξ : Fin n → Bool),
      ∀ t ∈ (sim A N h ξ).support, ∀ x,
        t.eval x = none ∨ ∃ p, t.eval x = some p ∧ h <+: p.1 := by
  induction N with
  | halt a =>
    intro h ξ t ht x
    simp only [sim, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    simp only [DecisionTree.eval]
    split_ifs with hh
    · exact Or.inr ⟨⟨h, hh⟩, rfl, List.prefix_refl h⟩
    · exact Or.inl rfl
  | round k w S next ih =>
    intro h ξ t ht x
    refine qt_out _ (fun o => o = none ∨ ∃ p, o = some p ∧ h <+: p.1) ?_ (newQ A h) ξ t ht x
    intro ξ' t ht x
    try dsimp only at ht
    split_ifs at ht with hs
    · rw [PMF.mem_support_bind_iff] at ht
      obtain ⟨y, _, ht⟩ := ht
      rcases ih y (h ++ [encodeStep y]) ξ' t ht x with h1 | ⟨p, hp, hpre⟩
      · exact Or.inl h1
      · exact Or.inr ⟨p, hp, (List.prefix_append h _).trans hpre⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht
      exact Or.inl rfl

lemma cube_congr (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    (J : Finset (Fin n)) (ξ ξ' : Fin n → Bool) (he : ∀ i ∈ J, ξ i = ξ' i) :
    avgLikelihood A h J ξ = avgLikelihood A h J ξ' := by
  unfold avgLikelihood cubeAvg
  have : Finset.univ.filter (fun w : Fin n → Bool => ∀ i ∈ J, w i = ξ i) =
      Finset.univ.filter (fun w : Fin n → Bool => ∀ i ∈ J, w i = ξ' i) := by
    apply Finset.filter_congr
    intro w _
    constructor
    · intro hw i hi; rw [hw i hi, he i hi]
    · intro hw i hi; rw [hw i hi, he i hi]
  rw [this]

lemma conserve (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r)))
    {k w : ℕ} {S : ParallelSub (Fin n × Fin r) k w}
    {next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α}
    (hN : A.nodeAt h = some (.round k w S next)) (J : Finset (Fin n)) (ξ : Fin n → Bool) :
    ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, avgLikelihood A (h ++ [encodeStep y]) J ξ =
      avgLikelihood A h J ξ := by
  have hx : ∀ x : Fin n × Fin r → Bool,
      ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, ‖A.ampl x (h ++ [encodeStep y])‖ ^ 2 =
        ‖A.ampl x h‖ ^ 2 := by
    intro x
    simp only [L41.ampl_append h A k w S next hN x, norm_mul, mul_pow]
    rw [← Finset.mul_sum, L52.out_mass, mul_one]
  have hl : ∀ v : Fin n → Bool,
      ∑ y : (Fin k → (Fin n × Fin r) × Bool) × Fin w, likelihood A (h ++ [encodeStep y]) v =
        likelihood A h v := by
    intro v
    unfold likelihood fibreAvg pathProb
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hx x
  unfold avgLikelihood cubeAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun v _ => hl v

lemma term_halt (A : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ l ∈ A.terminals, ∃ a, A.nodeAt l = some (.halt a) := by
  induction A with
  | halt a =>
    intro l hl
    simp only [ParallelHybridAlg.terminals, Finset.mem_singleton] at hl
    subst hl; exact ⟨a, rfl⟩
  | round k w S next ih =>
    intro l hl
    simp only [ParallelHybridAlg.terminals, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hl
    obtain ⟨y, l', hl', rfl⟩ := hl
    obtain ⟨a, ha⟩ := ih y l' hl'
    exact ⟨a, by simp only [ParallelHybridAlg.nodeAt, L41.decode_encode]; exact ha⟩

lemma sim_law (A : ParallelHybridAlg (Fin n × Fin r) α) (z : Fin n → Bool)
    (L : List (Step (Fin n × Fin r))) (hL : L ∈ A.terminals) :
    ∀ d s, s + d = L.length → ∀ (N : ParallelHybridAlg (Fin n × Fin r) α) (ξ : Fin n → Bool),
      A.nodeAt (L.take s) = some N → (∀ i ∈ revealed A (L.take s), ξ i = z i) →
      (((sim A N (L.take s) ξ).map (fun t => t.eval z)) (some ⟨L, hL⟩)).toReal =
        ∏ t ∈ Finset.Ico s L.length,
          (avgLikelihood A (L.take (t + 1)) (revealedNext A (L.take t)) z /
            avgLikelihood A (L.take t) (revealedNext A (L.take t)) z) := by
  intro d
  induction d with
  | zero =>
    intro s hs N ξ hN _
    have hsL : s = L.length := by omega
    subst hsL
    rw [List.take_length] at hN ⊢
    obtain ⟨a, ha⟩ := term_halt A L hL
    rw [ha] at hN
    obtain rfl := (Option.some.inj hN).symm
    simp [sim, dif_pos hL, PMF.pure_map, DecisionTree.eval]
  | succ d ih =>
    intro s hs N ξ hN hξ
    have hsl : s < L.length := by omega
    have hts : L.take (s + 1) = L.take s ++ [L[s]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hsl]; rfl
    cases N with
    | halt a =>
      exfalso
      obtain ⟨b, hb⟩ := term_halt A L hL
      have hLd : L = L.take s ++ L.drop s := (List.take_append_drop s L).symm
      rw [hLd, L42.nodeAt_append, hN] at hb
      cases hdr : L.drop s with
      | nil =>
        have := List.drop_eq_nil_iff.1 hdr
        omega
      | cons u l =>
        rw [hdr] at hb
        simp [ParallelHybridAlg.nodeAt] at hb
    | round k w S next =>
      obtain ⟨N', hN'⟩ := L42.hist_node A _ (L52.take_hist A L hL (s + 1))
      rw [hts, L42.nodeAt_append, hN] at hN'
      simp only [Option.bind_some, ParallelHybridAlg.nodeAt] at hN'
      cases hd : decodeStep k w L[s] with
      | none => rw [hd] at hN'; cases hN'
      | some ys =>
        have hus : L[s] = encodeStep ys := L42.encode_of_decode _ ys hd
        have heq : L.take s ++ [encodeStep ys] = L.take (s + 1) := by rw [hts, hus]
        set h := L.take s with hh
        set ξ'' := upd ξ (newQ A h) z with hξ''def
        have hξ'' : ∀ i ∈ revealedNext A h, ξ'' i = z i := by
          intro i hi
          simp only [hξ''def, upd]
          split_ifs with hq
          · rfl
          · apply hξ
            by_contra hc
            apply hq
            unfold newQ
            rw [Finset.mem_toList, Finset.mem_sdiff]
            exact ⟨hi, hc⟩
        set c : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ℝ :=
          fun y => avgLikelihood A (h ++ [encodeStep y]) (revealedNext A h) ξ'' with hcdef
        have hcz : ∀ y, c y = avgLikelihood A (h ++ [encodeStep y]) (revealedNext A h) z :=
          fun y => cube_congr A _ _ _ _ hξ''
        have hsum : ∑ y, c y = avgLikelihood A h (revealedNext A h) z := by
          simp only [hcz]; exact conserve A h hN _ z
        have hprod := Finset.prod_eq_prod_Ico_succ_bot hsl (fun t =>
          avgLikelihood A (L.take (t + 1)) (revealedNext A (L.take t)) z /
            avgLikelihood A (L.take t) (revealedNext A (L.take t)) z)
        rw [hprod]
        rw [sim, qt_law]
        try dsimp only
        by_cases hs : 0 < ∑ y, c y
        · rw [dif_pos hs, PMF.map_bind, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _))]
          simp only [ENNReal.toReal_mul]
          rw [Finset.sum_eq_single ys]
          · have hcz' : avgLikelihood A (h ++ [encodeStep ys]) (revealedNext A h)
                (upd ξ (newQ A h) z) = avgLikelihood A (h ++ [encodeStep ys]) (revealedNext A h) z :=
              hcz ys
            rw [npmf_toReal, hsum, hcz']
            have hn1 : A.nodeAt (L.take (s + 1)) = some (next ys) := by
              rw [← heq]; exact node_child A h hN ys
            have hag : ∀ i ∈ revealed A (L.take (s + 1)), ξ'' i = z i := by
              rw [← heq, revNext_eq]; exact hξ''
            have := ih (s + 1) (by omega) (next ys) ξ'' hn1 hag
            rw [heq]
            congr 1
          · intro y _ hy
            have h0 : ((sim A (next y) (h ++ [encodeStep y]) ξ'').map
                (fun t => t.eval z)) (some ⟨L, hL⟩) = 0 := by
              rw [PMF.apply_eq_zero_iff, PMF.support_map]
              rintro ⟨t, ht, hte⟩
              dsimp only at hte
              rcases sim_out A (next y) (h ++ [encodeStep y]) ξ'' t ht z with h1 | ⟨p, hp, hpre⟩
              · rw [h1] at hte; cases hte
              · rw [hp] at hte
                obtain rfl := Option.some.inj hte
                have hlen : (h ++ [encodeStep y]).length = s + 1 := by
                  simp [hh, List.length_take]; omega
                have e1 := List.prefix_iff_eq_take.1 hpre
                rw [hlen, hts] at e1
                have e2 := List.append_cancel_left e1
                simp only [List.cons.injEq, and_true] at e2
                rw [hus] at e2
                have := congrArg (decodeStep k w) e2
                rw [L41.decode_encode, L41.decode_encode] at this
                exact hy (Option.some.inj this)
            rw [h0]; simp
          · intro hy; exact absurd (Finset.mem_univ ys) hy
        · rw [dif_neg hs, PMF.pure_map]
          have hz : avgLikelihood A h (revealedNext A h) z = 0 := by
            rw [← hsum]
            exact le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun y _ => avg_nonneg A _ _ _)
          have hz' : avgLikelihood A (List.take s L) (revealedNext A (List.take s L)) z = 0 := hz
          simp [DecisionTree.eval, hz']

lemma term_lik_sum (hr : 1 ≤ r) (A : ParallelHybridAlg (Fin n × Fin r) α) (z : Fin n → Bool) :
    ∑ l ∈ A.terminals, likelihood A l z = 1 := by
  unfold likelihood fibreAvg pathProb
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [L52.term_mass, Finset.sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨x, hx⟩ := L32.exists_fibre hr z
  exact div_self (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, by simp [hx]⟩)).ne'

lemma c_bound (n : ℕ) :
    1 - 1 / 1000 ≤ ((1 + 1 / (1000 * ((n : ℝ) + 1))) ^ (n + 1))⁻¹ := by
  set η : ℝ := 1 / (1000 * ((n : ℝ) + 1)) with hη
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; nlinarith
  have h1 : 1 - η ≤ (1 + η)⁻¹ := by
    have e : (1 + η)⁻¹ = 1 - η + η ^ 2 / (1 + η) := by field_simp; ring
    rw [e]; have : 0 ≤ η ^ 2 / (1 + η) := by positivity
    linarith
  have h2 : (1 - η) ^ (n + 1) ≤ ((1 + η)⁻¹) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) h1 _
  have h3 : 1 + ((n + 1 : ℕ) : ℝ) * (-η) ≤ (1 + -η) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith) _
  have h4 : ((n + 1 : ℕ) : ℝ) * η = 1 / 1000 := by
    rw [hη]; push_cast; field_simp
  rw [← inv_pow]
  rw [← sub_eq_add_neg] at h3
  nlinarith

end L53

theorem sim_props {n r q : ℕ} {α : Type} (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hrq : 100 * (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ r)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q) :
      QAlgorithms.RandMakesAtMost (L53.sim A A [] (fun _ => false)) (100 * A.cost / r) ∧
      ∀ z : Fin n → Bool,
        tvDist (fun o => QAlgorithms.successProb (L53.sim A A [] (fun _ => false)) z o)
          (fun o => o.elim 0 fun l => fibreAvg z fun x => pathProb A x l.1) ≤ 0.002 := by
  classical
  have hroot : A.nodeAt [] = some A := by cases A <;> rfl
  refine ⟨?_, ?_⟩
  · intro t ht x
    have := L53.sim_queries hr A A [] _ hroot t ht x
    omega
  intro z
  set P := (L53.sim A A [] (fun _ => false)).map (fun t => t.eval z) with hP
  have hlaw : ∀ l (hl : l ∈ A.terminals), (P (some ⟨l, hl⟩)).toReal = simProb A z l := by
    intro l hl
    have := L53.sim_law A z l hl l.length 0 (by omega) A (fun _ => false)
      (by simpa using hroot)
      (by intro i hi; simp [L42.rev_nil hr] at hi)
    simp only [List.take_zero] at this
    rw [hP, this]
    unfold simProb
    rw [Finset.range_eq_Ico]
  have hPsum : ∑ o, (P o).toReal = 1 := by
    have h1 := PMF.tsum_coe P
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun o _ => PMF.apply_ne_top P o), h1, ENNReal.toReal_one]
  set ref : Option {l // l ∈ A.terminals} → ℝ :=
    fun o => o.elim 0 fun l => fibreAvg z fun x => pathProb A x l.1 with href
  have hrefsome : ∀ l : {l // l ∈ A.terminals}, ref (some l) = likelihood A l.1 z := fun l => rfl
  have hrefsum : ∑ o, ref o = 1 := by
    rw [Fintype.sum_option]
    simp only [hrefsome]
    rw [Finset.sum_coe_sort A.terminals (fun l => likelihood A l z), L53.term_lik_sum hr A z]
    simp [href]
  set η : ℝ := 1 / (1000 * ((n : ℝ) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hc := L53.c_bound n
  rw [← hη] at hc
  set c := ((1 + η) ^ (n + 1))⁻¹ with hcdef
  -- pointwise bound
  set g : List (Step (Fin n × Fin r)) → ℝ := fun l =>
    (1 / 1000) * likelihood A l z +
      (if ∃ t ≤ l.length, ¬ IsGood A q η z (l.take t) then likelihood A l z else 0) with hg
  have hpt : ∀ l : {l // l ∈ A.terminals},
      max (ref (some l) - (P (some l)).toReal) 0 ≤ g l.1 := by
    intro l
    obtain ⟨l, hl⟩ := l
    rw [hrefsome, hlaw l hl]
    have hℓ := L52.lik_nonneg A l z
    have hP0 : 0 ≤ simProb A z l := by rw [← hlaw l hl]; exact ENNReal.toReal_nonneg
    simp only [hg]
    split_ifs with hb
    · apply max_le
      · linarith
      · positivity
    · push_neg at hb
      have hgood : ∀ t ≤ l.length, IsGood A q η z (l.take t) := hb
      apply max_le _ (by positivity)
      rcases hℓ.lt_or_eq with hpos | hzero
      · have := ((lemma_5_1' hr q A η hη0 hη1 z l).2 hgood).2 hpos
        nlinarith
      · rw [← hzero]; linarith
  have hgsum : ∑ l ∈ A.terminals, g l < 2 / 1000 := by
    simp only [hg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L53.term_lik_sum hr A z, ← Finset.sum_filter]
    have hb := lemma_5_2' hr q hq A hA hrq z
    unfold badProb at hb
    linarith
  -- total variation
  have habs : ∀ o, |(P o).toReal - ref o| = 2 * max (ref o - (P o).toReal) 0 -
      (ref o - (P o).toReal) := by
    intro o
    rcases le_total (ref o) (P o).toReal with h1 | h1
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  have hmax : ∑ o, max (ref o - (P o).toReal) 0 ≤ ∑ l ∈ A.terminals, g l := by
    rw [Fintype.sum_option]
    have hnone : max (ref none - (P none).toReal) 0 = 0 := by
      apply max_eq_right
      simp only [href, Option.elim]
      linarith [ENNReal.toReal_nonneg (a := P none)]
    rw [hnone, zero_add, ← Finset.sum_coe_sort A.terminals g]
    exact Finset.sum_le_sum fun l _ => hpt l
  unfold tvDist
  show (∑ o, |(P o).toReal - ref o|) / 2 ≤ 0.002
  have hS : ∑ o, |(P o).toReal - ref o| = 2 * ∑ o, max (ref o - (P o).toReal) 0 := by
    rw [Finset.sum_congr rfl (fun o _ => habs o), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hrefsum, hPsum]
    ring
  rw [hS]
  have : (0.002 : ℝ) = 2 / 1000 := by norm_num
  rw [this]
  linarith

theorem theorem_5_3' {n r q : ℕ} {α : Type} (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hrq : 100 * (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ r)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q) :
    ∃ R : QAlgorithms.RandDecisionTree (Fin n) Bool (Option {l // l ∈ A.terminals}),
      QAlgorithms.RandMakesAtMost R (100 * A.cost / r) ∧
      ∀ z : Fin n → Bool,
        tvDist (fun o => QAlgorithms.successProb R z o)
          (fun o => o.elim 0 fun l => fibreAvg z fun x => pathProb A x l.1) ≤ 0.002 :=
  ⟨_, sim_props hr hq hrq A hA⟩

end HybridXorLift


set_option autoImplicit false

namespace HybridXorLift
namespace L15

open QAlgorithms

section Trees
variable {ι κ : Type} {α β : Type}

def tmap (g : α → β) : DecisionTree ι κ α → DecisionTree ι κ β
  | .leaf a => .leaf (g a)
  | .node i next => .node i (fun b => tmap g (next b))

def tbind : DecisionTree ι κ α → (α → DecisionTree ι κ β) → DecisionTree ι κ β
  | .leaf a, k => k a
  | .node i next, k => .node i (fun b => tbind (next b) k)

lemma tmap_eval (g : α → β) (t : DecisionTree ι κ α) (x : ι → κ) :
    (tmap g t).eval x = g (t.eval x) := by
  induction t with
  | leaf a => rfl
  | node i next ih => simp only [tmap, DecisionTree.eval]; exact ih _

lemma tmap_queries (g : α → β) (t : DecisionTree ι κ α) (x : ι → κ) :
    (tmap g t).queries x = t.queries x := by
  induction t with
  | leaf a => rfl
  | node i next ih => simp only [tmap, DecisionTree.queries]; rw [ih]

lemma tbind_eval (t : DecisionTree ι κ α) (k : α → DecisionTree ι κ β) (x : ι → κ) :
    (tbind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node i next ih => simp only [tbind, DecisionTree.eval]; exact ih _

lemma tbind_queries (t : DecisionTree ι κ α) (k : α → DecisionTree ι κ β) (x : ι → κ) :
    (tbind t k).queries x = t.queries x + (k (t.eval x)).queries x := by
  induction t with
  | leaf a => simp [tbind, DecisionTree.queries, DecisionTree.eval]
  | node i next ih =>
    simp only [tbind, DecisionTree.queries, DecisionTree.eval]
    rw [ih]; ring

end Trees

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma bind_toReal {X Y : Type} [Fintype X] (p : PMF X) (f : X → PMF Y) (y : Y) :
    ((p.bind f) y).toReal = ∑ a, (p a).toReal * (f a y).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

lemma bool_sum (μ : PMF Bool) : (μ true).toReal + (μ false).toReal = 1 := by
  have h1 := PMF.tsum_coe μ
  rw [tsum_fintype, Fintype.sum_bool] at h1
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]

lemma maj_err (μ : PMF Bool) (w : Bool) (hμ : (μ w).toReal ≤ 0.34) :
    ((μ.bind fun a => μ.bind fun b => μ.bind fun c => PMF.pure (maj a b c)) w).toReal ≤ 1 / 3 := by
  simp only [bind_toReal, Fintype.sum_bool, PMF.pure_apply, maj]
  have hs := bool_sum μ
  have h0 : 0 ≤ (μ true).toReal := ENNReal.toReal_nonneg
  have h0' : 0 ≤ (μ false).toReal := ENNReal.toReal_nonneg
  cases w
  · simp only [Bool.and_self, Bool.or_self, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, if_true, if_false,
      Bool.true_eq_false, Bool.false_eq_true, ENNReal.toReal_one, ENNReal.toReal_zero, mul_one,
      mul_zero, add_zero, zero_add, reduceCtorEq] at *
    set p := (μ false).toReal
    have hq : (μ true).toReal = 1 - p := by linarith
    rw [hq]
    have h34 : 0 ≤ 0.34 - p := by linarith
    nlinarith [mul_nonneg h34 h0', mul_nonneg (mul_nonneg h34 h0') h0', mul_nonneg h34 (mul_nonneg h0' h0')]
  · simp only [Bool.and_self, Bool.or_self, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.false_or, Bool.true_or, Bool.or_true, if_true, if_false,
      Bool.true_eq_false, Bool.false_eq_true, ENNReal.toReal_one, ENNReal.toReal_zero, mul_one,
      mul_zero, add_zero, zero_add, reduceCtorEq] at *
    set p := (μ true).toReal
    have hq : (μ false).toReal = 1 - p := by linarith
    rw [hq]
    have h34 : 0 ≤ 0.34 - p := by linarith
    nlinarith [mul_nonneg h34 h0, mul_nonneg (mul_nonneg h34 h0) h0, mul_nonneg h34 (mul_nonneg h0 h0)]

/-- majority of three independent runs -/
noncomputable def amp {ι : Type} (R0 : RandDecisionTree ι Bool Bool) : RandDecisionTree ι Bool Bool :=
  R0.bind fun t1 => R0.bind fun t2 => R0.bind fun t3 =>
    PMF.pure (tbind t1 fun a => tbind t2 fun b => tmap (fun c => maj a b c) t3)

lemma amp_depth {ι : Type} (R0 : RandDecisionTree ι Bool Bool) (D : ℕ) (hD : RandMakesAtMost R0 D) :
    RandMakesAtMost (amp R0) (3 * D) := by
  intro t ht x
  simp only [amp, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨t1, h1, t2, h2, t3, h3, rfl⟩ := ht
  rw [tbind_queries, tbind_queries, tmap_queries]
  have := hD t1 h1 x; have := hD t2 h2 x; have := hD t3 h3 x
  omega

lemma amp_err {ι : Type} (R0 : RandDecisionTree ι Bool Bool) (x : ι → Bool) (w : Bool)
    (he : successProb R0 x w ≤ 0.34) : successProb (amp R0) x w ≤ 1 / 3 := by
  have hlaw : (amp R0).map (fun t => t.eval x) =
      (R0.map fun t => t.eval x).bind fun a => (R0.map fun t => t.eval x).bind fun b =>
        (R0.map fun t => t.eval x).bind fun c => PMF.pure (maj a b c) := by
    simp only [amp, PMF.map_bind, PMF.pure_map, PMF.bind_map]
    congr 1; funext t1; simp only [Function.comp]
    congr 1; funext t2; simp only [Function.comp]
    congr 1; funext t3; simp only [Function.comp]
    rw [tbind_eval, tbind_eval, tmap_eval]
  unfold successProb
  rw [hlaw]
  exact maj_err _ w he

def label {n r : ℕ} (A : ParallelHybridAlg (Fin n × Fin r) Bool) (l : List (Step (Fin n × Fin r))) :
    Bool :=
  match A.nodeAt l with
  | some (.halt a) => a
  | _ => false

lemma outProb_eq {n r : ℕ} (x : Fin n × Fin r → Bool) (A : ParallelHybridAlg (Fin n × Fin r) Bool)
    (a : Bool) :
    A.outProb x a = ∑ l ∈ A.terminals, if a = label A l then pathProb A x l else 0 := by
  induction A with
  | halt b =>
    simp only [ParallelHybridAlg.outProb, ParallelHybridAlg.terminals, Finset.sum_singleton,
      label, ParallelHybridAlg.nodeAt, pathProb, L32.ampl_nil, norm_one, one_pow]
    by_cases h : b = a
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  | round k w S next ih =>
    rw [ParallelHybridAlg.outProb, ParallelHybridAlg.terminals, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_image (fun a _ b _ e => List.cons_injective e), ih y, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hlab : label (ParallelHybridAlg.round k w S next) (encodeStep y :: l) = label (next y) l := by
        simp only [label, ParallelHybridAlg.nodeAt, L41.decode_encode]
      have hp : pathProb (ParallelHybridAlg.round k w S next) x (encodeStep y :: l) =
          QAlgorithms.prob (S.finalState x) y * pathProb (next y) x l := by
        simp only [pathProb, ParallelHybridAlg.ampl, L41.decode_encode, norm_mul, mul_pow,
          QAlgorithms.prob]
      rw [hlab, hp]
      split_ifs <;> ring
    · intro y _ y' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨b, _, he⟩ := Finset.mem_image.1 h2
      have he' := (List.cons.inj he).1
      apply hne
      have := congrArg (decodeStep k w) he'
      rw [L41.decode_encode, L41.decode_encode] at this
      exact (Option.some.inj this).symm

lemma outProb_sum {n r : ℕ} (x : Fin n × Fin r → Bool) (A : ParallelHybridAlg (Fin n × Fin r) Bool) :
    A.outProb x true + A.outProb x false = 1 := by
  rw [outProb_eq, outProb_eq, ← Finset.sum_add_distrib]
  have : ∀ l ∈ A.terminals, ((if true = label A l then pathProb A x l else 0) +
      if false = label A l then pathProb A x l else 0) = pathProb A x l := by
    intro l _; cases label A l <;> simp
  rw [Finset.sum_congr rfl this]
  exact L52.term_mass x A

lemma map_toReal {X Y : Type} [Fintype X] [DecidableEq Y] (p : PMF X) (g : X → Y) (b : Y) :
    ((p.map g) b).toReal = ∑ a, if b = g a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp_all

end L15

open QAlgorithms in
theorem theorem_1_5' {n : ℕ} (f : NoPerfectRandComp.PartialFn (Fin n)) (q r : ℕ) (hq : 1 ≤ q)
    (hrq : 100 * (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ r)
    (A : ParallelHybridAlg (Fin n × Fin r) Bool) (hA : A.SlotsAtMost q)
    (hcorr : ∀ x ∈ (xorComp f r).dom, 2 / 3 ≤ A.outProb x ((xorComp f r).val x)) :
    (r : ℝ) * (NoPerfectRandComp.R f : ℝ) / 2500 ≤ A.cost := by
  classical
  have hr : 1 ≤ r := by
    have h2 : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (0 : ℝ) < r := by nlinarith
    have : 0 < r := by exact_mod_cast this
    omega
  obtain ⟨hdepth, htv⟩ := sim_props hr hq hrq A hA
  set S := L53.sim A A [] (fun _ => false) with hS
  set g : Option {l // l ∈ A.terminals} → Bool := fun o => o.elim false fun l => L15.label A l.1
    with hg
  set R0 : RandDecisionTree (Fin n) Bool Bool := S.map (L15.tmap g) with hR0
  set D := 100 * A.cost / r with hD
  have hR0d : RandMakesAtMost R0 D := by
    intro t ht x
    rw [hR0, PMF.support_map, Set.mem_image] at ht
    obtain ⟨t0, h0, rfl⟩ := ht
    rw [L15.tmap_queries]; exact hdepth t0 h0 x
  have hR0e : ∀ z ∈ f.dom, successProb R0 z (!f.val z) ≤ 0.34 := by
    intro z hz
    set w := !f.val z with hw
    set P := S.map (fun t => t.eval z) with hP
    have hmap : R0.map (fun t => t.eval z) = P.map g := by
      rw [hR0, hP, PMF.map_comp, PMF.map_comp]
      congr 1
      funext t
      simp only [Function.comp, L15.tmap_eval]
    set ref : Option {l // l ∈ A.terminals} → ℝ :=
      fun o => o.elim 0 fun l => fibreAvg z fun x => pathProb A x l.1 with href
    have hsucc : successProb R0 z w = ∑ o, if w = g o then (P o).toReal else 0 := by
      unfold successProb; rw [hmap, L15.map_toReal]
    have htv' := htv z
    unfold tvDist at htv'
    have hle : ∀ o, (if w = g o then (P o).toReal else 0) ≤
        (if w = g o then ref o else 0) + |(P o).toReal - ref o| := by
      intro o
      split_ifs
      · linarith [le_abs_self ((P o).toReal - ref o)]
      · simp
    have href_le : ∑ o, (if w = g o then ref o else 0) ≤ 1 / 3 := by
      rw [Fintype.sum_option]
      have hnone : (if w = g none then ref none else 0) = 0 := by
        split_ifs <;> simp [href]
      rw [hnone, zero_add]
      have hsome : ∀ l : {l // l ∈ A.terminals}, (if w = g (some l) then ref (some l) else 0) =
          fibreAvg z (fun x => if w = L15.label A l.1 then pathProb A x l.1 else 0) := by
        intro l
        simp only [hg, href, Option.elim]
        split_ifs <;> simp [fibreAvg]
      simp only [hsome]
      rw [Finset.sum_coe_sort A.terminals
        (fun l => fibreAvg z (fun x => if w = L15.label A l then pathProb A x l else 0))]
      have hlin : ∑ l ∈ A.terminals,
          fibreAvg z (fun x => if w = L15.label A l then pathProb A x l else 0) =
          fibreAvg z (fun x => A.outProb x w) := by
        unfold fibreAvg
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        show _ = A.outProb x w
        rw [L15.outProb_eq]
      rw [hlin]
      have hpt : ∀ x ∈ Finset.univ.filter (fun x : Fin n × Fin r → Bool => outer x = z),
          A.outProb x w ≤ 1 / 3 := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hdom : x ∈ (xorComp f r).dom := by
          refine ⟨fun i => Set.mem_univ _, ?_⟩
          show outer x ∈ f.dom
          rw [hx.2]; exact hz
        have hval : (xorComp f r).val x = f.val z := by
          show f.val (outer x) = f.val z
          rw [hx.2]
        have h23 := hcorr x hdom
        rw [hval] at h23
        have hs := L15.outProb_sum x A
        rw [hw]
        cases hfz : f.val z
        · rw [hfz] at h23; simp only [Bool.not_false]; linarith
        · rw [hfz] at h23; simp only [Bool.not_true]; linarith
      unfold fibreAvg
      obtain ⟨x0, hx0⟩ := L32.exists_fibre hr z
      have hcard : (0 : ℝ) < (Finset.univ.filter
          (fun x : Fin n × Fin r → Bool => outer x = z)).card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x0, by simp [hx0]⟩)
      rw [div_le_iff₀ hcard]
      calc ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin r → Bool => outer x = z), A.outProb x w
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin r → Bool => outer x = z), (1 / 3 : ℝ) :=
            Finset.sum_le_sum hpt
        _ = 1 / 3 * _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsucc]
    calc ∑ o, (if w = g o then (P o).toReal else 0)
        ≤ ∑ o, ((if w = g o then ref o else 0) + |(P o).toReal - ref o|) :=
          Finset.sum_le_sum fun o _ => hle o
      _ = ∑ o, (if w = g o then ref o else 0) + ∑ o, |(P o).toReal - ref o| :=
          Finset.sum_add_distrib
      _ ≤ 1 / 3 + 0.004 := by
          have : ∑ o, |(P o).toReal - ref o| ≤ 0.004 := by
            have h : (∑ o, |(P o).toReal - ref o|) / 2 ≤ 0.002 := htv'
            linarith
          linarith
      _ ≤ 0.34 := by norm_num
  have hmem : 3 * D ∈ {d : ℕ | ∃ A' : RandDecisionTree (Fin n) Bool Bool,
      RandMakesAtMost A' d ∧ ∀ x ∈ f.dom, successProb A' x (!f.val x) ≤ 1 / 3} :=
    ⟨L15.amp R0, L15.amp_depth R0 D hR0d, fun x hx => L15.amp_err R0 x _ (hR0e x hx)⟩
  have hRle : NoPerfectRandComp.R f ≤ 3 * D := Nat.sInf_le hmem
  have hnat : r * NoPerfectRandComp.R f ≤ 300 * A.cost := by
    calc r * NoPerfectRandComp.R f ≤ r * (3 * D) := Nat.mul_le_mul_left _ hRle
      _ = 3 * (D * r) := by ring
      _ ≤ 3 * (100 * A.cost) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 300 * A.cost := by ring
  have h1 : (r : ℝ) * (NoPerfectRandComp.R f : ℝ) ≤ 300 * (A.cost : ℝ) := by exact_mod_cast hnat
  have hc : (0 : ℝ) ≤ A.cost := Nat.cast_nonneg _
  rw [div_le_iff₀ (by norm_num)]
  linarith

end HybridXorLift


noncomputable section

namespace HybridXorLift
namespace OQ

open QAlgorithms

/-! ### Reindexing vectors and unitaries along an equivalence -/

def rv {X Y : Type} (E : Y ≃ X) (φ : EuclideanSpace ℂ X) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 (fun y => φ (E y))

lemma rv_apply {X Y : Type} (E : Y ≃ X) (φ : EuclideanSpace ℂ X) (y : Y) : rv E φ y = φ (E y) :=
  rfl

lemma rv_norm {X Y : Type} [Fintype X] [Fintype Y] (E : Y ≃ X) (φ : EuclideanSpace ℂ X) :
    ‖rv E φ‖ = ‖φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp E (fun x => ‖φ x‖ ^ 2)

lemma ru_mem {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (U : Matrix.unitaryGroup X ℂ) :
    (U : Matrix X X ℂ).submatrix E E ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU := Matrix.mem_unitaryGroup_iff.1 U.2
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]

def ru {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (U : Matrix.unitaryGroup X ℂ) : Matrix.unitaryGroup Y ℂ :=
  ⟨(U : Matrix X X ℂ).submatrix E E, ru_mem E U⟩

lemma act_ru {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (M : Matrix X X ℂ) (φ : EuclideanSpace ℂ X) :
    act (M.submatrix E E) (rv E φ) = rv E (act M φ) := by
  unfold act rv
  congr 1
  rw [Matrix.submatrix_mulVec_equiv]
  funext y
  simp only [Function.comp_apply]
  congr 1
  funext x
  simp

lemma prob_eq {X : Type} [Fintype X] [DecidableEq X] (ψ : EuclideanSpace ℂ X) (z : X) :
    prob ψ z = ‖ψ z‖ ^ 2 := by
  unfold prob ket
  rw [EuclideanSpace.inner_single_left]
  simp

lemma transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (E : Y ≃ X)
    (ψY : EuclideanSpace ℂ Y) (ψX : EuclideanSpace ℂ X) (h : ∀ y, ψY y = ψX (E y)) (g : X → ℝ) :
    ∑ y, prob ψY y * g (E y) = ∑ z, prob ψX z * g z := by
  simp only [prob_eq, h]
  exact Equiv.sum_comp E (fun z => ‖ψX z‖ ^ 2 * g z)

lemma sup_equiv {X Y : Type} [Fintype X] [Fintype Y] (E : Y ≃ X) (f : X → ℕ) :
    (Finset.univ.sup fun y => f (E y)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun y _ => Finset.le_sup (f := f) (Finset.mem_univ _)
  · refine Finset.sup_le fun z _ => ?_
    rw [← E.apply_symm_apply z]
    exact Finset.le_sup (f := fun y => f (E y)) (Finset.mem_univ _)

/-! ### Oracles -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma kron_diag_mulVec {P W : Type} [Fintype P] [Fintype W] [DecidableEq P] [DecidableEq W]
    (d : P → ℂ) (φ : P × W → ℂ) :
    Matrix.mulVec (Matrix.kronecker (Matrix.diagonal d) (1 : Matrix W W ℂ)) φ = fun q => d q.1 * φ q := by
  funext q
  obtain ⟨p, v⟩ := q
  simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type]

def E1 (w : ℕ) : (Fin 1 → ι × Bool) × Fin w ≃ (ι × Bool) × Fin w :=
  Equiv.prodCongr (Equiv.funUnique (Fin 1) (ι × Bool)) (Equiv.refl _)

lemma oracle1 (w : ℕ) (x : ι → Bool) (φ : EuclideanSpace ℂ ((ι × Bool) × Fin w)) :
    act (parallelOracle 1 w x) (rv (E1 w) φ) =
      rv (E1 w) (act (Matrix.kronecker (controlledPhaseOracle x) (1 : Matrix (Fin w) (Fin w) ℂ)) φ) := by
  unfold act rv parallelOracle controlledPhaseOracle
  congr 1
  rw [kron_diag_mulVec]
  funext y
  rw [Matrix.mulVec_diagonal]
  simp [E1, Equiv.funUnique]

lemma oracle0 (w : ℕ) (x : ι → Bool) : parallelOracle 0 w x = (1 : Matrix _ _ ℂ) := by
  unfold parallelOracle
  simp

lemma act_one {X : Type} [Fintype X] [DecidableEq X] (ψ : EuclideanSpace ℂ X) :
    act (1 : Matrix X X ℂ) ψ = ψ := by
  simp [act]

/-! ### Final states of 0- and 1-query subroutines -/

lemma fs0 {w : ℕ} (Q : QueryAlg ι Bool (Fin w) 0) (O : Matrix (ι × Bool) (ι × Bool) ℂ) :
    Q.finalState O = act (Q.U 0 : Matrix _ _ ℂ) Q.start := rfl

lemma fs1 {w : ℕ} (Q : QueryAlg ι Bool (Fin w) 1) (O : Matrix (ι × Bool) (ι × Bool) ℂ) :
    Q.finalState O = act (Q.U 1 : Matrix _ _ ℂ)
      (act (Matrix.kronecker O (1 : Matrix (Fin w) (Fin w) ℂ)) (act (Q.U 0 : Matrix _ _ ℂ) Q.start)) := by
  unfold QueryAlg.finalState QueryAlg.stateAt
  rfl

/-! ### Part 1: hybrid ⇒ parallel -/

variable {α : Type} [DecidableEq α]

theorem part1 : ∀ A : HybridAlg ι α, A.RoundsAtMost 1 →
    ∃ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 ∧ B.cost = A.cost ∧ B.outProb = A.outProb := by
  intro A
  induction A with
  | halt a => intro _; exact ⟨.halt a, trivial, rfl, rfl⟩
  | round T w Q next ih =>
    intro hA
    simp only [HybridAlg.RoundsAtMost] at hA
    obtain ⟨hT, hnext⟩ := hA
    choose Bf hBf using fun z => ih z (hnext z)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with rfl | rfl
    · -- zero queries
      let N := Fintype.card ((ι × Bool) × Fin w)
      let E : (Fin 0 → ι × Bool) × Fin N ≃ (ι × Bool) × Fin w :=
        (Equiv.uniqueProd (Fin N) (Fin 0 → ι × Bool)).trans (Fintype.equivFin _).symm
      let ψ := act (Q.U 0 : Matrix _ _ ℂ) Q.start
      have hψ : ‖ψ‖ = 1 := by
        rw [act_norm_of_mem_unitaryGroup (Q.U 0).2, Q.start_unit]
      let S : ParallelSub ι 0 N := ⟨rv E ψ, by rw [rv_norm, hψ], 1⟩
      refine ⟨.round 0 N S (fun y => Bf (E y)), ⟨le_of_lt zero_lt_one, fun y => (hBf (E y)).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun y => (Bf (E y)).cost) = fun y => (next (E y)).cost from
          funext fun y => (hBf (E y)).2.1, sup_equiv E (fun z => (next z).cost)]
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun y => prob (S.finalState x) y * (Bf (E y)).outProb x a) =
          fun y => prob (S.finalState x) y * (next (E y)).outProb x a from
          funext fun y => by rw [(hBf (E y)).2.2]]
        refine transport E _ _ (fun y => ?_) (fun z => (next z).outProb x a)
        rw [fs0]
        show (act ((S.V : Matrix _ _ ℂ))
          (act (parallelOracle 0 N x) (rv E ψ))) y = _
        rw [oracle0, act_one]
        have hV : ((S.V : Matrix ((Fin 0 → ι × Bool) × Fin N) ((Fin 0 → ι × Bool) × Fin N) ℂ)) = 1 := by
          simp [S]
        rw [hV, act_one]
        rfl
    · -- one query
      let E := E1 (ι := ι) w
      let ψ := act (Q.U 0 : Matrix _ _ ℂ) Q.start
      have hψ : ‖ψ‖ = 1 := by
        rw [act_norm_of_mem_unitaryGroup (Q.U 0).2, Q.start_unit]
      let S : ParallelSub ι 1 w := ⟨rv E ψ, by rw [rv_norm, hψ], ru E (Q.U 1)⟩
      refine ⟨.round 1 w S (fun y => Bf (E y)), ⟨le_rfl, fun y => (hBf (E y)).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun y => (Bf (E y)).cost) = fun y => (next (E y)).cost from
          funext fun y => (hBf (E y)).2.1, sup_equiv E (fun z => (next z).cost)]
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun y => prob (S.finalState x) y * (Bf (E y)).outProb x a) =
          fun y => prob (S.finalState x) y * (next (E y)).outProb x a from
          funext fun y => by rw [(hBf (E y)).2.2]]
        refine transport E _ _ (fun y => ?_) (fun z => (next z).outProb x a)
        rw [fs1]
        show (act ((Q.U 1 : Matrix _ _ ℂ).submatrix E E)
          (act (parallelOracle 1 w x) (rv E ψ))) y = _
        rw [oracle1, act_ru]
        rfl

lemma embed_sum {P W : Type} [Fintype P] [Fintype W] [DecidableEq P] (p0 : P) (g : W → ℝ)
    (f : P × W → ℝ) (hf : ∀ q, f q = if q.1 = p0 then g q.2 else 0) :
    ∑ q, f q = ∑ v, g v := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p0]
  · exact Finset.sum_congr rfl fun v _ => by rw [hf]; simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun v _ => by rw [hf]; simp [hb]
  · simp

lemma sum_fin0 {X W : Type} [Fintype X] [Fintype W] (F : (Fin 0 → X) × W → ℝ) :
    ∑ y, F y = ∑ v, F (Fin.elim0, v) := by
  rw [← Equiv.sum_comp (Equiv.uniqueProd W (Fin 0 → X)).symm]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1

/-! ### Part 2: parallel ⇒ hybrid -/

theorem part2 [Nonempty ι] : ∀ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 →
    ∃ A : HybridAlg ι α, A.RoundsAtMost 1 ∧ A.cost = B.cost ∧ A.outProb = B.outProb := by
  intro B
  induction B with
  | halt a => intro _; exact ⟨.halt a, trivial, rfl, rfl⟩
  | round k w S next ih =>
    intro hB
    simp only [ParallelHybridAlg.SlotsAtMost] at hB
    obtain ⟨hk, hnext⟩ := hB
    choose Af hAf using fun y => ih y (hnext y)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · -- no slot: embed the workspace state at a fixed query label
      obtain ⟨i0⟩ := ‹Nonempty ι›
      let p0 : ι × Bool := (i0, false)
      let f0 : Fin 0 → ι × Bool := Fin.elim0
      let φ := act (S.V : Matrix _ _ ℂ) S.start
      have hφ : ‖φ‖ = 1 := by rw [act_norm_of_mem_unitaryGroup S.V.2, S.start_unit]
      let st : EuclideanSpace ℂ ((ι × Bool) × Fin w) :=
        WithLp.toLp 2 (fun q => if q.1 = p0 then φ (f0, q.2) else 0)
      have hst_apply : ∀ q, ‖st q‖ ^ 2 = if q.1 = p0 then ‖φ (f0, q.2)‖ ^ 2 else 0 := by
        intro q
        show ‖(if q.1 = p0 then φ (f0, q.2) else 0)‖ ^ 2 = _
        split_ifs <;> simp
      have hst : ‖st‖ = 1 := by
        rw [EuclideanSpace.norm_eq, ← hφ, EuclideanSpace.norm_eq]
        congr 1
        rw [embed_sum p0 (fun v => ‖φ (f0, v)‖ ^ 2) _ hst_apply,
          sum_fin0 (fun y => ‖φ y‖ ^ 2)]
      let Q : QueryAlg ι Bool (Fin w) 0 := ⟨st, hst, fun _ => 1⟩
      refine ⟨.round 0 w Q (fun z => Af (f0, z.2)), ⟨le_of_lt zero_lt_one, fun z => (hAf _).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun z : (ι × Bool) × Fin w => (Af (f0, z.2)).cost) =
          fun z => (next (f0, z.2)).cost from funext fun z => (hAf _).2.1]
        congr 1
        apply le_antisymm
        · exact Finset.sup_le fun z _ => Finset.le_sup (f := fun y => (next y).cost) (Finset.mem_univ _)
        · refine Finset.sup_le fun y _ => ?_
          have : y = (f0, y.2) := Prod.ext (funext fun i => i.elim0) rfl
          rw [this]
          exact Finset.le_sup (f := fun z : (ι × Bool) × Fin w => (next (f0, z.2)).cost)
            (Finset.mem_univ (p0, y.2))
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun z : (ι × Bool) × Fin w => prob (Q.finalState (controlledPhaseOracle x)) z *
            (Af (f0, z.2)).outProb x a) =
          fun z => prob (Q.finalState (controlledPhaseOracle x)) z * (next (f0, z.2)).outProb x a from
          funext fun z => by rw [(hAf _).2.2]]
        have hQ : Q.finalState (controlledPhaseOracle x) = st := by
          rw [fs0]; exact act_one _
        have hS : S.finalState x = φ := by
          show act (S.V : Matrix _ _ ℂ) (act (parallelOracle 0 w x) S.start) = φ
          rw [oracle0, act_one]
        rw [hQ, hS, sum_fin0 (fun y => prob φ y * (next y).outProb x a)]
        refine embed_sum p0 (fun v => prob φ (f0, v) * (next (f0, v)).outProb x a) _ (fun q => ?_)
        rw [prob_eq, prob_eq, hst_apply]
        split_ifs <;> simp
    · -- one slot
      let E := E1 (ι := ι) w
      let ψ := rv E.symm S.start
      have hψ : ‖ψ‖ = 1 := by rw [rv_norm, S.start_unit]
      let Q : QueryAlg ι Bool (Fin w) 1 := ⟨ψ, hψ, fun i => if i = 0 then 1 else ru E.symm S.V⟩
      refine ⟨.round 1 w Q (fun z => Af (E.symm z)), ⟨le_rfl, fun z => (hAf _).1⟩, ?_, ?_⟩
      · simp only [ParallelHybridAlg.cost, HybridAlg.cost]
        rw [show (fun z => (Af (E.symm z)).cost) = fun z => (next (E.symm z)).cost from
          funext fun z => (hAf _).2.1, sup_equiv E.symm (fun y => (next y).cost)]
      · funext x a
        simp only [ParallelHybridAlg.outProb, HybridAlg.outProb]
        rw [show (fun z => prob (Q.finalState (controlledPhaseOracle x)) z * (Af (E.symm z)).outProb x a) =
          fun z => prob (Q.finalState (controlledPhaseOracle x)) z * (next (E.symm z)).outProb x a from
          funext fun z => by rw [(hAf _).2.2]]
        refine transport E.symm _ _ (fun z => ?_) (fun y => (next y).outProb x a)
        -- S.finalState x = rv E (Q.finalState O)
        have key : S.finalState x = rv E (Q.finalState (controlledPhaseOracle x)) := by
          rw [fs1]
          have h0 : ((Q.U 0 : Matrix.unitaryGroup _ ℂ) : Matrix ((ι × Bool) × Fin w) ((ι × Bool) × Fin w) ℂ) = 1 := by simp [Q]
          have h1 : ((Q.U 1 : Matrix.unitaryGroup _ ℂ) : Matrix ((ι × Bool) × Fin w) ((ι × Bool) × Fin w) ℂ) = (S.V : Matrix ((Fin 1 → ι × Bool) × Fin w) ((Fin 1 → ι × Bool) × Fin w) ℂ).submatrix E.symm E.symm := by
            simp [Q, ru]
          rw [h0, act_one, h1, ← act_ru, ← oracle1]
          have e1 : rv E ψ = S.start := by
            unfold rv; ext y; simp [ψ, rv]
          have e2 : ((S.V : Matrix ((Fin 1 → ι × Bool) × Fin w) ((Fin 1 → ι × Bool) × Fin w) ℂ).submatrix E.symm E.symm).submatrix E E =
              (S.V : Matrix ((Fin 1 → ι × Bool) × Fin w) ((Fin 1 → ι × Bool) × Fin w) ℂ) := by
            ext i j; simp
          rw [e1, e2]
          rfl
        rw [key, rv_apply, Equiv.apply_symm_apply]

end OQ

theorem one_query_eq_parallel_one_slot' {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
    [DecidableEq α] :
    (∀ A : HybridAlg ι α, A.RoundsAtMost 1 →
      ∃ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 ∧ B.cost = A.cost ∧ B.outProb = A.outProb) ∧
    ([Nonempty ι] → ∀ B : ParallelHybridAlg ι α, B.SlotsAtMost 1 →
      ∃ A : HybridAlg ι α, A.RoundsAtMost 1 ∧ A.cost = B.cost ∧ A.outProb = B.outProb) :=
  ⟨OQ.part1, fun B => OQ.part2 B⟩

end HybridXorLift
end



set_option autoImplicit false

namespace HybridXorLift
namespace L11

open QAlgorithms

noncomputable def c0 : ℝ := (Real.sqrt 2)⁻¹

lemma c0_sq : c0 * c0 = 1 / 2 := by
  unfold c0
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma c0_pos : 0 < c0 := by unfold c0; positivity

noncomputable def Hd : Matrix Bool Bool ℂ :=
  fun b b' => ((c0 * (if b && b' then -1 else 1) : ℝ) : ℂ)

lemma Hd_mem : Hd ∈ unitary (Matrix Bool Bool ℂ) := by
  have h2 : ((c0 : ℂ)) * (c0 : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, c0_sq]; push_cast; ring
  rw [Unitary.mem_iff]
  constructor <;> ext b b' <;>
    cases b <;> cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_bool, Hd, Matrix.star_apply, Matrix.one_apply] <;>
    linear_combination (2 : ℂ) * h2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Ebi : (Fin 1 → ι × Bool) × Fin 1 ≃ Bool × ι where
  toFun p := ((p.1 0).2, (p.1 0).1)
  invFun q := (fun _ => (q.2, q.1), 0)
  left_inv p := by
    obtain ⟨a, v⟩ := p
    refine Prod.ext (funext fun l => ?_) (Subsingleton.elim _ _)
    rw [Subsingleton.elim l 0]
  right_inv q := rfl

noncomputable def Vu : Matrix.unitaryGroup ((Fin 1 → ι × Bool) × Fin 1) ℂ :=
  OQ.ru Ebi ⟨Matrix.kronecker Hd (1 : Matrix ι ι ℂ), Matrix.kronecker_mem_unitary Hd_mem (one_mem _)⟩

noncomputable def φ0 (i : ι) : EuclideanSpace ℂ (Bool × ι) :=
  WithLp.toLp 2 (fun q => if q.2 = i then ((c0 : ℝ) : ℂ) else 0)

lemma φ0_norm (i : ι) : ‖φ0 i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp only [φ0, Fintype.sum_bool]
  have : ∀ j : ι, ‖(if j = i then ((c0 : ℝ) : ℂ) else 0)‖ ^ 2 = if j = i then c0 * c0 else 0 := by
    intro j; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    · simp
  simp only [WithLp.ofLp_toLp, this, Finset.sum_ite_eq', Finset.mem_univ, if_true, c0_sq]
  norm_num

noncomputable def reader (i : ι) : ParallelSub ι 1 1 where
  start := OQ.rv Ebi (φ0 i)
  start_unit := by rw [OQ.rv_norm, φ0_norm]
  V := Vu

lemma reader_final (i : ι) (x : ι → Bool) (p : (Fin 1 → ι × Bool) × Fin 1) :
    (reader i).finalState x p = if Ebi p = (x i, i) then 1 else 0 := by
  have hO : parallelOracle 1 1 x = (Matrix.diagonal fun q : Bool × ι =>
      (if q.1 && x q.2 then -1 else 1 : ℂ)).submatrix Ebi Ebi := by
    rw [Matrix.submatrix_diagonal_equiv]
    unfold parallelOracle
    congr 1
    funext p
    simp [Fin.prod_univ_one, Ebi]
  unfold ParallelSub.finalState
  simp only [reader, Vu, OQ.ru]
  rw [hO, OQ.act_ru, OQ.act_ru, OQ.rv_apply]
  obtain ⟨b, j⟩ := Ebi p
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, φ0]
  have h2 : ((c0 : ℂ)) * (c0 : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, c0_sq]; push_cast; ring
  by_cases hj : j = i
  · subst hj
    cases b <;> cases hx : x j <;> simp [Fintype.sum_bool, Hd, hx] <;> linear_combination (2 : ℂ) * h2
  · simp [hj, Fintype.sum_bool]

noncomputable def build (g : (ι → Bool) → Bool) : List ι → (ι → Bool) → ParallelHybridAlg ι Bool
  | [], κ => .halt (g κ)
  | i :: L, κ => .round 1 1 (reader i) (fun y => build g L (Function.update κ i (Ebi y).1))

def updL (κ : ι → Bool) (L : List ι) (x : ι → Bool) : ι → Bool :=
  fun j => if j ∈ L then x j else κ j

lemma build_slots (g : (ι → Bool) → Bool) : ∀ (L : List ι) (κ : ι → Bool),
    (build g L κ).SlotsAtMost 1
  | [], κ => trivial
  | i :: L, κ => ⟨le_refl 1, fun y => build_slots g L _⟩

lemma build_out (g : (ι → Bool) → Bool) (x : ι → Bool) : ∀ (L : List ι) (κ : ι → Bool),
    (build g L κ).outProb x (g (updL κ L x)) = 1
  | [], κ => by
      have : updL κ [] x = κ := by funext j; simp [updL]
      simp [build, ParallelHybridAlg.outProb, this]
  | i :: L, κ => by
      simp only [build, ParallelHybridAlg.outProb]
      have hup : updL (Function.update κ i (x i)) L x = updL κ (i :: L) x := by
        funext j
        simp only [updL, List.mem_cons]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [Finset.sum_eq_single (Ebi.symm (x i, i))]
      · rw [OQ.prob_eq, reader_final, Equiv.apply_symm_apply, if_pos rfl]
        have := build_out g x L (Function.update κ i (x i))
        rw [hup] at this
        simp only [Equiv.apply_symm_apply, norm_one, one_pow, one_mul]
        exact this
      · intro y _ hy
        rw [OQ.prob_eq, reader_final, if_neg]
        · simp
        · intro he; apply hy; rw [← he, Equiv.symm_apply_apply]
      · intro h; exact absurd (Finset.mem_univ _) h

end L11

theorem theorem_1_1' {n : ℕ} (f : NoPerfectRandComp.PartialFn (Fin n)) (r : ℕ)
    (hr : 100 * Real.log ((n : ℝ) + 2) ≤ r) :
    (r : ℝ) * (NoPerfectRandComp.R f : ℝ) / 2500 ≤ (hybridQ (xorComp f r) 1 : ℝ) := by
  classical
  have hr1 : 1 ≤ r := by
    have h2 : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
    have : (0 : ℝ) < r := by linarith
    have : 0 < r := by exact_mod_cast this
    omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hR : NoPerfectRandComp.R f = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      refine ⟨PMF.pure (.leaf (f.val (fun i => i.elim0))), ?_, ?_⟩
      · intro t ht x
        rw [PMF.support_pure, Set.mem_singleton_iff] at ht
        subst ht
        simp [QAlgorithms.DecisionTree.queries]
      · intro x _
        have : x = fun i => i.elim0 := funext fun i => i.elim0
        subst this
        unfold QAlgorithms.successProb
        simp [PMF.pure_map, QAlgorithms.DecisionTree.eval]
    rw [hR]
    simp
  · haveI : Nonempty (Fin n × Fin r) := ⟨(⟨0, hn⟩, ⟨0, hr1⟩)⟩
    set g := (xorComp f r).val with hg
    set B0 := L11.build g (Finset.univ : Finset (Fin n × Fin r)).toList (fun _ => false) with hB0
    obtain ⟨A0, hA0r, _, hA0o⟩ := OQ.part2 B0 (L11.build_slots g _ _)
    have hall : L11.updL (fun _ => false) (Finset.univ : Finset (Fin n × Fin r)).toList =
        fun x => x := by
      funext x; funext j; simp [L11.updL]
    have hne : {T : ℕ | ∃ A : HybridAlg (Fin n × Fin r) Bool, A.RoundsAtMost 1 ∧ A.cost ≤ T ∧
        ∀ x ∈ (xorComp f r).dom, 2 / 3 ≤ A.outProb x ((xorComp f r).val x)}.Nonempty := by
      refine ⟨A0.cost, A0, hA0r, le_rfl, fun x _ => ?_⟩
      rw [hA0o]
      have := L11.build_out g x (Finset.univ : Finset (Fin n × Fin r)).toList (fun _ => false)
      rw [hall] at this
      rw [this]; norm_num
    obtain ⟨A, hAr, hAc, hAcorr⟩ := Nat.sInf_mem hne
    obtain ⟨B, hBs, hBc, hBo⟩ := OQ.part1 A hAr
    have h15 := theorem_1_5' f 1 r le_rfl (by simpa using hr) B hBs
      (fun x hx => by rw [hBo]; exact hAcorr x hx)
    rw [hBc] at h15
    calc _ ≤ (A.cost : ℝ) := h15
      _ ≤ (hybridQ (xorComp f r) 1 : ℝ) := by exact_mod_cast hAc

end HybridXorLift

open HybridXorLift in
theorem solution {n : ℕ} (f : NoPerfectRandComp.PartialFn (Fin n)) (r : ℕ)
    (hr : 100 * Real.log ((n : ℝ) + 2) ≤ r) :
    (r : ℝ) * (NoPerfectRandComp.R f : ℝ) / 2500 ≤ (hybridQ (xorComp f r) 1 : ℝ) :=
  theorem_1_1' f r hr
