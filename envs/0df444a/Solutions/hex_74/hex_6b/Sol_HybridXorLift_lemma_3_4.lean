-- Prove2me | solution 1 for HybridXorLift.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:20:37.362366+00:00
-- url     : https://prove2.me/submissions/5aacf5d6-68ac-4f19-8493-c00d7c257644

import Mathlib
import Definitions.hex_27.hex_e3.Def_HybridXorLift_psi
import Definitions.hex_14.hex_f7.Def_HybridXorLift_likelihood
import Definitions.hex_0b.hex_5b.Def_HybridXorLift_cubeAvg
import Definitions.hex_2f.hex_ec.Def_HybridXorLift_delta
import Definitions.hex_78.hex_c0.Def_HybridXorLift_avgLikelihood
import Definitions.hex_a7.hex_59.Def_HybridXorLift_phi
import Definitions.hex_d4.hex_8e.Def_HybridXorLift_ParallelHybridAlg_histories
import Definitions.hex_ab.hex_fe.Def_HybridXorLift_ParallelHybridAlg_SlotsAtMost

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

open HybridXorLift in
theorem solution {n r : ℕ} {α : Type} (hn : 1 ≤ n) (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q)
    (h : List (Step (Fin n × Fin r))) (hh : h ∈ A.histories)
    (J : Finset (Fin n)) (ξ : Fin n → Bool) (I : Finset (Fin n)) (hIJ : I ⊆ Jᶜ) (hI : I.Nonempty)
    (i : Fin n) (hi : i ∉ I ∪ J) (b : Bool) :
    |phi A q I (insert i J) (Function.update ξ i b) h - phi A q I J ξ h| ≤
      phi A q (insert i I) J ξ h := by
  have _ := hn; have _ := hq; have _ := hA; have _ := hh; have _ := hIJ; have _ := hI
  exact lemma_3_4' hr q A h J ξ I i hi b
