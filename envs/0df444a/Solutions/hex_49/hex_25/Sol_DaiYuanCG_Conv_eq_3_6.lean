-- Prove2me | solution 1 for DaiYuanCG.Conv.eq_3_6
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-10T06:06:29.090533+00:00
-- url     : https://prove2.me/submissions/9884ea88-3bc4-4f17-baa5-99bb339692b4

import Mathlib
import Definitions.hex_aa.hex_02.Def_DaiYuanCG_Conv_Setting

open DaiYuanCG.Conv

-- (3.6) proof outline. For a fixed k ≥ 1, with s = g_kᵀd_k < 0, a = α_k > 0,
-- x_{k+1} = x_k + a·d_k, the plan is:
--   (1) the iterates stay in the level set {f ≤ f(x₁)} ⊆ N       → level_set (induction)
--   (2) endpoint Lipschitz bound ‖g_{k+1} − g_k‖ ≤ L·a·‖d_k‖     → glue (Lipschitz on N + ‖a·d‖ = a·‖d‖)
--   (3) Wolfe: Δ ≥ −δ·a·s and g_{k+1}ᵀd_k > σ·s                  → glue (unfold StdWolfe)
--   (4) combine: (1−σ)(−s) < L·a·‖d_k‖²  ⇒  Δ ≥ δ·a·(−s) > δ(1−σ)/L · s²/‖d_k‖² → wolfe_core
-- where Δ = f(x_k) − f(x_{k+1}).

namespace P2MHole01_4297e6d5
/-! Intermediate lemmas, each one a piece of the main proof. -/

/-- From the curvature hypothesis, the directional gap at `x` and `y` is negative. -/
private theorem hmid_step {n : ℕ} (σ : ℝ) (g1 g2 d : E n)
  (hcurv : σ * inner ℝ g1 d < inner ℝ g2 d) :
  (σ - 1) * inner ℝ g1 d < inner ℝ (g2 - g1) d := by
  calc
    (σ - 1) * inner ℝ g1 d = σ * inner ℝ g1 d - inner ℝ g1 d := by ring
    _ < inner ℝ g2 d - inner ℝ g1 d := sub_lt_sub_right hcurv (inner ℝ g1 d)
    _ = inner ℝ (g2 - g1) d := by rw [inner_sub_left]

/-- Combine the directional gap with Cauchy--Schwarz and the Lipschitz bound. -/
private theorem hL1_step {n : ℕ} (σ L : ℝ) (a : ℝ) (g1 g2 d : E n)
  (hmid : (σ - 1) * inner ℝ g1 d < inner ℝ (g2 - g1) d)
  (hlip : ‖g2 - g1‖ ≤ L * a * ‖d‖) :
  (σ - 1) * inner ℝ g1 d ≤ L * a * ‖d‖ ^ 2 := by
  have H : (σ - 1) * inner ℝ g1 d < L * a * ‖d‖ ^ 2 := by
    calc
      _ < inner ℝ (g2 - g1) d := hmid
      _ ≤ ‖g2 - g1‖ * ‖d‖ := real_inner_le_norm (g2 - g1) d
      _ ≤ L * a * ‖d‖ * ‖d‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      _ = L * a * ‖d‖ ^ 2 := by ring
  exact le_of_lt H

/-- Flip the sign of the directional gap (it is negative). -/
private theorem hL2_step {n : ℕ} (σ L : ℝ) (a : ℝ) (g1 d : E n)
  (hL1 : (σ - 1) * inner ℝ g1 d ≤ L * a * ‖d‖ ^ 2) :
  (1 - σ) * -(inner ℝ g1 d) ≤ L * a * ‖d‖ ^ 2 := by
  ring_nf at hL1 ⊢
  exact hL1

/-- Multiply by the positive factor `δ * -(inner g1 d)`. -/
private theorem hL3_step {n : ℕ} (δ L σ : ℝ) (a : ℝ) (g1 d : E n)
  (hδ : 0 < δ) (hs : inner ℝ g1 d < 0)
  (hL2 : (1 - σ) * -(inner ℝ g1 d) ≤ L * a * ‖d‖ ^ 2) :
  δ * (1 - σ) * inner ℝ g1 d ^ 2 ≤ δ * L * a * -(inner ℝ g1 d) * ‖d‖ ^ 2 := by
  have hpos : 0 ≤ δ * -(inner ℝ g1 d) :=
    mul_nonneg (le_of_lt hδ) (neg_nonneg.2 (le_of_lt hs))
  have H := mul_le_mul_of_nonneg_right hL2 hpos
  ring_nf at H ⊢
  exact H

/-- Clear the denominator `L * ‖d‖ ^ 2` (positive). -/
private theorem hdiv_step {n : ℕ} (δ L σ : ℝ) (a : ℝ) (g1 d : E n)
  (hL : 0 < L) (hnorm2 : 0 < ‖d‖ ^ 2)
  (hL3 : δ * (1 - σ) * inner ℝ g1 d ^ 2 ≤ δ * L * a * -(inner ℝ g1 d) * ‖d‖ ^ 2) :
  δ * (1 - σ) / L * (inner ℝ g1 d ^ 2 / ‖d‖ ^ 2) ≤ δ * a * -(inner ℝ g1 d) := by
  have hC : 0 < L * ‖d‖ ^ 2 := mul_pos hL hnorm2
  have hnum : δ * (1 - σ) / L * (inner ℝ g1 d ^ 2 / ‖d‖ ^ 2) =
      δ * (1 - σ) * inner ℝ g1 d ^ 2 / (L * ‖d‖ ^ 2) := by
    field_simp [hL.ne', hnorm2.ne']
  rw [hnum]
  rw [div_le_iff₀ hC]
  ring_nf at hL3 ⊢
  exact hL3

theorem solution {n : ℕ} (f : E n → ℝ) (δ σ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (x y d : E n)
  (a : ℝ) (g1 g2 : E n) (hs : inner ℝ g1 d < (0 : ℝ)) (hdec : f x - f y ≥ -δ * a * inner ℝ g1 d)
  (hcurv : σ * inner ℝ g1 d < inner ℝ g2 d) (hlip : ‖g2 - g1‖ ≤ L * a * ‖d‖) :
  δ * ((1 : ℝ) - σ) / L * (inner ℝ g1 d ^ (2 : ℕ) / ‖d‖ ^ (2 : ℕ)) ≤ f x - f y := by
  have hd0 : d ≠ 0 := by
    intro hd
    rw [hd, inner_zero_right] at hs
    linarith
  have hnorm2 : 0 < ‖d‖ ^ 2 := by
    rw [pow_two]
    exact mul_pos (norm_pos_iff.2 hd0) (norm_pos_iff.2 hd0)
  have hmid := hmid_step σ g1 g2 d hcurv
  have hL1 := hL1_step σ L a g1 g2 d hmid hlip
  have hL2 := hL2_step σ L a g1 d hL1
  have hL3 := hL3_step δ L σ a g1 d hδ hs hL2
  have hdiv := hdiv_step δ L σ a g1 d hL hnorm2 hL3
  calc
    δ * ((1 : ℝ) - σ) / L * (inner ℝ g1 d ^ (2 : ℕ) / ‖d‖ ^ (2 : ℕ)) ≤
      δ * (1 - σ) / L * (inner ℝ g1 d ^ 2 / ‖d‖ ^ 2) := le_rfl
    _ ≤ δ * a * -(inner ℝ g1 d) := hdiv
    _ ≤ f x - f y := by ring_nf at hdec ⊢; exact hdec
end P2MHole01_4297e6d5

-- riskiest: the one-step algebraic core (step 4). From the two Wolfe inequalities
-- (sufficient decrease and curvature) and the endpoint Lipschitz bound on the
-- gradient, the decrease is bounded below by δ(1−σ)/L · (gᵀd)²/‖d‖².
lemma wolfe_core {n : ℕ} (f : E n → ℝ) (δ σ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (x y : E n) (d : E n) (a : ℝ) (g1 g2 : E n)
    (hs : inner ℝ g1 d < 0)
    (hdec : f x - f y ≥ -δ * a * inner ℝ g1 d)
    (hcurv : σ * inner ℝ g1 d < inner ℝ g2 d)
    (hlip : ‖g2 - g1‖ ≤ L * a * ‖d‖) :
    δ * (1 - σ) / L * (inner ℝ g1 d ^ 2 / ‖d‖ ^ 2) ≤ f x - f y := by
  (first | exact P2MHole01_4297e6d5.solution f δ σ L hδ hL x y d a g1 g2 hs hdec hcurv hlip | (apply P2MHole01_4297e6d5.solution <;> assumption))

namespace P2MHole02_a2556c32
theorem solution : ∀ {n : ℕ} (f : E n → ℝ) (N : Set (E n)) (L δ σ : ℝ),
  (0 : ℝ) < δ →
    ∀ (x d : ℕ → E n) (α : ℕ → ℝ),
      Assumption31 f (x (1 : ℕ)) N L →
        IsDescentWolfeMethod f δ σ x d α →
          ∀ (k : ℕ), (1 : ℕ) ≤ k → f (x k) ≤ f (x (1 : ℕ)) ∧ x k ∈ N ∧ x (k + (1 : ℕ)) ∈ N := by
  intro n f N L δ σ hδ x d α hA hM k hk
  -- N contains the level set of f at x_1
  have hlevel : levelSet f (x 1) ⊆ N := hA.2.2.1
  -- Each Wolfe step strictly decreases f: for m ≥ 1, f (x (m+1)) ≤ f (x m)
  have hdec : ∀ m, 1 ≤ m → f (x (m + 1)) ≤ f (x m) := by
    intro m hm
    have hw := hM m hm
    have hstep : x (m + 1) = x m + α m • d m := hw.2.1
    have hneg : inner ℝ (gradient f (x m)) (d m) < 0 := hw.2.2.1
    have hpos : 0 < α m := hw.1
    have hstd1 : -(δ * α m * inner ℝ (gradient f (x m)) (d m)) ≤ f (x m) - f (x m + α m • d m) :=
      hw.2.2.2.1
    rw [← hstep] at hstd1
    have hpos2 : 0 < δ * α m := mul_pos hδ hpos
    have hprod_neg : δ * α m * inner ℝ (gradient f (x m)) (d m) < 0 :=
      mul_neg_of_pos_of_neg hpos2 hneg
    have hnonneg : 0 ≤ -(δ * α m * inner ℝ (gradient f (x m)) (d m)) :=
      neg_nonneg.mpr (le_of_lt hprod_neg)
    linarith
  -- By induction on k ≥ 1, f (x k) ≤ f (x 1)
  have hmain : ∀ m, 1 ≤ m → f (x m) ≤ f (x 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      exact le_rfl
    | succ k hk ih =>
      exact le_trans (hdec k hk) ih
  -- x k and x (k+1) are in the level set, hence in N
  exact ⟨hmain k hk,
    hlevel (show x k ∈ levelSet f (x 1) from hmain k hk),
    hlevel (show x (k + 1) ∈ levelSet f (x 1) from le_trans (hdec k hk) (hmain k hk))⟩
end P2MHole02_a2556c32

-- the iterates stay in the level set and in the neighbourhood N (step 1): induction
-- over the run, using Wolfe's sufficient decrease f(x_{k+1}) < f(x_k) and levelSet ⊆ N.
lemma level_set {n : ℕ} (f : E n → ℝ) (N : Set (E n)) (L : ℝ) (δ σ : ℝ) (hδ : 0 < δ)
    (x d : ℕ → E n) (α : ℕ → ℝ) (hA : Assumption31 f (x 1) N L)
    (hm : IsDescentWolfeMethod f δ σ x d α) :
    ∀ k, 1 ≤ k → f (x k) ≤ f (x 1) ∧ x k ∈ N ∧ x (k + 1) ∈ N := by
  (first | (apply P2MHole02_a2556c32.solution <;> assumption))

theorem solution {n : ℕ} (f : E n → ℝ) (N : Set (E n)) (L : ℝ)
    (δ σ : ℝ) (hδ : 0 < δ) (hδσ : δ < σ) (hσ1 : σ < 1)
    (x d : ℕ → E n) (α : ℕ → ℝ) (hA : Assumption31 f (x 1) N L)
    (hm : IsDescentWolfeMethod f δ σ x d α) :
    ∀ k, 1 ≤ k → δ * (1 - σ) / L * (inner ℝ (gradient f (x k)) (d k) ^ 2 / ‖d k‖ ^ 2) ≤
      f (x k) - f (x (k + 1)) := by
  intro k hk
  have hmem : f (x k) ≤ f (x 1) ∧ x k ∈ N ∧ x (k + 1) ∈ N :=
    level_set f N L δ σ hδ x d α hA hm k hk
  have hα : 0 < α k := (hm k hk).1
  have hstep : x (k + 1) = x k + α k • d k := (hm k hk).2.1
  have hs : inner ℝ (gradient f (x k)) (d k) < 0 := (hm k hk).2.2.1
  have hwolfe : StdWolfe f δ σ (x k) (d k) (α k) := (hm k hk).2.2.2
  have hL : 0 < L := hA.2.2.2.2.2.1
  -- (i) Wolfe sufficient decrease: Δ ≥ −δ·α·s
  have hi : f (x k) - f (x (k + 1)) ≥ -δ * α k * inner ℝ (gradient f (x k)) (d k) := by
    simp only [StdWolfe] at hwolfe
    rw [hstep]
    linarith
  -- (iii) Wolfe curvature: g_{k+1}ᵀd > σ·s
  have hic : σ * inner ℝ (gradient f (x k)) (d k) < inner ℝ (gradient f (x (k + 1))) (d k) := by
    simp only [StdWolfe] at hwolfe
    rw [hstep]
    exact hwolfe.2
  -- (ii) endpoint Lipschitz bound: ‖g_{k+1} − g_k‖ ≤ L·α·‖d‖ (both endpoints in N)
  have hstepn : x (k + 1) - x k = α k • d k := by
    rw [hstep]
    abel
  have hlip : ‖gradient f (x (k + 1)) - gradient f (x k)‖ ≤ L * α k * ‖d k‖ := by
    calc _ ≤ L * ‖x (k + 1) - x k‖ :=
           hA.2.2.2.2.2.2 (x (k + 1)) hmem.2.2 (x k) hmem.2.1
         _ = L * ‖α k • d k‖ := by rw [hstepn]
         _ = L * α k * ‖d k‖ := by
           rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hα)]
           ring
  -- (4) the one-step core applies directly
  exact wolfe_core f δ σ L hδ hL (x k) (x (k + 1)) (d k) (α k)
    (gradient f (x k)) (gradient f (x (k + 1))) hs hi hic hlip
