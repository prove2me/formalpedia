-- Prove2me | solution 1 for HOTrap.Supplement.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T14:24:58.368298+00:00
-- url     : https://prove2.me/submissions/0a9d2e4c-c2f4-4342-a50e-043a3abf12ea

import Mathlib
import Definitions.hex_82.hex_b7.Def_GeomDRSub_cube
import Definitions.hex_4f.hex_d4.Def_HOTrap_HolderClass
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_24.hex_b8.Def_HOTrap_CkNear
import Definitions.hex_40.hex_db.Def_HOTrap_PolyLE
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_a2.hex_07.Def_HOTrap_interpolant
import Definitions.hex_e1.hex_cb.Def_HOTrap_trapFn
import Definitions.hex_ee.hex_da.Def_HOTrap_Unreachable
import Definitions.hex_89.hex_0a.Def_HOTrap_cubeInterior
import Definitions.hex_d3.hex_25.Def_HOTrap_cubeBoundary
import Definitions.hex_03.hex_34.Def_HOTrap_penalizedModel
import Definitions.hex_fb.hex_10.Def_HOTrap_projGrad
import Definitions.hex_75.hex_f4.Def_HOTrap_Supplement_StrictBatchAlg
import Definitions.hex_42.hex_ad.Def_HOTrap_Supplement_hyperrectangle
import Theorems.hex_a6.hex_8f.Thm_HOTrap_proposition_A_5
import Theorems.hex_02.hex_f3.Thm_HOTrap_lemma_3_9
import Theorems.hex_99.hex_c5.Thm_HOTrap_Supplement_theorem_A_10

/-!
# Theorem 3.1 (`p`-th order trapping via a function value oracle)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Theorem 3.1.

The algorithm keeps a box `R_t`, a pivot `x^t ∈ R_t` and a trapping parameter `η_t`, with the
invariant that the trapping function `φ_{x^t,η_t}(y) = f(y) − f(x^t) + η_t ‖y − x^t‖` is positive
on the boundary of `R_t` (relative to the whole space, or to the cube).

* Iteration `t` cuts the coordinate `j = t mod d`, whose side is `w = r (2/3)^{⌊t/d⌋}`. A first
  round queries the nodes of Theorem A.10 on the two separators `y_j = a_j + w/3` and
  `y_j = b_j − w/3` (faces of dimension `d − 1`, reached through the isometry that inserts a
  coordinate) and selects on each a minimizer `z_m` of `f + η_t ‖· − x^t‖` up to
  `δ_t = Δ_t w / 12`. A second round queries `z₁`, `z₂` and `x^t`; the new pivot is the best of
  the three for `φ_{x^t,η_t}`, and the third of the box on the far side of it is removed.
* The increments are `Δ_t = (ε/4)(1 − κ) κ^t`, so `η_t = ε/2 − (ε/4) κ^t` goes from `ε/4` to at
  most `ε/2`. Old boundary points stay unreachable by the triangle inequality, and a point of the
  new facet is at distance at least `w/6` from the new pivot, which gives the margin
  `Δ_t w/6 − δ_t > 0`.
* With `α = (2/3)^{ν−1}` and `κ = 1 − (1 − α)/d` (so `κ^d ≥ α` by Bernoulli's inequality) the
  quantity `L w^ν / δ_t` that governs the number of nodes is bounded uniformly in `t`.
* After `d M` iterations all sides are `r (2/3)^M`. A last round builds the model of
  Proposition A.5 on a ball containing the box, with gradient error at most `ε/8`, and the output
  is a minimizer of the penalized model over the box; Lemma 3.9 gives the conclusion.
* Unconstrained case: the initial box is the cube of side `16 Δ/ε` about `x₀`, whose boundary is
  unreachable at parameter `ε/4` because `f(x₀) − f ≤ Δ`. Cube case: the initial box is the cube
  itself, whose relative boundary is empty. `M` is of order `log(1/ε)`.

All rounds are padded to the same batch size, which is fixed before any response is seen.
-/

namespace HOTrap.Trisection

open Set Metric Filter Topology HOTrap HOTrap.Supplement

section Machine

variable {d : ℕ} {R : Type*} [Inhabited R] {σ : Type*}

/-! ### Batched algorithms with round-dependent batch sizes -/

/-- The position of the first response of round `r` in the transcript. -/
def off (N : ℕ → ℕ) (r : ℕ) : ℕ := ∑ s ∈ Finset.range r, N s

omit [Inhabited R] in
theorem off_succ (N : ℕ → ℕ) (r : ℕ) : off N (r + 1) = off N r + N r :=
  Finset.sum_range_succ _ _

/-- The state of the machine, recomputed from a response transcript. -/
noncomputable def stateOf (N : ℕ → ℕ) (init : σ)
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) : ℕ → List R → σ
  | 0, _ => init
  | r + 1, lst =>
      next r (stateOf N init next r (lst.take (off N r)))
        (fun i => (lst.drop (off N r)).getD (i : ℕ) default)

/-- The strict batched algorithm with `T` rounds and `N r` queries in round `r`. -/
noncomputable def machineAlg (T : ℕ) (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ)
    (out : σ → EuclideanSpace ℝ (Fin d)) : StrictBatchAlg d R Unit where
  rounds := T
  batch := N
  query := fun r _ lst i => nodes r (stateOf N init next r lst) i
  output := fun _ lst => out (stateOf N init next T lst)

/-- The trajectory of the machine under an oracle. -/
noncomputable def traj (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ)
    (oracle : EuclideanSpace ℝ (Fin d) → R) : ℕ → σ
  | 0 => init
  | r + 1 =>
      next r (traj N init nodes next oracle r)
        (fun i => oracle (nodes r (traj N init nodes next oracle r) i))

theorem answers_spec (T : ℕ) (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) (r : ℕ) :
    ((machineAlg T N init nodes next out).answers oracle () r).length = off N r ∧
      stateOf N init next r ((machineAlg T N init nodes next out).answers oracle () r) =
        traj N init nodes next oracle r := by
  induction r with
  | zero => exact ⟨by simp [StrictBatchAlg.answers, off], rfl⟩
  | succ r ih =>
    obtain ⟨hlen, hst⟩ := ih
    have hans : (machineAlg T N init nodes next out).answers oracle () (r + 1) =
        (machineAlg T N init nodes next out).answers oracle () r ++
          List.ofFn (fun i : Fin (N r) => oracle (nodes r (traj N init nodes next oracle r) i)) := by
      show (machineAlg T N init nodes next out).answers oracle () r ++
          List.ofFn (fun i : Fin (N r) => oracle (nodes r (stateOf N init next r
            ((machineAlg T N init nodes next out).answers oracle () r)) i)) = _
      rw [hst]
    refine ⟨?_, ?_⟩
    · rw [hans, List.length_append, hlen, List.length_ofFn, off_succ]
    · show next r (stateOf N init next r
          (((machineAlg T N init nodes next out).answers oracle () (r + 1)).take (off N r)))
          (fun i : Fin (N r) => (((machineAlg T N init nodes next out).answers oracle ()
            (r + 1)).drop (off N r)).getD (i : ℕ) default) =
        next r (traj N init nodes next oracle r)
          (fun i => oracle (nodes r (traj N init nodes next oracle r) i))
      rw [hans, List.take_left' hlen, List.drop_left' hlen, hst]
      congr 1
      funext i
      simp [List.getD_eq_getElem?_getD]

theorem run_eq (T : ℕ) (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) (out : σ → EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → R) :
    (machineAlg T N init nodes next out).run oracle () =
      out (traj N init nodes next oracle T) := by
  show out (stateOf N init next T ((machineAlg T N init nodes next out).answers oracle () T)) = _
  rw [(answers_spec T N init nodes next out oracle T).2]

omit [Inhabited R] in
/-- An invariant preserved by every round holds along the trajectory. -/
theorem traj_invariant (N : ℕ → ℕ) (init : σ)
    (nodes : (r : ℕ) → σ → Fin (N r) → EuclideanSpace ℝ (Fin d))
    (next : (r : ℕ) → σ → (Fin (N r) → R) → σ) (oracle : EuclideanSpace ℝ (Fin d) → R)
    (I : ℕ → σ → Prop) (h0 : I 0 init)
    (hstep : ∀ k s, I k s → I (k + 1) (next k s (fun i => oracle (nodes k s i)))) (k : ℕ) :
    I k (traj N init nodes next oracle k) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hstep k _ ih

end Machine

section Library

variable {d : ℕ}

/-! ### Polynomial functions -/

/-- Polynomial functions on `ℝ^d` are smooth. -/
theorem contDiff_polyEval (n : WithTop ℕ∞) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEval d P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval d (MvPolynomial.C a) = fun _ => a := by
      funext y
      simp [polyEval]
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval d (p * MvPolynomial.X i) =
        fun y => polyEval d p y * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
      funext y
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

theorem contDiff_of_mem_polyLE (n : WithTop ℕ∞) {q : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ PolyLE d q) : ContDiff ℝ n φ := by
  obtain ⟨P, -, rfl⟩ := Submodule.mem_map.mp hφ
  exact contDiff_polyEval n P

/-- The Riesz map `(ℝ^d)* → ℝ^d` as a real-linear continuous map. -/
noncomputable def riesz (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm φ
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }
    1 (fun φ => by simp)

/-- The stability sums of a polynomial Lagrange basis are bounded on a compact set. -/
theorem exists_stability_bounds {q : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : IsCompact S)
    {ι : Type*} [Fintype ι] {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ x, ℓ x ∈ PolyLE d q) :
    ∃ Λ₀ Λ₁ : ℝ, (∀ y ∈ S, ∑ x, |ℓ x y| ≤ Λ₀) ∧ (∀ y ∈ S, ∑ x, ‖gradient (ℓ x) y‖ ≤ Λ₁) := by
  have h0 : Continuous fun y => ∑ x, |ℓ x y| :=
    continuous_finsetSum _ fun x _ => ((contDiff_of_mem_polyLE 0 (hℓ x)).continuous).abs
  have h1 : Continuous fun y => ∑ x, ‖gradient (ℓ x) y‖ := by
    refine continuous_finsetSum _ fun x _ => Continuous.norm ?_
    exact (riesz d).continuous.comp
      ((contDiff_of_mem_polyLE 1 (hℓ x)).continuous_fderiv one_ne_zero)
  obtain ⟨Λ₀, hΛ₀⟩ := hSc.exists_bound_of_continuousOn h0.continuousOn
  obtain ⟨Λ₁, hΛ₁⟩ := hSc.exists_bound_of_continuousOn h1.continuousOn
  exact ⟨Λ₀, Λ₁, fun y hy => (Real.le_norm_self _).trans (hΛ₀ y hy),
    fun y hy => (Real.le_norm_self _).trans (hΛ₁ y hy)⟩

theorem taylorConst_nonneg (j : ℕ) {β : ℝ} (hβ : 0 < β) : 0 ≤ taylorConst j β := by
  unfold taylorConst
  exact Finset.prod_nonneg fun i _ => by positivity

theorem norm_gradient_sub (P f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient P z - gradient f z‖ = ‖fderiv ℝ P z - fderiv ℝ f z‖ := by
  unfold gradient
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- A minimizer of `Ψ` over `Q` if there is one, and `x` otherwise. -/
noncomputable def pick (Q : Set (EuclideanSpace ℝ (Fin d))) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  open Classical in
  if h : ∃ z, z ∈ Q ∧ ∀ y ∈ Q, Ψ z ≤ Ψ y then h.choose else x

theorem pick_spec {Q : Set (EuclideanSpace ℝ (Fin d))} {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : ∃ z, z ∈ Q ∧ ∀ y ∈ Q, Ψ z ≤ Ψ y) :
    pick Q Ψ x ∈ Q ∧ ∀ y ∈ Q, Ψ (pick Q Ψ x) ≤ Ψ y := by
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec

/-! ### The Hölder class and the local classes -/

theorem holderNear_of_class {p : ℕ} {β L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderClass p β L f) (S : Set (EuclideanSpace ℝ (Fin d))) : HolderNear S p β L f :=
  ⟨univ, subset_univ S, isOpen_univ, hf.1.contDiffOn, fun x _ y _ => hf.2 x y⟩

theorem ckNear_of_contDiff {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContDiff ℝ 1 P)
    (S : Set (EuclideanSpace ℝ (Fin d))) : CkNear S 1 P :=
  ⟨univ, isOpen_univ, subset_univ S, by exact_mod_cast hP.contDiffOn⟩

theorem contDiff_one_of_class {p : ℕ} (hp : 1 ≤ p) {β L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderClass p β L f) : ContDiff ℝ 1 f :=
  hf.1.of_le (by exact_mod_cast hp)

/-! ### The accuracy constant and the cap data -/

/-- A constant dominating the gradient-error constants of both reconstructions. -/
noncomputable def gradConst (p : ℕ) (β : ℝ) : ℝ :=
  2 * taylorConst (p - 1) β + taylorConst (p - 2) β + 1

theorem one_le_gradConst (p : ℕ) {β : ℝ} (hβ : 0 < β) : 1 ≤ gradConst p β := by
  have h1 := taylorConst_nonneg (p - 1) hβ
  have h2 := taylorConst_nonneg (p - 2) hβ
  unfold gradConst
  linarith

/-! ### Reconstruction on a ball -/

/-- The centre of a ball is an interior point, and the largest distance to the centre is at most
the radius. -/
theorem ball_data (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    x ∈ interior (closedBall x r) ∧
      ∃ ρ : ℝ, IsGreatest ((fun y => ‖y - x‖) '' closedBall x r) ρ ∧ 0 ≤ ρ ∧ ρ ≤ r := by
  have hxS : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) => ‖y - x‖ := by fun_prop
  obtain ⟨ρ, hρ⟩ := ((isCompact_closedBall x r).image hcont).exists_isGreatest
    ⟨_, mem_image_of_mem _ hxS⟩
  obtain ⟨y, hy, hyρ⟩ := hρ.1
  refine ⟨mem_interior.mpr ⟨ball x r, ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩,
    ρ, hρ, ?_, ?_⟩
  · rw [← hyρ]
    exact norm_nonneg _
  · rw [← hyρ]
    show ‖y - x‖ ≤ r
    rw [← dist_eq_norm]
    exact hy

/-- **Value package on a ball.** There are `binom(d+p, p)` nodes and a reconstruction map from
the values at these nodes such that, for every `f ∈ C^{p,β}(L)`, the model is smooth and its
gradient error on `B(x, r)` is at most `gradConst p β · L · r^{p+β−1}`. -/
theorem ball_value_package {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ (nodes : Fin ((d + p).choose p) → EuclideanSpace ℝ (Fin d))
      (model : (Fin ((d + p).choose p) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ L → HolderClass p β L f →
        ContDiff ℝ 1 (model fun i => f (nodes i)) ∧
        ∀ y ∈ closedBall x r,
          ‖gradient (model fun i => f (nodes i)) y - gradient f y‖ ≤
            gradConst p β * L * r ^ ((p : ℝ) + β - 1) := by
  obtain ⟨hc, ρ, hρ, hρ0, hρr⟩ := ball_data x hr
  have hSc : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hSv : Convex ℝ (closedBall x r) := convex_closedBall x r
  obtain ⟨X, ℓ, hXS, hcard, -, hℓ, hcX, hrec⟩ :=
    (HOTrap.proposition_A_5.{0} hp β hβ0 hβ1 _ hSc hSv x hc ρ hρ).1
  obtain ⟨e⟩ : Nonempty (X ≃ Fin ((d + p).choose p)) := ⟨X.equivFinOfCardEq hcard⟩
  refine ⟨fun i => ((e.symm i : X) : EuclideanSpace ℝ (Fin d)),
    fun data => interpolant ℓ (fun v => data (e v)), fun L f hL hf => ?_⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨Λ₀, Λ₁, hΛ₀, hΛ₁⟩ := exists_stability_bounds hSc (fun v => hℓ.1 v)
  obtain ⟨-, -, -, hder⟩ := hrec ℝ f (fun v : X => f v) L 0 Λ₀ Λ₁ hL le_rfl
    (holderNear_of_class hf _) (fun v => by simp) hΛ₀ hΛ₁
  have hPsm : ContDiff ℝ 1 (interpolant ℓ (fun v : X => f v)) := by
    show ContDiff ℝ 1 (fun y => ∑ i, ℓ i y • f i)
    exact ContDiff.sum fun i _ => (contDiff_of_mem_polyLE 1 (hℓ.1 i)).smul contDiff_const
  refine ⟨hPsm, fun y hy => ?_⟩
  have hfd : DifferentiableAt ℝ f y :=
    ((contDiff_one_of_class hp hf).differentiable one_ne_zero).differentiableAt
  rw [norm_gradient_sub, ← fderiv_fun_sub (hPsm.differentiable one_ne_zero).differentiableAt hfd]
  refine (hder y hy).trans ?_
  have hcast : (((p - 1 : ℕ) : ℝ) + β) = (p : ℝ) + β - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    ring
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : ρ ^ ((p : ℝ) + β - 1) ≤ r ^ ((p : ℝ) + β - 1) :=
    Real.rpow_le_rpow hρ0 hρr (by linarith)
  have ha1 := taylorConst_nonneg (p - 1) hβ0
  have ha2 := taylorConst_nonneg (p - 2) hβ0
  have hA : 3 / 2 * taylorConst (p - 1) β ≤ gradConst p β := by
    unfold gradConst
    linarith
  have hG : 0 ≤ gradConst p β := le_trans zero_le_one (one_le_gradConst p hβ0)
  have h1 : 3 / 2 * taylorConst (p - 1) β * L * ρ ^ ((p : ℝ) + β - 1) ≤
      gradConst p β * L * r ^ ((p : ℝ) + β - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hpow (Real.rpow_nonneg hρ0 _)
      (mul_nonneg hG hL)
  rw [hcast, mul_zero, add_zero]
  exact h1

end Library

end HOTrap.Trisection

namespace HOTrap.Trisection

open Set Metric HOTrap HOTrap.Supplement

/-! ### Boxes -/

section Box

variable {n : ℕ}

theorem box_closed (a b : Fin n → ℝ) : IsClosed (hyperrectangle a b) := by
  have h : hyperrectangle a b = ⋂ i : Fin n,
      ({y : EuclideanSpace ℝ (Fin n) | a i ≤ y i} ∩
        {y : EuclideanSpace ℝ (Fin n) | y i ≤ b i}) := by
    ext y
    constructor
    · intro hy
      exact mem_iInter.mpr fun i => hy i
    · intro hy i
      exact mem_iInter.mp hy i
  rw [h]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous).inter
    (isClosed_le (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
      continuous_const)

theorem box_convex (a b : Fin n → ℝ) : Convex ℝ (hyperrectangle a b) := by
  intro y hy z hz s t hs ht hst i
  have e : (s • y + t • z) i = s * y i + t * z i := by simp
  rw [e]
  obtain ⟨hy0, hy1⟩ := hy i
  obtain ⟨hz0, hz1⟩ := hz i
  constructor
  · calc a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
      _ ≤ s * y i + t * z i := by gcongr
  · calc s * y i + t * z i ≤ s * b i + t * b i := by gcongr
      _ = b i := by rw [← add_mul, hst, one_mul]

/-- A vector with coordinates at most `ρ` in absolute value has norm at most `n ρ`. -/
theorem norm_le_of_abs_le (v : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i, |v i| ≤ ρ) : ‖v‖ ≤ n * ρ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, ρ ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have h2 : ∑ _i : Fin n, ρ ^ 2 = n * ρ ^ 2 := by simp
  have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  calc ∑ i, v i ^ 2 ≤ n * ρ ^ 2 := h1.trans h2.le
    _ ≤ (n : ℝ) ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (n * ρ) ^ 2 := by ring

/-- Two points of a box whose sides are at most `ρ` are at distance at most `n ρ`. -/
theorem box_norm_le {a b : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hside : ∀ i, b i - a i ≤ ρ)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ hyperrectangle a b)
    (hz : z ∈ hyperrectangle a b) : ‖y - z‖ ≤ n * ρ := by
  refine norm_le_of_abs_le _ hρ fun i => ?_
  obtain ⟨hy0, hy1⟩ := hy i
  obtain ⟨hz0, hz1⟩ := hz i
  have e1 : (y - z) i = y i - z i := rfl
  rw [e1, abs_le]
  have := hside i
  constructor <;> linarith

theorem box_bounded (a b : Fin n → ℝ) : Bornology.IsBounded (hyperrectangle a b) := by
  rw [Metric.isBounded_iff]
  refine ⟨n * (∑ i, |b i - a i|), fun y hy z hz => ?_⟩
  rw [dist_eq_norm]
  refine box_norm_le (Finset.sum_nonneg fun i _ => abs_nonneg _) (fun i => ?_) hy hz
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |b i - a i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i))

theorem box_compact (a b : Fin n → ℝ) : IsCompact (hyperrectangle a b) :=
  Metric.isCompact_of_isClosed_isBounded (box_closed a b) (box_bounded a b)

theorem box_diam_le {a b : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hside : ∀ i, b i - a i ≤ ρ) :
    Metric.diam (hyperrectangle a b) ≤ n * ρ :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz => by
    rw [dist_eq_norm]
    exact box_norm_le hρ hside hy hz

end Box

variable {k : ℕ}

/-! ### Inserting a coordinate -/

/-- The point of `ℝ^(k+1)` with coordinate `c` in position `j` and the coordinates of `u`
elsewhere. -/
noncomputable def ins (j : Fin (k + 1)) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) j c (fun i => u i))

theorem ins_same (j : Fin (k + 1)) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    ins j c u j = c := by
  show Fin.insertNth (α := fun _ => ℝ) j c (fun i => u i) j = c
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) j c _

theorem ins_succAbove (j : Fin (k + 1)) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    ins j c u (j.succAbove i) = u i := by
  show Fin.insertNth (α := fun _ => ℝ) j c (fun i => u i) (j.succAbove i) = u i
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j c _ i

/-- Removing coordinate `j`. -/
noncomputable def rem (j : Fin (k + 1)) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => y (j.succAbove i))

theorem ins_rem (j : Fin (k + 1)) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    ins j (y j) (rem j y) = y := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨l, h⟩
  · rw [h]
    exact ins_same _ _ _
  · rw [h, ins_succAbove]
    rfl

theorem norm_ins_sub (j : Fin (k + 1)) (c : ℝ) (u u' : EuclideanSpace ℝ (Fin k)) :
    ‖ins j c u - ins j c u'‖ = ‖u - u'‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ j]
  have e1 : (ins j c u - ins j c u') j = 0 := by
    show ins j c u j - ins j c u' j = 0
    rw [ins_same, ins_same, sub_self]
  have e2 : ∀ i : Fin k, (ins j c u - ins j c u') (j.succAbove i) = (u - u') i := fun i => by
    show ins j c u (j.succAbove i) - ins j c u' (j.succAbove i) = u i - u' i
    rw [ins_succAbove, ins_succAbove]
  rw [e1]
  simp only [e2]
  ring

/-- Insertion of a zero coordinate, as a continuous linear map. -/
noncomputable def insL (j : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := ins j 0
      map_add' := fun u v => by
        ext i
        rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨l, h⟩
        · rw [h]
          show ins j 0 (u + v) j = ins j 0 u j + ins j 0 v j
          rw [ins_same, ins_same, ins_same, add_zero]
        · rw [h]
          show ins j 0 (u + v) (j.succAbove l) =
            ins j 0 u (j.succAbove l) + ins j 0 v (j.succAbove l)
          rw [ins_succAbove, ins_succAbove, ins_succAbove]
          rfl
      map_smul' := fun c u => by
        ext i
        rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨l, h⟩
        · rw [h]
          show ins j 0 (c • u) j = c * ins j 0 u j
          rw [ins_same, ins_same, mul_zero]
        · rw [h]
          show ins j 0 (c • u) (j.succAbove l) = c * ins j 0 u (j.succAbove l)
          rw [ins_succAbove, ins_succAbove]
          rfl }

theorem insL_apply (j : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) : insL j u = ins j 0 u :=
  rfl

theorem ins_eq_add (j : Fin (k + 1)) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    ins j c u = insL j u + ins j c 0 := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨l, h⟩
  · rw [h]
    show ins j c u j = ins j 0 u j + ins j c 0 j
    rw [ins_same, ins_same, ins_same, zero_add]
  · rw [h]
    show ins j c u (j.succAbove l) = ins j 0 u (j.succAbove l) + ins j c 0 (j.succAbove l)
    rw [ins_succAbove, ins_succAbove, ins_succAbove]
    show u l = u l + (0 : ℝ)
    rw [add_zero]

theorem continuous_ins (j : Fin (k + 1)) (c : ℝ) : Continuous (ins j c) := by
  have h : ins j c = fun u => insL j u + ins j c 0 := funext fun u => ins_eq_add j c u
  rw [h]
  exact (insL j).continuous.add continuous_const

theorem norm_insL (j : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) : ‖insL j u‖ = ‖u‖ := by
  have h := norm_ins_sub j 0 u 0
  have h0 : ins j 0 (0 : EuclideanSpace ℝ (Fin k)) = 0 := (insL j).map_zero
  rw [h0, sub_zero, sub_zero] at h
  exact h

theorem opNorm_insL_le (j : Fin (k + 1)) : ‖insL j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul, norm_insL]

/-- Restriction to an affine coordinate hyperplane preserves the Hölder class. -/
theorem holderClass_ins {p : ℕ} {β L : ℝ} {f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hf : HolderClass p β L f) (j : Fin (k + 1)) (c : ℝ) :
    HolderClass p β L (fun u => f (ins j c u)) := by
  set v : EuclideanSpace ℝ (Fin (k + 1)) := ins j c 0 with hv
  have hfun : (fun u => f (ins j c u)) = (fun z => f (z + v)) ∘ (insL j) := by
    funext u
    show f (ins j c u) = f (insL j u + v)
    rw [ins_eq_add]
  have hg : ContDiff ℝ p (fun z => f (z + v)) := hf.1.comp (contDiff_id.add contDiff_const)
  refine ⟨?_, fun x y => ?_⟩
  · rw [hfun]
    exact hg.comp (insL j).contDiff
  · rw [hfun, (insL j).iteratedFDeriv_comp_right hg x le_rfl,
      (insL j).iteratedFDeriv_comp_right hg y le_rfl, iteratedFDeriv_comp_add_right,
      iteratedFDeriv_comp_add_right]
    set A := iteratedFDeriv ℝ p f (insL j x + v) with hA
    set B := iteratedFDeriv ℝ p f (insL j y + v) with hB
    have hsub : A.compContinuousLinearMap (fun _ => insL j) -
        B.compContinuousLinearMap (fun _ => insL j) =
        (A - B).compContinuousLinearMap (fun _ => insL j) := by
      ext m
      simp
    have hprod : ∏ _i : Fin p, ‖insL j‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => opNorm_insL_le j)
    have hnorm : ‖(insL j x + v) - (insL j y + v)‖ = ‖x - y‖ := by
      have e : (insL j x + v) - (insL j y + v) = insL j (x - y) := by
        rw [map_sub]
        abel
      rw [e, norm_insL]
    calc ‖A.compContinuousLinearMap (fun _ => insL j) -
          B.compContinuousLinearMap (fun _ => insL j)‖
        = ‖(A - B).compContinuousLinearMap (fun _ => insL j)‖ := by rw [hsub]
      _ ≤ ‖A - B‖ * ∏ _i : Fin p, ‖insL j‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖A - B‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖A - B‖ := mul_one _
      _ ≤ L * ‖(insL j x + v) - (insL j y + v)‖ ^ β := hf.2 _ _
      _ = L * ‖x - y‖ ^ β := by rw [hnorm]

/-! ### Faces of a box -/

theorem ins_mem_box {a b : Fin (k + 1) → ℝ} {j : Fin (k + 1)} {c : ℝ} (h1 : a j ≤ c)
    (h2 : c ≤ b j) {u : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ hyperrectangle (fun i => a (j.succAbove i)) (fun i => b (j.succAbove i))) :
    ins j c u ∈ hyperrectangle a b := by
  intro i
  rcases Fin.eq_self_or_eq_succAbove j i with h | ⟨l, h⟩
  · rw [h, ins_same]
    exact ⟨h1, h2⟩
  · rw [h, ins_succAbove]
    exact hu l

theorem rem_mem_box {a b : Fin (k + 1) → ℝ} (j : Fin (k + 1))
    {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : y ∈ hyperrectangle a b) :
    rem j y ∈ hyperrectangle (fun i => a (j.succAbove i)) (fun i => b (j.succAbove i)) :=
  fun i => hy (j.succAbove i)

/-! ### Listing the nodes of a finite set in a batch of fixed size -/

/-- The images of the points of a finite set, listed in a batch of size `N` and padded. -/
noncomputable def listNodes {α E : Type*} (V : Finset α) (N : ℕ) (g : α → E) (x : E)
    (i : Fin N) : E :=
  if h : (i : ℕ) < V.card then g (V.equivFin.symm ⟨i, h⟩) else x

/-- The value attached to a point of the finite set by a batch of responses. -/
noncomputable def readVals {α : Type*} [DecidableEq α] (V : Finset α) (N : ℕ)
    (data : Fin N → ℝ) (u : α) : ℝ :=
  if h : u ∈ V then
    (if h' : ((V.equivFin ⟨u, h⟩ : Fin V.card) : ℕ) < N then data ⟨V.equivFin ⟨u, h⟩, h'⟩
      else 0)
  else 0

theorem readVals_listNodes {α E : Type*} [DecidableEq α] {V : Finset α} {N : ℕ}
    (hN : V.card ≤ N) (F : E → ℝ) (g : α → E) (x : E) {u : α} (hu : u ∈ V) :
    readVals V N (fun i => F (listNodes V N g x i)) u = F (g u) := by
  unfold readVals
  rw [dif_pos hu, dif_pos (lt_of_lt_of_le (V.equivFin ⟨u, hu⟩).2 hN)]
  simp only [listNodes]
  split_ifs with h
  · simp only [Fin.eta, Equiv.symm_apply_apply]
  · exact absurd (V.equivFin ⟨u, hu⟩).2 h

/-! ### Approximate minimization on a face -/

/-- **Minimization on a face.** For a face `{y ∈ [a,b] : y_j = c}` of a box in `ℝ^(k+1)` there
are `N` nodes and a selection rule such that, for every objective in the Hölder class and every
continuous known term `q`, the selected point of the face minimizes `f + q` over the face up to
`δ`. The batch size `N` only has to dominate `C₁ max{1, (L ρ^ν / δ)^(k/ν)}`, where `ρ` bounds
the sides of the box. -/
theorem sep_package (hk : 1 ≤ k) {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ L : ℝ, 0 ≤ L →
      ∀ (N : ℕ) (a b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (c δ : ℝ),
      ∃ (nodes : Fin N → EuclideanSpace ℝ (Fin (k + 1)))
        (sel : (Fin N → ℝ) → (EuclideanSpace ℝ (Fin (k + 1)) → ℝ) →
          EuclideanSpace ℝ (Fin (k + 1))),
        (∀ i, a i < b i) → a j ≤ c → c ≤ b j → 0 < δ →
        ∀ ρ : ℝ, (∀ i, b i - a i ≤ ρ) →
          C₁ * max 1 ((L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) ≤ N →
        ∀ f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, HolderClass p β L f →
        ∀ q : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, Continuous q →
          (sel (fun i => f (nodes i)) q ∈ hyperrectangle a b ∧
            sel (fun i => f (nodes i)) q j = c) ∧
          ∀ y ∈ hyperrectangle a b, y j = c →
            f (sel (fun i => f (nodes i)) q) + q (sel (fun i => f (nodes i)) q) ≤
              f y + q y + δ := by
  classical
  obtain ⟨C, hC, hA⟩ := HOTrap.Supplement.theorem_A_10 k p hk hp β hβ0 hβ1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkk : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hk)
  have hν : (0 : ℝ) < (p : ℝ) + β := by positivity
  refine ⟨C * (k : ℝ) ^ k, by positivity, fun L hL N a b j c δ => ?_⟩
  by_cases hgood : (∀ i, a i < b i) ∧ 0 < δ
  swap
  · exact ⟨fun _ => 0, fun _ _ => 0, fun hab _ _ hδ => absurd ⟨hab, hδ⟩ hgood⟩
  obtain ⟨hab, hδ⟩ := hgood
  set a' : Fin k → ℝ := fun i => a (j.succAbove i) with ha'
  set b' : Fin k → ℝ := fun i => b (j.succAbove i) with hb'
  have hab' : ∀ i, a' i < b' i := fun i => hab _
  obtain ⟨V, Lv, Λ₀, hV, hcard, hsm, hΛ₀, -, hmain⟩ :=
    hA a' b' hab' (Metric.diam (hyperrectangle a' b')) L δ ((p : ℝ) + β) hL hδ rfl le_rfl
  -- the count of nodes under a bound on the sides
  have hcount : ∀ ρ : ℝ, (∀ i, b i - a i ≤ ρ) →
      C * (k : ℝ) ^ k * max 1 ((L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) ≤ N →
      V.card ≤ N := by
    intro ρ hρ hle
    have hρ0 : 0 ≤ ρ := le_trans (sub_nonneg.mpr (hab j).le) (hρ j)
    have hdiam : Metric.diam (hyperrectangle a' b') ≤ k * ρ :=
      box_diam_le hρ0 fun i => hρ _
    have hX : 0 ≤ L / δ := div_nonneg hL hδ.le
    have e1 : (L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β)) =
        ρ ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β)) := by
      have e2 : L * ρ ^ ((p : ℝ) + β) / δ = ρ ^ ((p : ℝ) + β) * (L / δ) := by ring
      rw [e2, Real.mul_rpow (Real.rpow_nonneg hρ0 _) hX, ← Real.rpow_mul hρ0,
        mul_div_cancel₀ _ hν.ne', Real.rpow_natCast]
    have h1 : Metric.diam (hyperrectangle a' b') ^ k * Real.rpow (L / δ) ((k : ℝ) / ((p : ℝ) + β))
        ≤ (k : ℝ) ^ k * (ρ ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) := by
      have h2 : Metric.diam (hyperrectangle a' b') ^ k ≤ (k * ρ) ^ k :=
        pow_le_pow_left₀ Metric.diam_nonneg hdiam k
      have h3 : (0 : ℝ) ≤ (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β)) := Real.rpow_nonneg hX _
      calc Metric.diam (hyperrectangle a' b') ^ k * Real.rpow (L / δ) ((k : ℝ) / ((p : ℝ) + β))
          ≤ (k * ρ) ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β)) :=
            mul_le_mul_of_nonneg_right h2 h3
        _ = (k : ℝ) ^ k * (ρ ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) := by
            rw [mul_pow]
            ring
    have h4 : max 1 (Metric.diam (hyperrectangle a' b') ^ k *
        Real.rpow (L / δ) ((k : ℝ) / ((p : ℝ) + β))) ≤
        (k : ℝ) ^ k * max 1 ((L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) := by
      rw [e1]
      refine max_le ?_ ?_
      · calc (1 : ℝ) ≤ (k : ℝ) ^ k * 1 := by rw [mul_one]; exact hkk
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have h5 : (V.card : ℝ) ≤ N := by
      calc (V.card : ℝ) ≤ C * max 1 (Metric.diam (hyperrectangle a' b') ^ k *
            Real.rpow (L / δ) ((k : ℝ) / ((p : ℝ) + β))) := hcard
        _ ≤ C * ((k : ℝ) ^ k *
            max 1 ((L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β)))) :=
            mul_le_mul_of_nonneg_left h4 hC.le
        _ = C * (k : ℝ) ^ k *
            max 1 ((L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) := by ring
        _ ≤ N := hle
    exact_mod_cast h5
  by_cases hN : V.card ≤ N
  swap
  · exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ _ ρ hρ hle => absurd (hcount ρ hρ hle) hN⟩
  refine ⟨listNodes V N (ins j c) 0, fun data q => ins j c
    (pick (hyperrectangle a' b')
      (fun u => (∑ v ∈ V, readVals V N data v * Lv v u) + q (ins j c u)) 0), ?_⟩
  intro _ hc1 hc2 _ ρ hρ hle f hf q hq
  set g : EuclideanSpace ℝ (Fin k) → ℝ := fun u => f (ins j c u) with hg
  have hgN : HolderNear (hyperrectangle a' b') p β L g :=
    holderNear_of_class (holderClass_ins hf j c) _
  have hq' : Continuous fun u : EuclideanSpace ℝ (Fin k) => q (ins j c u) :=
    hq.comp (continuous_ins j c)
  set vals : EuclideanSpace ℝ (Fin k) → ℝ :=
    readVals V N (fun i => f (listNodes V N (ins j c) 0 i)) with hvals
  have hvg : ∀ v ∈ V, |vals v - g v| ≤ 0 := fun v hv => by
    rw [hvals, readVals_listNodes hN f (ins j c) 0 hv, hg, sub_self, abs_zero]
  obtain ⟨-, hsel⟩ := hmain g (fun u => q (ins j c u)) hgN hq'.continuousOn 0 le_rfl
    (by positivity) vals hvg
  -- an exact minimizer of the model exists
  have hcont : ContinuousOn (fun u => (∑ v ∈ V, vals v * Lv v u) + q (ins j c u))
      (hyperrectangle a' b') := by
    refine ContinuousOn.add ?_ hq'.continuousOn
    refine continuousOn_finsetSum _ fun v hv => ?_
    obtain ⟨U, hU, -, hLv⟩ := hsm v hv
    exact continuousOn_const.mul (hLv.continuousOn.mono hU)
  have hne : (hyperrectangle a' b').Nonempty :=
    ⟨WithLp.toLp 2 a', fun i => ⟨le_rfl, (hab' i).le⟩⟩
  obtain ⟨z, hz, hzmin⟩ := (box_compact a' b').exists_isMinOn hne hcont
  obtain ⟨hpk1, hpk2⟩ := pick_spec (Q := hyperrectangle a' b')
    (Ψ := fun u => (∑ v ∈ V, vals v * Lv v u) + q (ins j c u)) (x := 0)
    ⟨z, hz, fun y hy => isMinOn_iff.mp hzmin y hy⟩
  set yhat := pick (hyperrectangle a' b')
    (fun u => (∑ v ∈ V, vals v * Lv v u) + q (ins j c u)) 0 with hyhat
  refine ⟨⟨ins_mem_box hc1 hc2 hpk1, ins_same _ _ _⟩, fun y hy hyc => ?_⟩
  have hu : rem j y ∈ hyperrectangle a' b' := rem_mem_box j hy
  have hins : ins j c (rem j y) = y := by
    rw [← hyc]
    exact ins_rem j y
  have h := hsel yhat hpk1 (fun u hu' => by linarith [hpk2 u hu']) (rem j y) hu
  simp only [hg, hins] at h
  linarith

end HOTrap.Trisection

namespace HOTrap.Trisection

open Set Metric HOTrap HOTrap.Supplement

/-! ### The boundary relative to an ambient set -/

section RelBd

variable {n : ℕ}

/-- The boundary of `R` relative to an ambient set `K`: the points of `R` without a
neighbourhood whose trace on `K` lies in `R`. For `K` the whole space this is the frontier of a
closed set, and for `K` the cube it is the boundary in the subspace topology of the cube. -/
def relBd (K R : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | z ∈ R ∧ ¬ ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z ∈ U ∧ U ∩ K ⊆ R}

/-- Cutting a region with an open set `G`: the new relative boundary consists of old boundary
points and of points outside `G`. -/
theorem relBd_cut {K R R' G : Set (EuclideanSpace ℝ (Fin n))} (hsub : R' ⊆ R) (hG : IsOpen G)
    (hRG : R ∩ G ⊆ R') : relBd K R' ⊆ relBd K R ∪ (R' \ G) := by
  rintro z ⟨hz, hno⟩
  by_cases hzG : z ∈ G
  · left
    refine ⟨hsub hz, fun ⟨U, hU, hzU, hUK⟩ => hno ⟨U ∩ G, hU.inter hG, ⟨hzU, hzG⟩, ?_⟩⟩
    rintro y ⟨⟨hyU, hyG⟩, hyK⟩
    exact hRG ⟨hUK ⟨hyU, hyK⟩, hyG⟩
  · right
    exact ⟨hz, hzG⟩

theorem frontier_subset_relBd {R : Set (EuclideanSpace ℝ (Fin n))} (hR : IsClosed R) :
    frontier R ⊆ relBd univ R := by
  intro z hz
  refine ⟨hR.frontier_subset hz, fun ⟨U, hU, hzU, hUR⟩ => hz.2 ?_⟩
  exact mem_interior.mpr ⟨U, fun y hy => hUR ⟨hy, mem_univ y⟩, hU, hzU⟩

theorem cubeBoundary_subset_relBd (R : Set (EuclideanSpace ℝ (Fin n))) :
    cubeBoundary R ⊆ relBd (GeomDRSub.cube n) R :=
  fun _ hz => ⟨hz.1, fun ⟨U, hU⟩ => hz.2 ⟨hz.1, U, hU⟩⟩

theorem relBd_self (K : Set (EuclideanSpace ℝ (Fin n))) : relBd K K = ∅ := by
  ext z
  constructor
  · rintro ⟨-, hno⟩
    exact hno ⟨univ, isOpen_univ, mem_univ z, inter_subset_right⟩
  · intro h
    exact ((Set.mem_empty_iff_false z).mp h).elim

/-- A relative boundary point of a cube of half-side `h` about `x₀` in the whole space is at
distance at least `h` from `x₀`. -/
theorem le_norm_of_mem_relBd {x₀ : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ relBd univ (hyperrectangle (fun i => x₀ i - h) (fun i => x₀ i + h))) :
    h ≤ ‖y - x₀‖ := by
  by_contra hlt
  rw [not_le] at hlt
  refine hy.2 ⟨ball x₀ h, isOpen_ball, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    exact hlt
  · rintro z ⟨hz, -⟩ i
    rw [mem_ball, dist_eq_norm] at hz
    have h1 : |z i - x₀ i| ≤ ‖z - x₀‖ := by
      have := PiLp.norm_apply_le (z - x₀) i
      rwa [Real.norm_eq_abs] at this
    have h2 := (abs_le.mp (h1.trans hz.le))
    constructor <;> linarith [h2.1, h2.2]

end RelBd

/-! ### The cutting schedule -/

/-- The number of cuts of coordinate `i` before iteration `t`, when iteration `s` cuts
coordinate `s % d`. -/
def lvl (d t i : ℕ) : ℕ := t / d + if i < t % d then 1 else 0

theorem lvl_zero (d i : ℕ) : lvl d 0 i = 0 := by simp [lvl]

theorem lvl_self (d t : ℕ) : lvl d t (t % d) = t / d := by simp [lvl]

theorem le_lvl (d t i : ℕ) : t / d ≤ lvl d t i := Nat.le_add_right _ _

theorem lvl_mul {d : ℕ} (hd : 0 < d) (M i : ℕ) : lvl d (d * M) i = M := by
  unfold lvl
  rw [Nat.mul_div_cancel_left M hd, Nat.mul_mod_right]
  simp

theorem lvl_succ {d : ℕ} (hd : 0 < d) (t : ℕ) {i : ℕ} (hi : i < d) :
    lvl d (t + 1) i = lvl d t i + if i = t % d then 1 else 0 := by
  have hj : t % d < d := Nat.mod_lt t hd
  have hdm : t % d + d * (t / d) = t := Nat.mod_add_div t d
  unfold lvl
  by_cases hlt : t % d + 1 < d
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hd).mpr
      ⟨show (t % d + 1) + d * (t / d) = t + 1 by omega, hlt⟩
    rw [h1, h2]
    split_ifs <;> omega
  · have hmul : d * (t / d + 1) = d * (t / d) + d := Nat.mul_succ _ _
    obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hd).mpr
      ⟨show 0 + d * (t / d + 1) = t + 1 by omega, hd⟩
    rw [h1, h2]
    split_ifs <;> omega

/-! ### Batches of a fixed size -/

section Batch

variable {E : Type*}

/-- The response in position `i` of a batch. -/
def valAt {N : ℕ} (data : Fin N → ℝ) (i : ℕ) : ℝ := if h : i < N then data ⟨i, h⟩ else 0

/-- A list of `n` points in a batch of size `N`, padded with `x`. -/
def pad {n N : ℕ} (g : Fin n → E) (x : E) (i : Fin N) : E :=
  if h : (i : ℕ) < n then g ⟨i, h⟩ else x

/-- The first `n` responses of a batch. -/
def unpad {n N : ℕ} (data : Fin N → ℝ) (i : Fin n) : ℝ := valAt data i

theorem unpad_pad {n N : ℕ} (hN : n ≤ N) (F : E → ℝ) (g : Fin n → E) (x : E) :
    unpad (fun i : Fin N => F (pad g x i)) = fun i => F (g i) := by
  funext i
  have hi : (i : ℕ) < N := lt_of_lt_of_le i.2 hN
  simp only [unpad, valAt, dif_pos hi, pad]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

/-- Two lists of `N₁` points in a batch of size `N`, padded with `x`. -/
def join2 {N₁ N : ℕ} (g₁ g₂ : Fin N₁ → E) (x : E) (i : Fin N) : E :=
  if h : (i : ℕ) < N₁ then g₁ ⟨i, h⟩
  else if h' : (i : ℕ) - N₁ < N₁ then g₂ ⟨i - N₁, h'⟩ else x

/-- The responses in positions `N₁, …, 2 N₁ - 1` of a batch. -/
def right2 {N₁ N : ℕ} (data : Fin N → ℝ) (i : Fin N₁) : ℝ := valAt data (N₁ + i)

theorem unpad_join2 {N₁ N : ℕ} (hN : 2 * N₁ ≤ N) (F : E → ℝ) (g₁ g₂ : Fin N₁ → E) (x : E) :
    unpad (fun i : Fin N => F (join2 g₁ g₂ x i)) = fun i => F (g₁ i) := by
  funext i
  have hi : (i : ℕ) < N := by
    have := i.2
    omega
  simp only [unpad, valAt, dif_pos hi, join2]
  split_ifs with h h2
  · rfl
  · exact absurd i.2 h
  · exact absurd i.2 h

theorem right2_join2 {N₁ N : ℕ} (hN : 2 * N₁ ≤ N) (F : E → ℝ) (g₁ g₂ : Fin N₁ → E) (x : E) :
    right2 (fun i : Fin N => F (join2 g₁ g₂ x i)) = fun i => F (g₂ i) := by
  funext i
  have hi2 := i.2
  have hi : N₁ + (i : ℕ) < N := by omega
  simp only [right2, valAt, dif_pos hi, join2]
  split_ifs with h1 h2
  · omega
  · have e : (⟨N₁ + (i : ℕ) - N₁, h2⟩ : Fin N₁) = i := Fin.ext (Nat.add_sub_cancel_left ..)
    rw [e]
  · omega

/-- Three points in a batch. -/
def tri {N : ℕ} (z₁ z₂ x : E) (i : Fin N) : E :=
  if (i : ℕ) = 0 then z₁ else if (i : ℕ) = 1 then z₂ else x

theorem valAt_tri {N : ℕ} (hN : 3 ≤ N) (F : E → ℝ) (z₁ z₂ x : E) :
    valAt (fun i : Fin N => F (tri z₁ z₂ x i)) 0 = F z₁ ∧
      valAt (fun i : Fin N => F (tri z₁ z₂ x i)) 1 = F z₂ ∧
      valAt (fun i : Fin N => F (tri z₁ z₂ x i)) 2 = F x := by
  refine ⟨?_, ?_, ?_⟩
  · simp [valAt, tri, show 0 < N by omega]
  · simp [valAt, tri, show 1 < N by omega]
  · simp [valAt, tri, show 2 < N by omega]

end Batch

/-! ### The best of three candidates -/

section Best

variable {n : ℕ}

/-- The candidate among `x, z₁, z₂` with the smallest value of `v + η ‖· - x‖`. -/
noncomputable def best (η : ℝ) (x z₁ z₂ : EuclideanSpace ℝ (Fin n)) (v₀ v₁ v₂ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if v₁ + η * ‖z₁ - x‖ ≤ v₀ ∧ v₁ + η * ‖z₁ - x‖ ≤ v₂ + η * ‖z₂ - x‖ then z₁
  else if v₂ + η * ‖z₂ - x‖ ≤ v₀ then z₂ else x

theorem best_spec (f : EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (x z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    (best η x z₁ z₂ (f x) (f z₁) (f z₂) = x ∨ best η x z₁ z₂ (f x) (f z₁) (f z₂) = z₁ ∨
      best η x z₁ z₂ (f x) (f z₁) (f z₂) = z₂) ∧
    f (best η x z₁ z₂ (f x) (f z₁) (f z₂)) + η * ‖best η x z₁ z₂ (f x) (f z₁) (f z₂) - x‖ ≤ f x ∧
    f (best η x z₁ z₂ (f x) (f z₁) (f z₂)) + η * ‖best η x z₁ z₂ (f x) (f z₁) (f z₂) - x‖ ≤
      f z₁ + η * ‖z₁ - x‖ ∧
    f (best η x z₁ z₂ (f x) (f z₁) (f z₂)) + η * ‖best η x z₁ z₂ (f x) (f z₁) (f z₂) - x‖ ≤
      f z₂ + η * ‖z₂ - x‖ := by
  have h0 : f x + η * ‖x - x‖ = f x := by rw [sub_self, norm_zero, mul_zero, add_zero]
  unfold best
  split_ifs with h1 h2
  · exact ⟨Or.inr (Or.inl rfl), h1.1, le_rfl, h1.2⟩
  · refine ⟨Or.inr (Or.inr rfl), h2, ?_, le_rfl⟩
    by_contra hc
    rw [not_le] at hc
    exact h1 ⟨by linarith, by linarith⟩
  · rw [not_le] at h2
    refine ⟨Or.inl rfl, h0.le, ?_, by rw [h0]; exact h2.le⟩
    rw [h0]
    by_contra hc
    rw [not_le] at hc
    exact h1 ⟨hc.le, by linarith⟩

end Best

/-! ### The trisection algorithm -/

variable {k : ℕ}

/-- The state of the algorithm: the box `[a, b]`, the pivot `x` and the two candidates. -/
structure TState (k : ℕ) where
  /-- lower corner of the box -/
  a : Fin (k + 1) → ℝ
  /-- upper corner of the box -/
  b : Fin (k + 1) → ℝ
  /-- the pivot -/
  x : EuclideanSpace ℝ (Fin (k + 1))
  /-- the candidate on the first separator -/
  z₁ : EuclideanSpace ℝ (Fin (k + 1))
  /-- the candidate on the second separator -/
  z₂ : EuclideanSpace ℝ (Fin (k + 1))

/-- The fixed data of the algorithm: the accuracy `ε`, the decay `κ` of the increments of the
trapping parameter, the initial side `r`, the nodes and the selection rule for the separators,
and the nodes and the model of the terminal reconstruction. -/
structure Params (k N₁ n₀ : ℕ) where
  /-- target accuracy -/
  ε : ℝ
  /-- decay of the increments -/
  κ : ℝ
  /-- initial side -/
  r : ℝ
  /-- nodes on a face -/
  sepNodes : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ → ℝ → Fin N₁ →
    EuclideanSpace ℝ (Fin (k + 1))
  /-- selection on a face -/
  sepSel : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ → ℝ → (Fin N₁ → ℝ) →
    (EuclideanSpace ℝ (Fin (k + 1)) → ℝ) → EuclideanSpace ℝ (Fin (k + 1))
  /-- nodes of the terminal model -/
  tnodes : EuclideanSpace ℝ (Fin (k + 1)) → Fin n₀ → EuclideanSpace ℝ (Fin (k + 1))
  /-- the terminal model -/
  tmodel : EuclideanSpace ℝ (Fin (k + 1)) → (Fin n₀ → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ

variable {N₁ n₀ : ℕ}

/-- The coordinate cut at iteration `t`. -/
def coord (k t : ℕ) : Fin (k + 1) := ⟨t % (k + 1), Nat.mod_lt t (Nat.succ_pos k)⟩

/-- The trapping parameter at iteration `t`. -/
noncomputable def eta (P : Params k N₁ n₀) (t : ℕ) : ℝ := P.ε / 2 - P.ε / 4 * P.κ ^ t

/-- The increment of the trapping parameter at iteration `t`. -/
noncomputable def incr (P : Params k N₁ n₀) (t : ℕ) : ℝ := P.ε / 4 * (1 - P.κ) * P.κ ^ t

/-- The side of the cut coordinate at iteration `t`. -/
noncomputable def side (P : Params k N₁ n₀) (t : ℕ) : ℝ := P.r * (2 / 3 : ℝ) ^ (t / (k + 1))

/-- The accuracy of the minimization on the separators at iteration `t`. -/
noncomputable def acc (P : Params k N₁ n₀) (t : ℕ) : ℝ := incr P t * side P t / 12

theorem eta_succ (P : Params k N₁ n₀) (t : ℕ) : eta P (t + 1) = eta P t + incr P t := by
  unfold eta incr
  ring

theorem eta_zero (P : Params k N₁ n₀) : eta P 0 = P.ε / 4 := by
  unfold eta
  ring

theorem eta_bounds (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ) (hκ1 : P.κ < 1) (t : ℕ) :
    P.ε / 4 ≤ eta P t ∧ eta P t ≤ P.ε / 2 := by
  have h0 : 0 ≤ P.κ ^ t := pow_nonneg hκ0.le t
  have h1 : P.κ ^ t ≤ 1 := pow_le_one₀ hκ0.le hκ1.le
  unfold eta
  constructor <;> nlinarith

theorem incr_pos (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ) (hκ1 : P.κ < 1) (t : ℕ) :
    0 < incr P t := by
  unfold incr
  have h0 : 0 < P.κ ^ t := pow_pos hκ0 t
  have h1 : 0 < 1 - P.κ := by linarith
  positivity

theorem side_pos (P : Params k N₁ n₀) (hr : 0 < P.r) (t : ℕ) : 0 < side P t := by
  unfold side
  positivity

theorem acc_pos (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ) (hκ1 : P.κ < 1)
    (hr : 0 < P.r) (t : ℕ) : 0 < acc P t := by
  unfold acc
  have := incr_pos P hε hκ0 hκ1 t
  have := side_pos P hr t
  positivity

/-- The height of the first separator. -/
noncomputable def c₁ (s : TState k) (j : Fin (k + 1)) : ℝ := s.a j + (s.b j - s.a j) / 3

/-- The height of the second separator. -/
noncomputable def c₂ (s : TState k) (j : Fin (k + 1)) : ℝ := s.b j - (s.b j - s.a j) / 3

/-- The queries of a reconstruction round: the nodes of the two separators. -/
noncomputable def nodesA (P : Params k N₁ n₀) (N : ℕ) (t : ℕ) (s : TState k) :
    Fin N → EuclideanSpace ℝ (Fin (k + 1)) :=
  join2 (P.sepNodes s.a s.b (coord k t) (c₁ s (coord k t)) (acc P t))
    (P.sepNodes s.a s.b (coord k t) (c₂ s (coord k t)) (acc P t)) s.x

/-- The transition of a reconstruction round: the two candidates. -/
noncomputable def stepA (P : Params k N₁ n₀) {N : ℕ} (t : ℕ) (s : TState k)
    (data : Fin N → ℝ) : TState k :=
  { a := s.a
    b := s.b
    x := s.x
    z₁ := P.sepSel s.a s.b (coord k t) (c₁ s (coord k t)) (acc P t) (unpad data)
      (fun y => eta P t * ‖y - s.x‖)
    z₂ := P.sepSel s.a s.b (coord k t) (c₂ s (coord k t)) (acc P t) (right2 data)
      (fun y => eta P t * ‖y - s.x‖) }

/-- The lower corner after the cut. -/
noncomputable def cutA (a b : Fin (k + 1) → ℝ) (j : Fin (k + 1))
    (x' : EuclideanSpace ℝ (Fin (k + 1))) : Fin (k + 1) → ℝ :=
  if a j + (b j - a j) / 2 ≤ x' j then Function.update a j (a j + (b j - a j) / 3) else a

/-- The upper corner after the cut. -/
noncomputable def cutB (a b : Fin (k + 1) → ℝ) (j : Fin (k + 1))
    (x' : EuclideanSpace ℝ (Fin (k + 1))) : Fin (k + 1) → ℝ :=
  if a j + (b j - a j) / 2 ≤ x' j then b else Function.update b j (b j - (b j - a j) / 3)

/-- The transition of an exact round: the new pivot is the best of the pivot and the two
candidates, and the third of the box away from it is removed. -/
noncomputable def stepB (P : Params k N₁ n₀) {N : ℕ} (t : ℕ) (s : TState k)
    (data : Fin N → ℝ) : TState k :=
  { a := cutA s.a s.b (coord k t)
      (best (eta P t) s.x s.z₁ s.z₂ (valAt data 2) (valAt data 0) (valAt data 1))
    b := cutB s.a s.b (coord k t)
      (best (eta P t) s.x s.z₁ s.z₂ (valAt data 2) (valAt data 0) (valAt data 1))
    x := best (eta P t) s.x s.z₁ s.z₂ (valAt data 2) (valAt data 0) (valAt data 1)
    z₁ := s.z₁
    z₂ := s.z₂ }

/-- The transition of the terminal round: a minimizer of the penalized model over the box. -/
noncomputable def stepT (P : Params k N₁ n₀) {N : ℕ} (s : TState k) (data : Fin N → ℝ) :
    TState k :=
  { a := s.a
    b := s.b
    x := pick (hyperrectangle s.a s.b)
      (penalizedModel (P.tmodel s.x (unpad data)) s.x P.ε) s.x
    z₁ := s.z₁
    z₂ := s.z₂ }

/-- The queries of round `n`. -/
noncomputable def tNodes (P : Params k N₁ n₀) (T N : ℕ) (n : ℕ) (s : TState k) :
    Fin N → EuclideanSpace ℝ (Fin (k + 1)) :=
  if n = 2 * T then pad (P.tnodes s.x) s.x
  else if n % 2 = 0 then nodesA P N (n / 2) s else tri s.z₁ s.z₂ s.x

/-- The transition of round `n`. -/
noncomputable def tNext (P : Params k N₁ n₀) (T N : ℕ) (n : ℕ) (s : TState k)
    (data : Fin N → ℝ) : TState k :=
  if n = 2 * T then stepT P s data
  else if n % 2 = 0 then stepA P (n / 2) s data else stepB P (n / 2) s data

/-- **The trisection algorithm** with `T` iterations: two rounds per iteration and a terminal
reconstruction round, each with `N` queries. -/
noncomputable def trisectAlg (P : Params k N₁ n₀) (T N : ℕ) (init : TState k) :
    StrictBatchAlg (k + 1) ℝ Unit :=
  machineAlg (2 * T + 1) (fun _ => N) init (tNodes P T N) (tNext P T N) (fun s => s.x)

end HOTrap.Trisection

namespace HOTrap.Trisection

open Set Metric HOTrap HOTrap.Supplement

variable {k N₁ n₀ : ℕ}

/-! ### The invariant -/

/-- The invariant at the start of iteration `t`: the sides of the box follow the schedule, the
pivot lies in the box, the box lies in the initial box, and the relative boundary of the box is
unreachable from the pivot. -/
def Base (P : Params k N₁ n₀) (a₀ b₀ : Fin (k + 1) → ℝ)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (K : Set (EuclideanSpace ℝ (Fin (k + 1))))
    (t : ℕ) (s : TState k) : Prop :=
  (∀ i : Fin (k + 1), s.b i - s.a i = P.r * (2 / 3 : ℝ) ^ lvl (k + 1) t i) ∧
  s.x ∈ hyperrectangle s.a s.b ∧
  hyperrectangle s.a s.b ⊆ hyperrectangle a₀ b₀ ∧
  ∀ y ∈ relBd K (hyperrectangle s.a s.b), 0 < trapFn f s.x (eta P t) y

/-- The candidate `z` lies on the face at height `c` of the cut coordinate and minimizes the
trapping function on this face up to the accuracy of iteration `t`. -/
def Cand (P : Params k N₁ n₀) (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (t : ℕ) (s : TState k)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin (k + 1))) : Prop :=
  (z ∈ hyperrectangle s.a s.b ∧ z (coord k t) = c) ∧
  ∀ y ∈ hyperrectangle s.a s.b, y (coord k t) = c →
    f z + eta P t * ‖z - s.x‖ ≤ f y + eta P t * ‖y - s.x‖ + acc P t

/-- The invariant in the middle of iteration `t`. -/
def Mid (P : Params k N₁ n₀) (a₀ b₀ : Fin (k + 1) → ℝ)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (K : Set (EuclideanSpace ℝ (Fin (k + 1))))
    (t : ℕ) (s : TState k) : Prop :=
  Base P a₀ b₀ f K t s ∧ Cand P f t s (c₁ s (coord k t)) s.z₁ ∧
    Cand P f t s (c₂ s (coord k t)) s.z₂

/-- The separator data of `P` minimize on faces of boxes, for batches of size `N₁`. -/
def SepSpec (P : Params k N₁ n₀) (p : ℕ) (β L C₁ : ℝ) : Prop :=
  ∀ (a b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (c δ : ℝ),
    (∀ i, a i < b i) → a j ≤ c → c ≤ b j → 0 < δ →
    ∀ ρ : ℝ, (∀ i, b i - a i ≤ ρ) →
      C₁ * max 1 ((L * ρ ^ ((p : ℝ) + β) / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) ≤ N₁ →
    ∀ f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, HolderClass p β L f →
    ∀ q : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, Continuous q →
      (P.sepSel a b j c δ (fun i => f (P.sepNodes a b j c δ i)) q ∈ hyperrectangle a b ∧
        P.sepSel a b j c δ (fun i => f (P.sepNodes a b j c δ i)) q j = c) ∧
      ∀ y ∈ hyperrectangle a b, y j = c →
        f (P.sepSel a b j c δ (fun i => f (P.sepNodes a b j c δ i)) q) +
          q (P.sepSel a b j c δ (fun i => f (P.sepNodes a b j c δ i)) q) ≤ f y + q y + δ

/-! ### The reconstruction round -/

theorem stepA_spec {p : ℕ} {β L C₁ : ℝ} (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ)
    (hκ1 : P.κ < 1) (hr : 0 < P.r) (hsep : SepSpec P p β L C₁) {N : ℕ} (hN2 : 2 * N₁ ≤ N)
    {t : ℕ}
    (hcount : C₁ * max 1 ((L * side P t ^ ((p : ℝ) + β) / acc P t) ^
      ((k : ℝ) / ((p : ℝ) + β))) ≤ N₁)
    {a₀ b₀ : Fin (k + 1) → ℝ} {f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hf : HolderClass p β L f) {K : Set (EuclideanSpace ℝ (Fin (k + 1)))} {s : TState k}
    (hB : Base P a₀ b₀ f K t s) :
    Mid P a₀ b₀ f K t (stepA P t s (fun i : Fin N => f (nodesA P N t s i))) := by
  have hsides : ∀ i, s.a i < s.b i := fun i => by
    have h1 := hB.1 i
    have h2 : 0 < P.r * (2 / 3 : ℝ) ^ lvl (k + 1) t i := by positivity
    linarith
  have hρ : ∀ i, s.b i - s.a i ≤ side P t := fun i => by
    rw [hB.1 i]
    unfold side
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_lvl _ _ _)) hr.le
  have hq : Continuous fun y : EuclideanSpace ℝ (Fin (k + 1)) => eta P t * ‖y - s.x‖ := by
    fun_prop
  have hδ := acc_pos P hε hκ0 hκ1 hr t
  have hw : 0 < s.b (coord k t) - s.a (coord k t) := sub_pos.mpr (hsides _)
  have h1 := hsep s.a s.b (coord k t) (c₁ s (coord k t)) (acc P t) hsides
    (by unfold c₁; linarith) (by unfold c₁; linarith) hδ (side P t) hρ hcount f hf _ hq
  have h2 := hsep s.a s.b (coord k t) (c₂ s (coord k t)) (acc P t) hsides
    (by unfold c₂; linarith) (by unfold c₂; linarith) hδ (side P t) hρ hcount f hf _ hq
  have e1 : (stepA P t s (fun i : Fin N => f (nodesA P N t s i))).z₁ =
      P.sepSel s.a s.b (coord k t) (c₁ s (coord k t)) (acc P t)
        (fun i => f (P.sepNodes s.a s.b (coord k t) (c₁ s (coord k t)) (acc P t) i))
        (fun y => eta P t * ‖y - s.x‖) := by
    show P.sepSel s.a s.b (coord k t) (c₁ s (coord k t)) (acc P t)
      (unpad (fun i : Fin N => f (nodesA P N t s i))) _ = _
    unfold nodesA
    rw [unpad_join2 hN2]
  have e2 : (stepA P t s (fun i : Fin N => f (nodesA P N t s i))).z₂ =
      P.sepSel s.a s.b (coord k t) (c₂ s (coord k t)) (acc P t)
        (fun i => f (P.sepNodes s.a s.b (coord k t) (c₂ s (coord k t)) (acc P t) i))
        (fun y => eta P t * ‖y - s.x‖) := by
    show P.sepSel s.a s.b (coord k t) (c₂ s (coord k t)) (acc P t)
      (right2 (fun i : Fin N => f (nodesA P N t s i))) _ = _
    unfold nodesA
    rw [right2_join2 hN2]
  refine ⟨hB, ?_, ?_⟩
  · rw [e1]
    exact h1
  · rw [e2]
    exact h2

/-! ### The exact round -/

/-- Moving the pivot and raising the trapping parameter. -/
theorem trap_transfer {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x' y : EuclideanSpace ℝ (Fin n)) {η : ℝ} (Δ : ℝ) (hη : 0 ≤ η) :
    trapFn f x η y - trapFn f x η x' + Δ * ‖y - x'‖ ≤ trapFn f x' (η + Δ) y := by
  unfold trapFn
  have htri : ‖y - x‖ ≤ ‖y - x'‖ + ‖x' - x‖ := by
    have := norm_add_le (y - x') (x' - x)
    rwa [sub_add_sub_cancel] at this
  nlinarith [mul_le_mul_of_nonneg_left htri hη]

theorem stepB_spec (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ) (hκ1 : P.κ < 1)
    (hr : 0 < P.r) {N : ℕ} (hN3 : 3 ≤ N) {t : ℕ} {a₀ b₀ : Fin (k + 1) → ℝ}
    (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) {K : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    {s : TState k} (hM : Mid P a₀ b₀ f K t s) :
    Base P a₀ b₀ f K (t + 1) (stepB P t s (fun i : Fin N => f (tri s.z₁ s.z₂ s.x i))) := by
  obtain ⟨⟨hside, hx, hsub, hbd⟩, ⟨⟨hz1, hz1c⟩, hmin1⟩, ⟨⟨hz2, hz2c⟩, hmin2⟩⟩ := hM
  obtain ⟨hv0, hv1, hv2⟩ := valAt_tri hN3 f s.z₁ s.z₂ s.x
  have hstate : stepB P t s (fun i : Fin N => f (tri s.z₁ s.z₂ s.x i)) =
      { a := cutA s.a s.b (coord k t) (best (eta P t) s.x s.z₁ s.z₂ (f s.x) (f s.z₁) (f s.z₂))
        b := cutB s.a s.b (coord k t) (best (eta P t) s.x s.z₁ s.z₂ (f s.x) (f s.z₁) (f s.z₂))
        x := best (eta P t) s.x s.z₁ s.z₂ (f s.x) (f s.z₁) (f s.z₂)
        z₁ := s.z₁
        z₂ := s.z₂ } := by
    unfold stepB
    rw [hv0, hv1, hv2]
  rw [hstate]
  obtain ⟨hmem, hb0, hb1, hb2⟩ := best_spec f (eta P t) s.x s.z₁ s.z₂
  set x' := best (eta P t) s.x s.z₁ s.z₂ (f s.x) (f s.z₁) (f s.z₂) with hx'
  set j := coord k t with hj
  have hjval : ((j : Fin (k + 1)) : ℕ) = t % (k + 1) := rfl
  have hη0 : 0 ≤ eta P t := le_trans (by linarith) (eta_bounds P hε hκ0 hκ1 t).1
  have hΔ := incr_pos P hε hκ0 hκ1 t
  have hx'R : x' ∈ hyperrectangle s.a s.b := by
    rcases hmem with h | h | h
    · rw [h]
      exact hx
    · rw [h]
      exact hz1
    · rw [h]
      exact hz2
  -- the side of the cut coordinate
  have hlvl : lvl (k + 1) t ((j : Fin (k + 1)) : ℕ) = t / (k + 1) := lvl_self (k + 1) t
  have hwside : s.b j - s.a j = side P t := by
    rw [hside j, hlvl]
    rfl
  have hw : 0 < s.b j - s.a j := by
    rw [hwside]
    exact side_pos P hr t
  have hacc : acc P t = incr P t * (s.b j - s.a j) / 12 := by
    rw [hwside]
    rfl
  -- sides after the cut
  have hsucc : ∀ i : Fin (k + 1), lvl (k + 1) (t + 1) i =
      lvl (k + 1) t i + if i = j then 1 else 0 := fun i => by
    rw [lvl_succ (Nat.succ_pos k) t i.2]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hij, hjval])]
    · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (by rw [h, hjval])))]
  have htrap0 : trapFn f s.x (eta P t) x' ≤ 0 := by
    unfold trapFn
    linarith
  by_cases H : s.a j + (s.b j - s.a j) / 2 ≤ x' j
  · have ea : cutA s.a s.b j x' = Function.update s.a j (s.a j + (s.b j - s.a j) / 3) :=
      if_pos H
    have eb : cutB s.a s.b j x' = s.b := if_pos H
    rw [ea, eb]
    have hsubR : hyperrectangle (Function.update s.a j (s.a j + (s.b j - s.a j) / 3)) s.b ⊆
        hyperrectangle s.a s.b := by
      intro y hy i
      refine ⟨?_, (hy i).2⟩
      by_cases hij : i = j
      · have h1 := (hy i).1
        rw [hij, Function.update_self] at h1
        rw [hij]
        linarith
      · have h1 := (hy i).1
        rwa [Function.update_of_ne hij] at h1
    refine ⟨fun i => ?_, fun i => ?_, hsubR.trans hsub, fun y hy => ?_⟩
    · show s.b i - Function.update s.a j (s.a j + (s.b j - s.a j) / 3) i = _
      rw [hsucc i]
      by_cases hij : i = j
      · rw [hij, Function.update_self, if_pos rfl, pow_succ, ← mul_assoc, ← hside j]
        ring
      · rw [Function.update_of_ne hij, if_neg hij, add_zero]
        exact hside i
    · show Function.update s.a j (s.a j + (s.b j - s.a j) / 3) i ≤ x' i ∧ x' i ≤ s.b i
      refine ⟨?_, (hx'R i).2⟩
      by_cases hij : i = j
      · rw [hij, Function.update_self]
        linarith
      · rw [Function.update_of_ne hij]
        exact (hx'R i).1
    · show 0 < trapFn f x' (eta P (t + 1)) y
      rw [eta_succ]
      have htr := trap_transfer f s.x x' y (incr P t) hη0
      have hG : IsOpen {y : EuclideanSpace ℝ (Fin (k + 1)) |
          s.a j + (s.b j - s.a j) / 3 < y j} :=
        isOpen_lt continuous_const
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).continuous
      have hRG : hyperrectangle s.a s.b ∩ {y : EuclideanSpace ℝ (Fin (k + 1)) |
          s.a j + (s.b j - s.a j) / 3 < y j} ⊆
          hyperrectangle (Function.update s.a j (s.a j + (s.b j - s.a j) / 3)) s.b := by
        rintro y ⟨hyR, hyG⟩ i
        refine ⟨?_, (hyR i).2⟩
        by_cases hij : i = j
        · rw [hij, Function.update_self]
          exact (le_of_lt hyG)
        · rw [Function.update_of_ne hij]
          exact (hyR i).1
      rcases relBd_cut hsubR hG hRG hy with hold | ⟨hyR', hyG⟩
      · have h1 := hbd y hold
        have h2 : 0 ≤ incr P t * ‖y - x'‖ := mul_nonneg hΔ.le (norm_nonneg _)
        linarith
      · have hyj : y j = c₁ s j := by
          have h1 := (hyR' j).1
          rw [Function.update_self] at h1
          have h2 : ¬ s.a j + (s.b j - s.a j) / 3 < y j := hyG
          unfold c₁
          linarith [not_lt.mp h2]
        have h3 := hmin1 y (hsubR hyR') hyj
        have h4 : trapFn f s.x (eta P t) x' ≤ trapFn f s.x (eta P t) y + acc P t := by
          unfold trapFn
          linarith
        have h5 : (s.b j - s.a j) / 6 ≤ ‖y - x'‖ := by
          have h6 : |(y - x') j| ≤ ‖y - x'‖ := by
            have := PiLp.norm_apply_le (y - x') j
            rwa [Real.norm_eq_abs] at this
          have h7 : (y - x') j = y j - x' j := rfl
          rw [h7, hyj] at h6
          unfold c₁ at h6
          have h8 := neg_abs_le (s.a j + (s.b j - s.a j) / 3 - x' j)
          linarith
        have h9 : incr P t * ((s.b j - s.a j) / 6) ≤ incr P t * ‖y - x'‖ :=
          mul_le_mul_of_nonneg_left h5 hΔ.le
        have h10 : 0 < incr P t * (s.b j - s.a j) := mul_pos hΔ hw
        rw [hacc] at h4
        linarith
  · have ea : cutA s.a s.b j x' = s.a := if_neg H
    have eb : cutB s.a s.b j x' = Function.update s.b j (s.b j - (s.b j - s.a j) / 3) :=
      if_neg H
    rw [ea, eb]
    rw [not_le] at H
    have hsubR : hyperrectangle s.a (Function.update s.b j (s.b j - (s.b j - s.a j) / 3)) ⊆
        hyperrectangle s.a s.b := by
      intro y hy i
      refine ⟨(hy i).1, ?_⟩
      by_cases hij : i = j
      · have h1 := (hy i).2
        rw [hij, Function.update_self] at h1
        rw [hij]
        linarith
      · have h1 := (hy i).2
        rwa [Function.update_of_ne hij] at h1
    refine ⟨fun i => ?_, fun i => ?_, hsubR.trans hsub, fun y hy => ?_⟩
    · show Function.update s.b j (s.b j - (s.b j - s.a j) / 3) i - s.a i = _
      rw [hsucc i]
      by_cases hij : i = j
      · rw [hij, Function.update_self, if_pos rfl, pow_succ, ← mul_assoc, ← hside j]
        ring
      · rw [Function.update_of_ne hij, if_neg hij, add_zero]
        exact hside i
    · show s.a i ≤ x' i ∧ x' i ≤ Function.update s.b j (s.b j - (s.b j - s.a j) / 3) i
      refine ⟨(hx'R i).1, ?_⟩
      by_cases hij : i = j
      · rw [hij, Function.update_self]
        linarith
      · rw [Function.update_of_ne hij]
        exact (hx'R i).2
    · show 0 < trapFn f x' (eta P (t + 1)) y
      rw [eta_succ]
      have htr := trap_transfer f s.x x' y (incr P t) hη0
      have hG : IsOpen {y : EuclideanSpace ℝ (Fin (k + 1)) |
          y j < s.b j - (s.b j - s.a j) / 3} :=
        isOpen_lt (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).continuous
          continuous_const
      have hRG : hyperrectangle s.a s.b ∩ {y : EuclideanSpace ℝ (Fin (k + 1)) |
          y j < s.b j - (s.b j - s.a j) / 3} ⊆
          hyperrectangle s.a (Function.update s.b j (s.b j - (s.b j - s.a j) / 3)) := by
        rintro y ⟨hyR, hyG⟩ i
        refine ⟨(hyR i).1, ?_⟩
        by_cases hij : i = j
        · rw [hij, Function.update_self]
          exact (le_of_lt hyG)
        · rw [Function.update_of_ne hij]
          exact (hyR i).2
      rcases relBd_cut hsubR hG hRG hy with hold | ⟨hyR', hyG⟩
      · have h1 := hbd y hold
        have h2 : 0 ≤ incr P t * ‖y - x'‖ := mul_nonneg hΔ.le (norm_nonneg _)
        linarith
      · have hyj : y j = c₂ s j := by
          have h1 := (hyR' j).2
          rw [Function.update_self] at h1
          have h2 : ¬ y j < s.b j - (s.b j - s.a j) / 3 := hyG
          unfold c₂
          linarith [not_lt.mp h2]
        have h3 := hmin2 y (hsubR hyR') hyj
        have h4 : trapFn f s.x (eta P t) x' ≤ trapFn f s.x (eta P t) y + acc P t := by
          unfold trapFn
          linarith
        have h5 : (s.b j - s.a j) / 6 ≤ ‖y - x'‖ := by
          have h6 : |(y - x') j| ≤ ‖y - x'‖ := by
            have := PiLp.norm_apply_le (y - x') j
            rwa [Real.norm_eq_abs] at this
          have h7 : (y - x') j = y j - x' j := rfl
          rw [h7, hyj] at h6
          unfold c₂ at h6
          have h8 := le_abs_self (s.b j - (s.b j - s.a j) / 3 - x' j)
          linarith
        have h9 : incr P t * ((s.b j - s.a j) / 6) ≤ incr P t * ‖y - x'‖ :=
          mul_le_mul_of_nonneg_left h5 hΔ.le
        have h10 : 0 < incr P t * (s.b j - s.a j) := mul_pos hΔ hw
        rw [hacc] at h4
        linarith

/-! ### The loop -/

/-- **The trisection loop.** If the relative boundary of the initial cube is unreachable from
the initial pivot at parameter `ε / 4`, then after `(k + 1) M` iterations the algorithm returns
a minimizer of the penalized model over a box whose relative boundary is unreachable from the
final pivot at parameter `ε / 2`. -/
theorem trap_loop {p : ℕ} {β L C₁ : ℝ} (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ)
    (hκ1 : P.κ < 1) (hr : 0 < P.r) (hsep : SepSpec P p β L C₁) (M : ℕ)
    (hterm : ∀ (x : EuclideanSpace ℝ (Fin (k + 1))) (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ),
      HolderClass p β L f →
      ContDiff ℝ 1 (P.tmodel x fun i => f (P.tnodes x i)) ∧
      ∀ y ∈ closedBall x (((k + 1 : ℕ) : ℝ) * (P.r * (2 / 3 : ℝ) ^ M)),
        ‖gradient (P.tmodel x fun i => f (P.tnodes x i)) y - gradient f y‖ ≤ P.ε / 8)
    (hcount : ∀ t < (k + 1) * M,
      C₁ * max 1 ((L * side P t ^ ((p : ℝ) + β) / acc P t) ^ ((k : ℝ) / ((p : ℝ) + β))) ≤ N₁)
    {N : ℕ} (hN2 : 2 * N₁ ≤ N) (hN3 : 3 ≤ N) (hN0 : n₀ ≤ N)
    (a₀ : Fin (k + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin (k + 1)))
    (hx₀ : x₀ ∈ hyperrectangle a₀ (fun i => a₀ i + P.r))
    (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (hf : HolderClass p β L f)
    (K : Set (EuclideanSpace ℝ (Fin (k + 1))))
    (hinit : ∀ y ∈ relBd K (hyperrectangle a₀ (fun i => a₀ i + P.r)),
      0 < trapFn f x₀ (P.ε / 4) y) :
    ∃ (R : Set (EuclideanSpace ℝ (Fin (k + 1)))) (x : EuclideanSpace ℝ (Fin (k + 1)))
      (Pm : EuclideanSpace ℝ (Fin (k + 1)) → ℝ),
      R.Nonempty ∧ IsCompact R ∧ Convex ℝ R ∧
      R ⊆ hyperrectangle a₀ (fun i => a₀ i + P.r) ∧ x ∈ R ∧ ContDiff ℝ 1 Pm ∧
      (∀ y ∈ R, ‖gradient Pm y - gradient f y‖ ≤ P.ε / 8) ∧
      (trisectAlg P ((k + 1) * M) N ⟨a₀, fun i => a₀ i + P.r, x₀, x₀, x₀⟩).run f () ∈ R ∧
      (∀ y ∈ R, penalizedModel Pm x P.ε
        ((trisectAlg P ((k + 1) * M) N ⟨a₀, fun i => a₀ i + P.r, x₀, x₀, x₀⟩).run f ()) ≤
          penalizedModel Pm x P.ε y) ∧
      ∀ y ∈ relBd K R, 0 < trapFn f x (P.ε / 2) y := by
  set T := (k + 1) * M with hT
  set init : TState k := ⟨a₀, fun i => a₀ i + P.r, x₀, x₀, x₀⟩ with hinit'
  have hb0 : Base P a₀ (fun i => a₀ i + P.r) f K 0 init := by
    refine ⟨fun i => ?_, hx₀, subset_rfl, ?_⟩
    · show a₀ i + P.r - a₀ i = _
      rw [lvl_zero]
      ring
    · rw [eta_zero]
      exact hinit
  have hinv := traj_invariant (fun _ => N) init (tNodes P T N) (tNext P T N) f
    (fun n s => n ≤ 2 * T → if n % 2 = 0 then Base P a₀ (fun i => a₀ i + P.r) f K (n / 2) s
      else Mid P a₀ (fun i => a₀ i + P.r) f K (n / 2) s)
    (fun _ => by simpa using hb0)
    (by
      intro n s hI hn
      have hI' := hI (by omega)
      have hne : n ≠ 2 * T := by omega
      by_cases hpar : n % 2 = 0
      · rw [if_pos hpar] at hI'
        rw [if_neg (by omega : ¬ (n + 1) % 2 = 0), show (n + 1) / 2 = n / 2 by omega]
        have hnodes : tNodes P T N n s = nodesA P N (n / 2) s := by
          unfold tNodes
          rw [if_neg hne, if_pos hpar]
        have hnext : ∀ data, tNext P T N n s data = stepA P (n / 2) s data := fun data => by
          unfold tNext
          rw [if_neg hne, if_pos hpar]
        rw [hnext, hnodes]
        exact stepA_spec P hε hκ0 hκ1 hr hsep hN2 (hcount (n / 2) (by omega)) hf hI'
      · rw [if_neg hpar] at hI'
        rw [if_pos (by omega : (n + 1) % 2 = 0), show (n + 1) / 2 = n / 2 + 1 by omega]
        have hnodes : tNodes P T N n s = tri s.z₁ s.z₂ s.x := by
          unfold tNodes
          rw [if_neg hne, if_neg hpar]
        have hnext : ∀ data, tNext P T N n s data = stepB P (n / 2) s data := fun data => by
          unfold tNext
          rw [if_neg hne, if_neg hpar]
        rw [hnext, hnodes]
        exact stepB_spec P hε hκ0 hκ1 hr hN3 f hI')
    (2 * T)
  set sT := traj (fun _ => N) init (tNodes P T N) (tNext P T N) f (2 * T) with hsT
  have hB : Base P a₀ (fun i => a₀ i + P.r) f K T sT := by
    have h := hinv le_rfl
    rwa [if_pos (by omega), show 2 * T / 2 = T by omega] at h
  obtain ⟨hside, hx, hsub, hbd⟩ := hB
  have hrun : (trisectAlg P T N init).run f () =
      pick (hyperrectangle sT.a sT.b)
        (penalizedModel (P.tmodel sT.x fun i => f (P.tnodes sT.x i)) sT.x P.ε) sT.x := by
    unfold trisectAlg
    rw [run_eq]
    show (tNext P T N (2 * T) sT (fun i => f (tNodes P T N (2 * T) sT i))).x = _
    unfold tNext tNodes
    rw [if_pos rfl, if_pos rfl]
    show pick (hyperrectangle sT.a sT.b)
      (penalizedModel (P.tmodel sT.x (unpad (fun i : Fin N => f (pad (P.tnodes sT.x) sT.x i))))
        sT.x P.ε) sT.x = _
    rw [unpad_pad hN0]
  have hsideM : ∀ i : Fin (k + 1), sT.b i - sT.a i = P.r * (2 / 3 : ℝ) ^ M := fun i => by
    rw [hside i, hT, lvl_mul (Nat.succ_pos k)]
  have hρ0 : 0 ≤ P.r * (2 / 3 : ℝ) ^ M := by positivity
  have hball : hyperrectangle sT.a sT.b ⊆
      closedBall sT.x (((k + 1 : ℕ) : ℝ) * (P.r * (2 / 3 : ℝ) ^ M)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    exact box_norm_le hρ0 (fun i => (hsideM i).le) hy hx
  obtain ⟨hPm, hgrad⟩ := hterm sT.x f hf
  set Pm := P.tmodel sT.x fun i => f (P.tnodes sT.x i) with hPmdef
  have hcont : Continuous (penalizedModel Pm sT.x P.ε) := by
    have hPc := hPm.continuous
    show Continuous fun y => Pm y - Pm sT.x + 3 * P.ε / 4 * ‖y - sT.x‖
    fun_prop
  obtain ⟨z, hz, hzmin⟩ := (box_compact sT.a sT.b).exists_isMinOn ⟨sT.x, hx⟩ hcont.continuousOn
  obtain ⟨hpk1, hpk2⟩ := pick_spec (Q := hyperrectangle sT.a sT.b)
    (Ψ := penalizedModel Pm sT.x P.ε) (x := sT.x) ⟨z, hz, fun y hy => isMinOn_iff.mp hzmin y hy⟩
  refine ⟨hyperrectangle sT.a sT.b, sT.x, Pm, ⟨sT.x, hx⟩, box_compact _ _, box_convex _ _, hsub,
    hx, hPm, fun y hy => hgrad y (hball hy), ?_, ?_, fun y hy => ?_⟩
  · rw [hrun]
    exact hpk1
  · rw [hrun]
    exact hpk2
  · have h := hbd y hy
    have hη := (eta_bounds P hε hκ0 hκ1 T).2
    unfold trapFn at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hη) (norm_nonneg (y - sT.x))]

end HOTrap.Trisection

namespace HOTrap.Trisection

open Set Metric HOTrap HOTrap.Supplement

variable {k N₁ n₀ : ℕ}

/-! ### Constants -/

/-- The factor by which the reconstruction scale `ρ^(ν-1)` decreases when all sides are cut. -/
noncomputable def alphaC (ν : ℝ) : ℝ := (2 / 3 : ℝ) ^ (ν - 1)

theorem alphaC_pos (ν : ℝ) : 0 < alphaC ν := Real.rpow_pos_of_pos (by norm_num) _

theorem alphaC_lt_one {ν : ℝ} (hν : 1 < ν) : alphaC ν < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

theorem pow_rpow_alpha (ν : ℝ) (m : ℕ) : ((2 / 3 : ℝ) ^ m) ^ (ν - 1) = alphaC ν ^ m := by
  unfold alphaC
  rw [← Real.rpow_natCast (2 / 3) m, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The decay of the increments of the trapping parameter per iteration. -/
noncomputable def kappaC (k : ℕ) (ν : ℝ) : ℝ := 1 - (1 - alphaC ν) / ((k : ℝ) + 1)

theorem kappaC_pos (k : ℕ) (ν : ℝ) : 0 < kappaC k ν := by
  have h1 := alphaC_pos ν
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (1 - alphaC ν) / ((k : ℝ) + 1) < 1 := by
    rw [div_lt_one hk]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  unfold kappaC
  linarith

theorem kappaC_lt_one (k : ℕ) {ν : ℝ} (hν : 1 < ν) : kappaC k ν < 1 := by
  have h1 := alphaC_lt_one hν
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : 0 < (1 - alphaC ν) / ((k : ℝ) + 1) := div_pos (by linarith) hk
  unfold kappaC
  linarith

/-- Bernoulli's inequality: `k + 1` iterations decrease the increments by at most `α`. -/
theorem alphaC_le_kappaC_pow (k : ℕ) (ν : ℝ) :
    alphaC ν ≤ kappaC k ν ^ (k + 1) := by
  have h1 := alphaC_pos ν
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (1 - alphaC ν) / ((k : ℝ) + 1) < 1 := by
    rw [div_lt_one hk]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h3 := one_add_mul_le_pow (a := -((1 - alphaC ν) / ((k : ℝ) + 1))) (by linarith) (k + 1)
  have e1 : 1 + ((k + 1 : ℕ) : ℝ) * -((1 - alphaC ν) / ((k : ℝ) + 1)) = alphaC ν := by
    push_cast
    field_simp
    ring
  have e2 : 1 + -((1 - alphaC ν) / ((k : ℝ) + 1)) = kappaC k ν := by
    unfold kappaC
    ring
  rw [e1, e2] at h3
  exact h3

/-! ### The number of levels -/

/-- A number of levels `M` with `A α^M ≤ ε^s` that grows like `log (1 / ε)`. -/
theorem exists_level {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {A : ℝ} (hA : 0 ≤ A) {s : ℝ}
    (hs : 0 < s) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, A * α ^ M ≤ ε ^ s ∧
      (M : ℝ) ≤ C' * (1 + max 0 (Real.log (1 / ε))) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · refine ⟨1, one_pos, fun ε hε => ⟨0, ?_, ?_⟩⟩
    · rw [← hA0, zero_mul]
      exact Real.rpow_nonneg hε.le _
    · rw [Nat.cast_zero, one_mul]
      linarith [le_max_left (0 : ℝ) (Real.log (1 / ε))]
  · have hℓ : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
    set ℓ := Real.log (1 / α) with hℓdef
    have hlogα : Real.log α = -ℓ := by rw [hℓdef, one_div, Real.log_inv, neg_neg]
    refine ⟨1 + (|Real.log A| + s) / ℓ, by positivity, fun ε hε => ?_⟩
    set mx := max 0 (Real.log (1 / ε)) with hmx
    have hmx0 : 0 ≤ mx := le_max_left _ _
    have hlogε : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    set x := (Real.log A + s * Real.log (1 / ε)) / ℓ with hx
    refine ⟨⌈x⌉₊, ?_, ?_⟩
    · have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have h2 : Real.log A + s * Real.log (1 / ε) ≤ (⌈x⌉₊ : ℝ) * ℓ := by
        rw [hx, div_le_iff₀ hℓ] at h1
        exact h1
      have h3 : Real.log (A * α ^ ⌈x⌉₊) ≤ Real.log (ε ^ s) := by
        rw [Real.log_mul hApos.ne' (pow_pos hα0 _).ne', Real.log_pow, hlogα, Real.log_rpow hε]
        rw [hlogε] at h2
        linarith
      exact (Real.log_le_log_iff (mul_pos hApos (pow_pos hα0 _)) (Real.rpow_pos_of_pos hε s)).mp h3
    · by_cases hx0 : x ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hx0, Nat.cast_zero]
        positivity
      · rw [not_le] at hx0
        have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
        have h3 : Real.log A ≤ |Real.log A| := le_abs_self _
        have h4 : Real.log (1 / ε) ≤ mx := le_max_right _ _
        have h5 : 0 ≤ |Real.log A| := abs_nonneg _
        have h2 : x ≤ (|Real.log A| + s) * (1 + mx) / ℓ :=
          div_le_div_of_nonneg_right
            (by nlinarith [mul_le_mul_of_nonneg_left h4 hs.le, mul_nonneg h5 hmx0]) hℓ.le
        have e : (1 + (|Real.log A| + s) / ℓ) * (1 + mx) =
            (|Real.log A| + s) * (1 + mx) / ℓ + 1 + mx := by
          field_simp
          ring
        rw [e]
        linarith

/-! ### The number of nodes -/

/-- The quantity governing the number of nodes on a separator is bounded along the schedule. -/
theorem count_le {ν L : ℝ} (hL : 0 ≤ L) (P : Params k N₁ n₀) (hε : 0 < P.ε) (hκ0 : 0 < P.κ)
    (hκ1 : P.κ < 1) (hr : 0 < P.r) (hκ : alphaC ν ≤ P.κ ^ (k + 1)) (t : ℕ) :
    L * side P t ^ ν / acc P t ≤ 48 * L * P.r ^ (ν - 1) / (P.ε * (1 - P.κ) * alphaC ν) := by
  have hα := alphaC_pos ν
  set m := t / (k + 1) with hm
  have hs : 0 < side P t := side_pos P hr t
  have h1κ : 0 < 1 - P.κ := by linarith
  have hκt : 0 < P.κ ^ t := pow_pos hκ0 t
  have hrp : 0 ≤ P.r ^ (ν - 1) := Real.rpow_nonneg hr.le _
  have e1 : side P t ^ ν = side P t ^ (ν - 1) * side P t := by
    rw [Real.rpow_sub_one hs.ne']
    field_simp
  have e2 : side P t ^ (ν - 1) = P.r ^ (ν - 1) * alphaC ν ^ m := by
    unfold side
    rw [Real.mul_rpow hr.le (by positivity), pow_rpow_alpha]
  have e3 : L * side P t ^ ν / acc P t =
      48 * L * P.r ^ (ν - 1) * alphaC ν ^ m / (P.ε * (1 - P.κ) * P.κ ^ t) := by
    rw [e1, e2]
    unfold acc incr
    have hs' := hs.ne'
    have h1κ' := h1κ.ne'
    have hε' := hε.ne'
    have hκt' := hκt.ne'
    field_simp
    ring
  have hlt : t < (k + 1) * (m + 1) := Nat.lt_mul_div_succ t (Nat.succ_pos k)
  have h4 : alphaC ν ^ (m + 1) ≤ P.κ ^ t := by
    calc alphaC ν ^ (m + 1) ≤ (P.κ ^ (k + 1)) ^ (m + 1) := pow_le_pow_left₀ hα.le hκ _
      _ = P.κ ^ ((k + 1) * (m + 1)) := (pow_mul _ _ _).symm
      _ ≤ P.κ ^ t := pow_le_pow_of_le_one hκ0.le hκ1.le hlt.le
  rw [e3]
  have hnum : 0 ≤ 48 * L * P.r ^ (ν - 1) * alphaC ν ^ m := by positivity
  calc 48 * L * P.r ^ (ν - 1) * alphaC ν ^ m / (P.ε * (1 - P.κ) * P.κ ^ t)
      ≤ 48 * L * P.r ^ (ν - 1) * alphaC ν ^ m / (P.ε * (1 - P.κ) * alphaC ν ^ (m + 1)) :=
        div_le_div_of_nonneg_left hnum (by positivity)
          (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = 48 * L * P.r ^ (ν - 1) / (P.ε * (1 - P.κ) * alphaC ν) := by
        rw [pow_succ, div_eq_div_iff (by positivity) (by positivity)]
        ring

theorem max_one_mul_le {a b : ℝ} (hb : 0 ≤ b) :
    max 1 (a * b) ≤ max 1 a * max 1 b := by
  have h1 : (1 : ℝ) ≤ max 1 a := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 b := le_max_left _ _
  have h3 : a ≤ max 1 a := le_max_right _ _
  have h4 : b ≤ max 1 b := le_max_right _ _
  refine max_le ?_ ?_
  · nlinarith
  · exact mul_le_mul h3 h4 hb (by linarith)

/-- The batch size in terms of the accuracy. -/
theorem batch_le {C₁ A W G : ℝ} (hC₁ : 0 ≤ C₁) (hW : 0 ≤ W) (hG : G ≤ A * W)
    (n₀ : ℕ) :
    ((2 * ⌈C₁ * max 1 G⌉₊ + 3 + n₀ : ℕ) : ℝ) ≤ (2 * C₁ * max 1 A + 5 + n₀) * max 1 W := by
  have h1 : max 1 G ≤ max 1 A * max 1 W := (max_le_max le_rfl hG).trans (max_one_mul_le hW)
  have h0 : 0 ≤ C₁ * max 1 G := mul_nonneg hC₁ (le_trans zero_le_one (le_max_left _ _))
  have h2 : (⌈C₁ * max 1 G⌉₊ : ℝ) < C₁ * max 1 G + 1 := Nat.ceil_lt_add_one h0
  have h3 : (1 : ℝ) ≤ max 1 W := le_max_left _ _
  have h5 : C₁ * max 1 G ≤ C₁ * (max 1 A * max 1 W) := mul_le_mul_of_nonneg_left h1 hC₁
  have h6 : (0 : ℝ) ≤ (5 + (n₀ : ℝ)) * (max 1 W - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h3)
  push_cast
  nlinarith

/-- The bound for the quantity governing the number of nodes. -/
noncomputable def Ybound (k : ℕ) (ν L r ε : ℝ) : ℝ :=
  48 * L * r ^ (ν - 1) / (ε * (1 - kappaC k ν) * alphaC ν)

/-- `(Y / ε^s)^e = Y^e ε^(-(s e))`. -/
theorem div_rpow_eps {Y ε : ℝ} (hY : 0 ≤ Y) (hε : 0 < ε) (s e : ℝ) :
    (Y / ε ^ s) ^ e = Y ^ e * ε ^ (-(s * e)) := by
  rw [Real.div_rpow hY (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le, Real.rpow_neg hε.le,
    div_eq_mul_inv]

/-! ### The algorithm -/

/-- **The trisection algorithm with its guarantee.** -/
theorem trap_alg (hk : 1 ≤ k) {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∀ M : ℕ,
      gradConst p β * L * (((k + 1 : ℕ) : ℝ) * (r * (2 / 3 : ℝ) ^ M)) ^ ((p : ℝ) + β - 1) ≤
        ε / 8 →
      ∀ (a₀ : Fin (k + 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin (k + 1))),
        x₀ ∈ hyperrectangle a₀ (fun i => a₀ i + r) →
        ∃ A : StrictBatchAlg (k + 1) ℝ Unit,
          A.rounds = 2 * ((k + 1) * M) + 1 ∧
          (∀ n, A.batch n = 2 * ⌈C₁ * max 1
            (Ybound k ((p : ℝ) + β) L r ε ^ ((k : ℝ) / ((p : ℝ) + β)))⌉₊ + 3 +
              (k + 1 + p).choose p) ∧
          ∀ f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, HolderClass p β L f →
          ∀ K : Set (EuclideanSpace ℝ (Fin (k + 1))),
            (∀ y ∈ relBd K (hyperrectangle a₀ (fun i => a₀ i + r)),
              0 < trapFn f x₀ (ε / 4) y) →
            ∃ (R : Set (EuclideanSpace ℝ (Fin (k + 1)))) (x : EuclideanSpace ℝ (Fin (k + 1)))
              (Pm : EuclideanSpace ℝ (Fin (k + 1)) → ℝ),
              R.Nonempty ∧ IsCompact R ∧ Convex ℝ R ∧
              R ⊆ hyperrectangle a₀ (fun i => a₀ i + r) ∧ x ∈ R ∧ ContDiff ℝ 1 Pm ∧
              (∀ y ∈ R, ‖gradient Pm y - gradient f y‖ ≤ ε / 8) ∧ A.run f () ∈ R ∧
              (∀ y ∈ R, penalizedModel Pm x ε (A.run f ()) ≤ penalizedModel Pm x ε y) ∧
              ∀ y ∈ relBd K R, 0 < trapFn f x (ε / 2) y := by
  obtain ⟨C₁, hC₁, hpkg⟩ := sep_package hk hp hβ0 hβ1
  refine ⟨C₁, hC₁, fun L hL ε hε r hr M hacc a₀ x₀ hx₀ => ?_⟩
  have hν1 : (1 : ℝ) < (p : ℝ) + β := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hκ0 := kappaC_pos k ((p : ℝ) + β)
  have hκ1 := kappaC_lt_one k hν1
  choose sepNodes sepSel hsep using
    fun (N : ℕ) (a b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (c δ : ℝ) => hpkg L hL N a b j c δ
  have hρT : 0 < ((k + 1 : ℕ) : ℝ) * (r * (2 / 3 : ℝ) ^ M) := by positivity
  choose tnodes tmodel hterm using
    fun x : EuclideanSpace ℝ (Fin (k + 1)) => ball_value_package hp hβ0 hβ1 x hρT
  set N₁ : ℕ := ⌈C₁ * max 1
    (Ybound k ((p : ℝ) + β) L r ε ^ ((k : ℝ) / ((p : ℝ) + β)))⌉₊ with hN₁
  set P : Params k N₁ ((k + 1 + p).choose p) :=
    ⟨ε, kappaC k ((p : ℝ) + β), r, sepNodes N₁, sepSel N₁, tnodes, tmodel⟩ with hP
  have hcount : ∀ t < (k + 1) * M,
      C₁ * max 1 ((L * side P t ^ ((p : ℝ) + β) / acc P t) ^ ((k : ℝ) / ((p : ℝ) + β))) ≤
        (N₁ : ℝ) := by
    intro t _
    have h1 : L * side P t ^ ((p : ℝ) + β) / acc P t ≤ Ybound k ((p : ℝ) + β) L r ε :=
      count_le hL P hε hκ0 hκ1 hr (alphaC_le_kappaC_pow k ((p : ℝ) + β)) t
    have h0 : 0 ≤ L * side P t ^ ((p : ℝ) + β) / acc P t :=
      div_nonneg (mul_nonneg hL (Real.rpow_nonneg (side_pos P hr t).le _))
        (acc_pos P hε hκ0 hκ1 hr t).le
    have h2 : (L * side P t ^ ((p : ℝ) + β) / acc P t) ^ ((k : ℝ) / ((p : ℝ) + β)) ≤
        Ybound k ((p : ℝ) + β) L r ε ^ ((k : ℝ) / ((p : ℝ) + β)) :=
      Real.rpow_le_rpow h0 h1 (by positivity)
    exact (mul_le_mul_of_nonneg_left (max_le_max le_rfl h2) hC₁.le).trans (Nat.le_ceil _)
  refine ⟨trisectAlg P ((k + 1) * M) (2 * N₁ + 3 + (k + 1 + p).choose p)
    ⟨a₀, fun i => a₀ i + r, x₀, x₀, x₀⟩, rfl, fun n => rfl, fun f hf K hinit => ?_⟩
  exact trap_loop P hε hκ0 hκ1 hr (hsep N₁) M
    (fun x f hf => ⟨(hterm x L f hL hf).1, fun y hy => ((hterm x L f hL hf).2 y hy).trans hacc⟩)
    hcount (by omega) (by omega) (by omega) a₀ x₀ hx₀ f hf K hinit

/-! ### The parameters of the two regimes -/

/-- The terminal accuracy from the number of levels, for the initial side `16 Δ / ε`. -/
theorem acc_unc {G L Δ ε ν : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (k M : ℕ)
    (hM : 8 * G * L * (16 * ((k + 1 : ℕ) : ℝ) * Δ) ^ (ν - 1) * alphaC ν ^ M ≤ ε ^ ν) :
    G * L * (((k + 1 : ℕ) : ℝ) * (16 * Δ / ε * (2 / 3 : ℝ) ^ M)) ^ (ν - 1) ≤ ε / 8 := by
  have hεp : 0 < ε ^ (ν - 1) := Real.rpow_pos_of_pos hε _
  have eε : ε ^ ν = ε ^ (ν - 1) * ε := by
    rw [Real.rpow_sub_one hε.ne']
    field_simp
  have e1 : ((k + 1 : ℕ) : ℝ) * (16 * Δ / ε * (2 / 3 : ℝ) ^ M) =
      16 * ((k + 1 : ℕ) : ℝ) * Δ / ε * (2 / 3 : ℝ) ^ M := by ring
  rw [e1, Real.mul_rpow (by positivity) (by positivity), pow_rpow_alpha,
    Real.div_rpow (by positivity) hε.le]
  calc G * L * ((16 * ((k + 1 : ℕ) : ℝ) * Δ) ^ (ν - 1) / ε ^ (ν - 1) * alphaC ν ^ M)
      = 8 * G * L * (16 * ((k + 1 : ℕ) : ℝ) * Δ) ^ (ν - 1) * alphaC ν ^ M /
          (8 * ε ^ (ν - 1)) := by
        field_simp
    _ ≤ ε ^ ν / (8 * ε ^ (ν - 1)) := div_le_div_of_nonneg_right hM (by positivity)
    _ = ε / 8 := by
        rw [eε]
        field_simp

/-- The terminal accuracy from the number of levels, for the initial side `1`. -/
theorem acc_cube {G L ε ν : ℝ} (k M : ℕ)
    (hM : 8 * G * L * (((k + 1 : ℕ) : ℝ)) ^ (ν - 1) * alphaC ν ^ M ≤ ε) :
    G * L * (((k + 1 : ℕ) : ℝ) * (1 * (2 / 3 : ℝ) ^ M)) ^ (ν - 1) ≤ ε / 8 := by
  rw [one_mul, Real.mul_rpow (by positivity) (by positivity), pow_rpow_alpha]
  linarith

/-- The batch size for the initial side `16 Δ / ε`. -/
theorem batch_unc {C₁ L Δ ε ν : ℝ} (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hν : 1 < ν) (k n₀ : ℕ) :
    ((2 * ⌈C₁ * max 1 (Ybound k ν L (16 * Δ / ε) ε ^ ((k : ℝ) / ν))⌉₊ + 3 + n₀ : ℕ) : ℝ) ≤
      (2 * C₁ * max 1 ((48 * L * (16 * Δ) ^ (ν - 1) /
        ((1 - kappaC k ν) * alphaC ν)) ^ ((k : ℝ) / ν)) + 5 + n₀) * max 1 (ε ^ (-(k : ℝ))) := by
  have hα0 := alphaC_pos ν
  have h1κ : 0 < 1 - kappaC k ν := by linarith [kappaC_lt_one k hν]
  have hν0 : 0 < ν := by linarith
  have hεp : 0 < ε ^ (ν - 1) := Real.rpow_pos_of_pos hε _
  have eε : ε ^ ν = ε ^ (ν - 1) * ε := by
    rw [Real.rpow_sub_one hε.ne']
    field_simp
  have hYu : 0 ≤ 48 * L * (16 * Δ) ^ (ν - 1) / ((1 - kappaC k ν) * alphaC ν) := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 16 * Δ) (ν - 1)
    positivity
  have hYeq : Ybound k ν L (16 * Δ / ε) ε =
      48 * L * (16 * Δ) ^ (ν - 1) / ((1 - kappaC k ν) * alphaC ν) / ε ^ ν := by
    unfold Ybound
    rw [Real.div_rpow (by positivity) hε.le, eε]
    field_simp
  have hGeq : Ybound k ν L (16 * Δ / ε) ε ^ ((k : ℝ) / ν) =
      (48 * L * (16 * Δ) ^ (ν - 1) / ((1 - kappaC k ν) * alphaC ν)) ^ ((k : ℝ) / ν) *
        ε ^ (-(k : ℝ)) := by
    rw [hYeq, div_rpow_eps hYu hε, mul_div_cancel₀ _ hν0.ne']
  exact batch_le hC₁ (Real.rpow_nonneg hε.le _) hGeq.le n₀

/-- The batch size for the initial side `1`. -/
theorem batch_cube {C₁ L ε ν : ℝ} (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hε : 0 < ε) (hν : 1 < ν)
    (k n₀ : ℕ) :
    ((2 * ⌈C₁ * max 1 (Ybound k ν L 1 ε ^ ((k : ℝ) / ν))⌉₊ + 3 + n₀ : ℕ) : ℝ) ≤
      (2 * C₁ * max 1 ((48 * L / ((1 - kappaC k ν) * alphaC ν)) ^ ((k : ℝ) / ν)) + 5 + n₀) *
        max 1 (ε ^ (-(1 * ((k : ℝ) / ν)))) := by
  have hα0 := alphaC_pos ν
  have h1κ : 0 < 1 - kappaC k ν := by linarith [kappaC_lt_one k hν]
  have hYc : 0 ≤ 48 * L / ((1 - kappaC k ν) * alphaC ν) := by positivity
  have hYeq : Ybound k ν L 1 ε = 48 * L / ((1 - kappaC k ν) * alphaC ν) / ε ^ (1 : ℝ) := by
    unfold Ybound
    rw [Real.one_rpow, Real.rpow_one]
    field_simp
  have hGeq : Ybound k ν L 1 ε ^ ((k : ℝ) / ν) =
      (48 * L / ((1 - kappaC k ν) * alphaC ν)) ^ ((k : ℝ) / ν) *
        ε ^ (-(1 * ((k : ℝ) / ν))) := by
    rw [hYeq, div_rpow_eps hYc hε]
  exact batch_le hC₁ (Real.rpow_nonneg hε.le _) hGeq.le n₀

/-- The number of rounds. -/
theorem rounds_le {C' mx : ℝ} (hmx : 0 ≤ mx) (k : ℕ) {M : ℕ} (hM : (M : ℝ) ≤ C' * (1 + mx)) :
    ((2 * ((k + 1) * M) + 1 : ℕ) : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) * C' + 1) * (1 + mx) := by
  have h1 : ((2 * ((k + 1) * M) + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) * M + 1 := by
    push_cast
    ring
  rw [h1]
  have h2 : 2 * ((k + 1 : ℕ) : ℝ) * M ≤ 2 * ((k + 1 : ℕ) : ℝ) * (C' * (1 + mx)) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  nlinarith

/-! ### The unconstrained regime -/

theorem unconstrained_case (hk : 1 ≤ k) {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {L : ℝ} (hL : 0 ≤ L) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ x₀ : EuclideanSpace ℝ (Fin (k + 1)),
      ∃ A : StrictBatchAlg (k + 1) ℝ Unit,
        (∀ n, (A.batch n : ℝ) ≤ C * max 1 (ε ^ (-(k : ℝ)))) ∧
        (A.rounds : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ∧
        ∀ f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, HolderClass p β L f →
          (∀ y, f x₀ - f y ≤ Δ) → ‖gradient f (A.run f ())‖ ≤ ε := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hν1 : (1 : ℝ) < (p : ℝ) + β := by linarith
  have hν0 : (0 : ℝ) < (p : ℝ) + β := by linarith
  have hα0 := alphaC_pos ((p : ℝ) + β)
  have hα1 := alphaC_lt_one hν1
  have hG0 : 0 < gradConst p β := lt_of_lt_of_le one_pos (one_le_gradConst p hβ0)
  obtain ⟨C₁, hC₁, halg⟩ := trap_alg hk hp hβ0 hβ1
  have hAu : 0 ≤ 8 * gradConst p β * L * (16 * ((k + 1 : ℕ) : ℝ) * Δ) ^ ((p : ℝ) + β - 1) := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 16 * ((k + 1 : ℕ) : ℝ) * Δ)
      ((p : ℝ) + β - 1)
    positivity
  obtain ⟨Cu, hCu, hlevu⟩ := exists_level hα0 hα1 hAu hν0
  set n₀ := (k + 1 + p).choose p with hn₀
  set Bu := 2 * C₁ * max 1 ((48 * L * (16 * Δ) ^ ((p : ℝ) + β - 1) /
    ((1 - kappaC k ((p : ℝ) + β)) * alphaC ((p : ℝ) + β))) ^ ((k : ℝ) / ((p : ℝ) + β))) +
      5 + (n₀ : ℝ) with hBu
  have hBu0 : 0 < Bu := by positivity
  set Ru := 2 * ((k + 1 : ℕ) : ℝ) * Cu + 1 with hRu
  have hRu0 : 0 < Ru := by positivity
  refine ⟨Bu + Ru, by positivity, fun ε hε x₀ => ?_⟩
  have hr0 : 0 < 16 * Δ / ε := by positivity
  obtain ⟨M, hM1, hM2⟩ := hlevu ε hε
  have hacc := acc_unc (G := gradConst p β) (L := L) hΔ hε k M hM1
  have hx₀ : x₀ ∈ hyperrectangle (fun i => x₀ i - 16 * Δ / ε / 2)
      (fun i => x₀ i - 16 * Δ / ε / 2 + 16 * Δ / ε) :=
    fun i => ⟨by show x₀ i - 16 * Δ / ε / 2 ≤ x₀ i; linarith,
      by show x₀ i ≤ x₀ i - 16 * Δ / ε / 2 + 16 * Δ / ε; linarith⟩
  obtain ⟨A, hrounds, hbatch, hcorr⟩ :=
    halg L hL ε hε (16 * Δ / ε) hr0 M hacc (fun i => x₀ i - 16 * Δ / ε / 2) x₀ hx₀
  have hmx : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
  refine ⟨A, fun n => ?_, ?_, fun f hf hgap => ?_⟩
  · rw [hbatch n]
    have h1 := batch_unc hC₁.le hL hΔ hε hν1 k n₀
    have h2 : (0 : ℝ) ≤ max 1 (ε ^ (-(k : ℝ))) := le_trans zero_le_one (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) h2)
  · rw [hrounds]
    have h1 := rounds_le hmx k hM2
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · have hinit : ∀ y ∈ relBd univ (hyperrectangle (fun i => x₀ i - 16 * Δ / ε / 2)
        (fun i => x₀ i - 16 * Δ / ε / 2 + 16 * Δ / ε)), 0 < trapFn f x₀ (ε / 4) y := by
      intro y hy
      have hbox : (fun i => x₀ i - 16 * Δ / ε / 2 + 16 * Δ / ε) =
          fun i => x₀ i + 16 * Δ / ε / 2 := by
        funext i
        ring
      rw [hbox] at hy
      have h1 := le_norm_of_mem_relBd hy
      have h2 := hgap y
      have h3 : ε / 4 * (16 * Δ / ε / 2) = 2 * Δ := by
        field_simp
        ring
      have h4 : ε / 4 * (16 * Δ / ε / 2) ≤ ε / 4 * ‖y - x₀‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      unfold trapFn
      linarith
    obtain ⟨R, x, Pm, hRne, hRc, hRv, -, hxR, hPm, hgrad, hzR, hzmin, hbd⟩ :=
      hcorr f hf univ hinit
    have h39 := HOTrap.lemma_3_9 R hRne hRc hRv x hxR ε hε f Pm
      (ckNear_of_contDiff (contDiff_one_of_class hp hf) R) (ckNear_of_contDiff hPm R) hgrad
      _ hzR hzmin
    exact (h39.1 fun y hy => hbd y (frontier_subset_relBd hRc.isClosed hy)).2

/-! ### The cube -/

theorem cube_case (hk : 1 ≤ k) {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ A : StrictBatchAlg (k + 1) ℝ Unit,
        (∀ n, (A.batch n : ℝ) ≤ C * max 1 (ε ^ (-(1 * ((k : ℝ) / ((p : ℝ) + β)))))) ∧
        (A.rounds : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ∧
        ∀ f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ, HolderClass p β L f →
          A.run f () ∈ GeomDRSub.cube (k + 1) ∧
            ∀ γ : ℝ, 0 < γ → ‖projGrad f γ (A.run f ())‖ ≤ ε := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hν1 : (1 : ℝ) < (p : ℝ) + β := by linarith
  have hα0 := alphaC_pos ((p : ℝ) + β)
  have hα1 := alphaC_lt_one hν1
  have hG0 : 0 < gradConst p β := lt_of_lt_of_le one_pos (one_le_gradConst p hβ0)
  have hdR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨C₁, hC₁, halg⟩ := trap_alg hk hp hβ0 hβ1
  have hAc : 0 ≤ 8 * gradConst p β * L * (((k + 1 : ℕ) : ℝ)) ^ ((p : ℝ) + β - 1) := by
    have := Real.rpow_nonneg hdR.le ((p : ℝ) + β - 1)
    positivity
  obtain ⟨Cc, hCc, hlevc⟩ := exists_level hα0 hα1 hAc one_pos
  set n₀ := (k + 1 + p).choose p with hn₀
  set Bc := 2 * C₁ * max 1 ((48 * L / ((1 - kappaC k ((p : ℝ) + β)) *
    alphaC ((p : ℝ) + β))) ^ ((k : ℝ) / ((p : ℝ) + β))) + 5 + (n₀ : ℝ) with hBc
  have hBc0 : 0 < Bc := by positivity
  set Rc := 2 * ((k + 1 : ℕ) : ℝ) * Cc + 1 with hRc
  have hRc0 : 0 < Rc := by positivity
  refine ⟨Bc + Rc, by positivity, fun ε hε => ?_⟩
  obtain ⟨M, hM1, hM2⟩ := hlevc ε hε
  rw [Real.rpow_one] at hM1
  have hacc := acc_cube (G := gradConst p β) (L := L) k M hM1
  have hx₀ : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈
      hyperrectangle (fun _ : Fin (k + 1) => (0 : ℝ)) (fun _ => (0 : ℝ) + 1) :=
    fun i => ⟨by show (0 : ℝ) ≤ (0 : ℝ); exact le_rfl, by show (0 : ℝ) ≤ 0 + 1; norm_num⟩
  obtain ⟨A, hrounds, hbatch, hcorr⟩ :=
    halg L hL ε hε 1 one_pos M hacc (fun _ => 0) 0 hx₀
  have hcube : hyperrectangle (fun _ : Fin (k + 1) => (0 : ℝ)) (fun _ => (0 : ℝ) + 1) =
      GeomDRSub.cube (k + 1) := by
    ext y
    show (∀ i, (0 : ℝ) ≤ y i ∧ y i ≤ 0 + 1) ↔ (∀ i, 0 ≤ y i ∧ y i ≤ 1)
    simp only [zero_add]
  have hmx : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
  refine ⟨A, fun n => ?_, ?_, fun f hf => ?_⟩
  · rw [hbatch n]
    have h1 := batch_cube hC₁.le hL hε hν1 k n₀
    have h2 : (0 : ℝ) ≤ max 1 (ε ^ (-(1 * ((k : ℝ) / ((p : ℝ) + β))))) :=
      le_trans zero_le_one (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) h2)
  · rw [hrounds]
    have h1 := rounds_le hmx k hM2
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · have hinit : ∀ y ∈ relBd (GeomDRSub.cube (k + 1))
        (hyperrectangle (fun _ : Fin (k + 1) => (0 : ℝ)) (fun _ => (0 : ℝ) + 1)),
        0 < trapFn f 0 (ε / 4) y := by
      intro y hy
      rw [hcube, relBd_self] at hy
      exact ((Set.mem_empty_iff_false y).mp hy).elim
    obtain ⟨R, x, Pm, hRne, hRc', hRv, hRsub, hxR, hPm, hgrad, hzR, hzmin, hbd⟩ :=
      hcorr f hf (GeomDRSub.cube (k + 1)) hinit
    have hRcube : R ⊆ GeomDRSub.cube (k + 1) := by
      rw [← hcube]
      exact hRsub
    have h39 := HOTrap.lemma_3_9 R hRne hRc' hRv x hxR ε hε f Pm
      (ckNear_of_contDiff (contDiff_one_of_class hp hf) R) (ckNear_of_contDiff hPm R) hgrad
      _ hzR hzmin
    obtain ⟨hzint, hzg⟩ := h39.2 hRcube fun y hy => hbd y (cubeBoundary_subset_relBd R hy)
    exact ⟨hRcube hzint.1, hzg⟩

end HOTrap.Trisection

open HOTrap HOTrap.Supplement HOTrap.Trisection

theorem solution (d p : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (β L Δ γ ν : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hν : ν = (p : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      (∀ x₀ : EuclideanSpace ℝ (Fin d),
        ∃ A : StrictBatchAlg d ℝ Unit,
          (∀ r < A.rounds,
            (A.batch r : ℝ) ≤ C * max 1 (Real.rpow ε (-((d : ℝ) - 1)))) ∧
          (A.rounds : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ∧
          ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
            (∀ x, 0 ≤ f x) → (∀ y, f x₀ - f y ≤ Δ) →
            ‖gradient f (A.run f ())‖ ≤ ε) ∧
      (∃ A : StrictBatchAlg d ℝ Unit,
        (∀ r < A.rounds,
          (A.batch r : ℝ) ≤
            C * max 1 (Real.rpow ε (-(((d : ℝ) - 1) / ν)))) ∧
        (A.rounds : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ∧
        ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, HOTrap.HolderClass p β L f →
          A.run f () ∈ GeomDRSub.cube d ∧ ‖HOTrap.projGrad f γ (A.run f ())‖ ≤ ε) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  subst hν
  obtain ⟨Cu, hCu, hU⟩ := unconstrained_case hk hp hβ0 hβ1 hL hΔ
  obtain ⟨Cc, hCc, hQ⟩ := cube_case hk hp hβ0 hβ1 hL
  have hexp1 : -(((k + 1 : ℕ) : ℝ) - 1) = -(k : ℝ) := by
    push_cast
    ring
  have hexp2 : -((((k + 1 : ℕ) : ℝ) - 1) / ((p : ℝ) + β)) =
      -(1 * ((k : ℝ) / ((p : ℝ) + β))) := by
    push_cast
    ring
  refine ⟨Cu + Cc, by positivity, fun ε hε => ⟨fun x₀ => ?_, ?_⟩⟩
  · obtain ⟨A, hb, hr, hc⟩ := hU ε hε x₀
    have hmx : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
    refine ⟨A, fun n _ => ?_, ?_, fun f hf _ hgap => hc f hf hgap⟩
    · show (A.batch n : ℝ) ≤ (Cu + Cc) * max 1 (ε ^ (-(((k + 1 : ℕ) : ℝ) - 1)))
      rw [hexp1]
      exact (hb n).trans (mul_le_mul_of_nonneg_right (by linarith)
        (le_trans zero_le_one (le_max_left _ _)))
    · exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · obtain ⟨A, hb, hr, hc⟩ := hQ ε hε
    have hmx : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
    refine ⟨A, fun n _ => ?_, ?_, fun f hf => ⟨(hc f hf).1, (hc f hf).2 γ hγ⟩⟩
    · show (A.batch n : ℝ) ≤
        (Cu + Cc) * max 1 (ε ^ (-((((k + 1 : ℕ) : ℝ) - 1) / ((p : ℝ) + β))))
      rw [hexp2]
      exact (hb n).trans (mul_le_mul_of_nonneg_right (by linarith)
        (le_trans zero_le_one (le_max_left _ _)))
    · exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
