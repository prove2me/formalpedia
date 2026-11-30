-- Prove2me | solution 1 for SampQueryLB.WarmSLC.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T00:14:51.051818+00:00
-- url     : https://prove2.me/submissions/72428be0-7af7-43f1-bbae-0a1a01ac0d5c

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_f2.hex_e5.Def_SampQueryLB_WarmSLC_Measurement

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Gauss.TwoProj
  P2M.SampQueryLB.Gauss.Split
  P2M.SampQueryLB.Gauss.Run
  P2M.SampQueryLB.Gauss.Seq
  P2M.SampQueryLB.Gauss.SeqInd
  P2M.SampQueryLB.Gauss.OneDim
  P2M.SampQueryLB.Gauss.Core
  P2M.SampQueryLB.Gauss.Joint
  P2M.SampQueryLB.Theorem3
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Gauss.TwoProj ====================

section

/-!
# Two subspaces at a positive angle

Linear algebra behind the Gaussian decoupling theorem (Zhou, Suzuki, arXiv:2611.05813, §3.3,
Fact 1, p. 20). Let `L`, `F` be subspaces of a finite-dimensional Euclidean space with
`‖P_L P_F‖ ≤ ρ`. Then

* `|⟨x, y⟩| ≤ ρ ‖x‖ ‖y‖` for `x ∈ L`, `y ∈ F`;
* `(1 − ρ)(‖x‖² + ‖y‖²) ≤ ‖x ± y‖²` for `x ∈ L`, `y ∈ F`;
* `‖P_L w‖² + ‖P_F w‖² ≤ (1 + ρ) ‖w‖²` for every `w`;
* `L ⊓ F = ⊥` when `ρ < 1`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L F : Submodule ℝ E} {ρ : ℝ}

lemma abs_inner_le_of_sep (h : ‖L.starProjection ∘L F.starProjection‖ ≤ ρ) {x y : E}
    (hx : x ∈ L) (hy : y ∈ F) : |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖ := by
  have hx' : L.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx
  have hy' : F.starProjection y = y := Submodule.starProjection_eq_self_iff.2 hy
  have e : ⟪x, y⟫ = ⟪x, (L.starProjection ∘L F.starProjection) y⟫ := by
    rw [ContinuousLinearMap.comp_apply, hy', ← Submodule.inner_starProjection_left_eq_right, hx']
  rw [e]
  calc |⟪x, (L.starProjection ∘L F.starProjection) y⟫|
      ≤ ‖x‖ * ‖(L.starProjection ∘L F.starProjection) y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (ρ * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
    _ = ρ * ‖x‖ * ‖y‖ := by ring

lemma sep_nonneg (h : ‖L.starProjection ∘L F.starProjection‖ ≤ ρ) : 0 ≤ ρ :=
  le_trans (norm_nonneg _) h

lemma norm_sub_sq_ge_of_sep (h : ‖L.starProjection ∘L F.starProjection‖ ≤ ρ) {x y : E}
    (hx : x ∈ L) (hy : y ∈ F) : (1 - ρ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x - y‖ ^ 2 := by
  have h1 := abs_le.1 (abs_inner_le_of_sep h hx hy)
  have hρ := sep_nonneg h
  have h2 : 2 * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have h3 : ρ * (2 * (‖x‖ * ‖y‖)) ≤ ρ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hρ
  rw [norm_sub_sq_real]
  nlinarith [h1.2]

lemma norm_add_sq_ge_of_sep (h : ‖L.starProjection ∘L F.starProjection‖ ≤ ρ) {x y : E}
    (hx : x ∈ L) (hy : y ∈ F) : (1 - ρ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 := by
  have h1 := abs_le.1 (abs_inner_le_of_sep h hx hy)
  have hρ := sep_nonneg h
  have h2 : 2 * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have h3 : ρ * (2 * (‖x‖ * ‖y‖)) ≤ ρ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hρ
  rw [norm_add_sq_real]
  nlinarith [h1.1]

lemma inf_eq_bot_of_sep (h : ‖L.starProjection ∘L F.starProjection‖ ≤ ρ) (hρ : ρ < 1) :
    L ⊓ F = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 := abs_inner_le_of_sep h hx.1 hx.2
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- `‖P_L w‖² + ‖P_F w‖² ≤ (1 + ρ) ‖w‖²`. -/
lemma norm_sq_proj_add_le_of_sep (h : ‖L.starProjection ∘L F.starProjection‖ ≤ ρ) (w : E) :
    ‖L.starProjection w‖ ^ 2 + ‖F.starProjection w‖ ^ 2 ≤ (1 + ρ) * ‖w‖ ^ 2 := by
  have hρ := sep_nonneg h
  set x := L.starProjection w with hxdef
  set y := F.starProjection w with hydef
  have hxL : x ∈ L := Submodule.starProjection_apply_mem L w
  have hyF : y ∈ F := Submodule.starProjection_apply_mem F w
  have hwx : ⟪w, x⟫ = ‖x‖ ^ 2 := by
    have h1 : ⟪x, x⟫ = ⟪w, L.starProjection x⟫ :=
      Submodule.inner_starProjection_left_eq_right L w x
    rw [Submodule.starProjection_eq_self_iff.2 hxL] at h1
    rw [← h1, real_inner_self_eq_norm_sq]
  have hwy : ⟪w, y⟫ = ‖y‖ ^ 2 := by
    have h1 : ⟪y, y⟫ = ⟪w, F.starProjection y⟫ :=
      Submodule.inner_starProjection_left_eq_right F w y
    rw [Submodule.starProjection_eq_self_iff.2 hyF] at h1
    rw [← h1, real_inner_self_eq_norm_sq]
  set s := ‖x‖ ^ 2 + ‖y‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : s = ⟪w, x + y⟫ := by rw [inner_add_right, hwx, hwy]
  have h2 : s ≤ ‖w‖ * ‖x + y‖ := by rw [h1]; exact real_inner_le_norm _ _
  have h3 : ‖x + y‖ ^ 2 ≤ (1 + ρ) * s := by
    have h4 := abs_le.1 (abs_inner_le_of_sep h hxL hyF)
    have h5 : 2 * (‖x‖ * ‖y‖) ≤ s := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h6 : ρ * (2 * (‖x‖ * ‖y‖)) ≤ ρ * s := mul_le_mul_of_nonneg_left h5 hρ
    rw [norm_add_sq_real]
    nlinarith [h4.2]
  have h4 : s ^ 2 ≤ ‖w‖ ^ 2 * ((1 + ρ) * s) := by
    calc s ^ 2 ≤ (‖w‖ * ‖x + y‖) ^ 2 := pow_le_pow_left₀ hs0 h2 2
      _ = ‖w‖ ^ 2 * ‖x + y‖ ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 * ((1 + ρ) * s) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · rw [← h0]; positivity
  · have h5 : s * s ≤ (1 + ρ) * ‖w‖ ^ 2 * s := by nlinarith
    exact le_of_mul_le_mul_right h5 hpos

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Split ====================

section

/-!
# Splitting off one coordinate of a standard Gaussian

For a unit vector `e` of a finite-dimensional Euclidean space `E` and `G ∼ N(0, I_E)`, the
coordinate `⟨e, G⟩` is `N(0, 1)` and independent of the rest `G − ⟨e, G⟩ e`. This is the one-step
form of the Gaussian conditioning lemma (Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4, p. 17).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma cov_inner_stdGaussian (x y : E) :
    cov[fun u : E => ⟪x, u⟫, fun u : E => ⟪y, u⟫; stdGaussian E] = ⟪x, y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply]

/-- The coordinate along a unit vector and the orthogonal remainder, as one linear map. -/
noncomputable def splitMap (e : E) : E →L[ℝ] ℝ × E :=
  (innerSL ℝ e).prod (ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma splitMap_apply (e G : E) : splitMap e G = (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
  simp [splitMap, innerSL_apply_apply]

theorem stdGaussian_split (e : E) (he : ‖e‖ = 1) :
    (stdGaussian E).map (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) =
      (gaussianReal 0 1).prod ((stdGaussian E).map (fun G : E => G - ⟪e, G⟫ • e)) := by
  have hpair : HasGaussianLaw (fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) (stdGaussian E) := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (splitMap e)
    simpa using h
  have hind : IndepFun (fun G : E => ⟪e, G⟫) (fun G : E => G - ⟪e, G⟫ • e) (stdGaussian E) := by
    refine hpair.indepFun_of_covariance_inner fun x y => ?_
    have h1 : (fun G : E => ⟪x, ⟪e, G⟫⟫) = fun G : E => ⟪x • e, G⟫ := by
      funext G
      rw [real_inner_smul_left]
      simp [mul_comm]
    have h2 : (fun G : E => ⟪y, G - ⟪e, G⟫ • e⟫) = fun G : E => ⟪y - ⟪y, e⟫ • e, G⟫ := by
      funext G
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [h1, h2, cov_inner_stdGaussian, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      real_inner_comm e y]
    ring
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind
  have hX1 : (stdGaussian E).map (fun G : E => ⟪e, G⟫) = gaussianReal 0 1 := by
    have hfun : (fun G : E => ⟪e, G⟫) = ⇑(innerSL ℝ e) := by
      funext G; rw [innerSL_apply_apply]
    have hgl : HasGaussianLaw (⇑(innerSL ℝ e)) (stdGaussian E) := by
      rw [← hfun]; exact hpair.fst
    rw [hfun, hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  rw [hmap, hX1]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Run ====================

section

/-!
# The measurement record, one scalar at a time

Zhou, Suzuki, arXiv:2611.05813, §3.1 and the setup of the proof of Theorem 3 (p. 19): the entries
of a `q`-round record are listed in order (round by round) and filled in one at a time. Because the
batch and the label of round `k` depend only on the rounds before `k`, the sequential run
`run … (allIdx q m) 0` is the record `MeasProcess.record` of the platform definition, which is
defined as the `q`-th iterate of one synchronous round of measurements.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The index of a scalar measurement: round `k`, position `b` in the batch. -/
abbrev Idx (q : ℕ) (m : Fin q → ℕ) := Σ k : Fin q, Fin (m k)

/-- All indices, round by round. -/
def allIdx (q : ℕ) (m : Fin q → ℕ) : List (Idx q m) :=
  (List.finRange q).flatMap fun k => (List.finRange (m k)).map fun b => (⟨k, b⟩ : Idx q m)

/-- A record with one entry replaced. -/
def upd (z : Rec q m) (i : Idx q m) (x : ℝ) : Rec q m :=
  Function.update z i.1 (Function.update (z i.1) i.2 x)

lemma upd_self (z : Rec q m) (i : Idx q m) (x : ℝ) : upd z i x i.1 i.2 = x := by
  simp [upd]

lemma upd_row_of_ne (z : Rec q m) (i : Idx q m) (x : ℝ) {k : Fin q} (h : k ≠ i.1) :
    upd z i x k = z k := by
  simp [upd, Function.update_of_ne h]

lemma upd_of_ne (z : Rec q m) (i j : Idx q m) (x : ℝ) (h : j ≠ i) :
    upd z i x j.1 j.2 = z j.1 j.2 := by
  obtain ⟨k, b⟩ := j
  obtain ⟨k', b'⟩ := i
  by_cases hk : k = k'
  · subst hk
    have hb : b ≠ b' := fun hb => h (by rw [hb])
    simp [upd, Function.update_of_ne hb]
  · simp [upd, Function.update_of_ne hk]

/-- The value measured at index `i` along the record `z`. -/
def entry (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (z : Rec q m) (i : Idx q m) : ℝ :=
  if P.label i.1 (ω, z) then ⟪ξl, P.batch i.1 (ω, z) i.2⟫ else ⟪ξf, P.batch i.1 (ω, z) i.2⟫

lemma step_eq_entry (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (z : Rec q m)
    (k : Fin q) (b : Fin (m k)) :
    P.step ω ξl ξf z k b = entry P ω ξl ξf z ⟨k, b⟩ := rfl

/-- The measured value depends only on the rounds before its own. -/
lemma entry_congr (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) {z z' : Rec q m}
    (i : Idx q m) (h : ∀ j, j < i.1 → z j = z' j) :
    entry P ω ξl ξf z i = entry P ω ξl ξf z' i := by
  unfold entry
  rw [P.label_nonanticipating i.1 ω z z' h, P.batch_nonanticipating i.1 ω z z' h]

/-- The sequential run: the entries listed in `steps` are measured in order. -/
def run (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) : List (Idx q m) → Rec q m → Rec q m
  | [], z => z
  | i :: rest, z => run P ω ξl ξf rest (upd z i (entry P ω ξl ξf z i))

lemma run_of_notMem (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (j : Idx q m) :
    ∀ (steps : List (Idx q m)) (z : Rec q m), j ∉ steps →
      run P ω ξl ξf steps z j.1 j.2 = z j.1 j.2 := by
  intro steps
  induction steps with
  | nil => intro z _; rfl
  | cons i rest ih =>
    intro z hj
    have hji : j ≠ i := fun h => hj (by rw [h]; exact List.mem_cons_self)
    have hjr : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
    rw [run, ih _ hjr, upd_of_ne _ _ _ _ hji]

lemma run_row_of_lt (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) (k : Fin q) :
    ∀ (steps : List (Idx q m)) (z : Rec q m), (∀ i ∈ steps, k ≤ i.1) →
      ∀ j, j < k → run P ω ξl ξf steps z j = z j := by
  intro steps
  induction steps with
  | nil => intro z _ j _; rfl
  | cons i rest ih =>
    intro z hk j hj
    have hji : j ≠ i.1 := ne_of_lt (lt_of_lt_of_le hj (hk i List.mem_cons_self))
    rw [run, ih _ (fun i' hi' => hk i' (List.mem_cons_of_mem _ hi')) j hj,
      upd_row_of_ne _ _ _ hji]

/-- Along a list ordered by rounds and without repetition, every listed entry of the final
record is the value measured along the final record. -/
lemma run_entry (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) :
    ∀ (steps : List (Idx q m)) (z : Rec q m),
      steps.Pairwise (fun i j => i.1 ≤ j.1) → steps.Nodup → ∀ i ∈ steps,
        run P ω ξl ξf steps z i.1 i.2 = entry P ω ξl ξf (run P ω ξl ξf steps z) i := by
  intro steps
  induction steps with
  | nil => intro z _ _ i hi; simp at hi
  | cons i0 rest ih =>
    intro z hpw hnd i hi
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 hi with rfl | hi'
    · have h1 : run P ω ξl ξf (i :: rest) z i.1 i.2 = entry P ω ξl ξf z i := by
        rw [run, run_of_notMem P ω ξl ξf i rest _ hnd.1, upd_self]
      rw [h1]
      apply entry_congr
      intro j hj
      rw [run, run_row_of_lt P ω ξl ξf i.1 rest _ hpw.1 j hj, upd_row_of_ne _ _ _ (ne_of_lt hj)]
    · rw [run]
      exact ih _ hpw.2 hnd.2 i hi'

lemma mem_allIdx (i : Idx q m) : i ∈ allIdx q m := by
  obtain ⟨k, b⟩ := i
  unfold allIdx
  rw [List.mem_flatMap]
  exact ⟨k, List.mem_finRange k, List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩⟩

lemma pairwise_allIdx : (allIdx q m).Pairwise (fun i j => i.1 ≤ j.1) := by
  unfold allIdx
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  · refine (List.pairwise_lt_finRange q).imp ?_
    intro k k' hkk' x hx y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hy
    exact hkk'.le

lemma nodup_allIdx : (allIdx q m).Nodup := by
  unfold allIdx List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    exact (List.nodup_finRange (m k)).map fun b b' h => by
      have := Sigma.mk.inj h
      exact eq_of_heq this.2
  · refine (List.pairwise_lt_finRange q).imp ?_
    intro k k' hkk' x hx y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', _, rfl⟩ := List.mem_map.1 hy
    intro h
    exact (ne_of_lt hkk') (Sigma.mk.inj h).1

/-- The record of the platform definition is the sequential run over all indices. -/
theorem record_eq_run (P : MeasProcess E O q m) (ω : O) (ξl ξf : E) :
    P.record ω ξl ξf = run P ω ξl ξf (allIdx q m) 0 := by
  set r := run P ω ξl ξf (allIdx q m) 0 with hr
  have hfix : P.step ω ξl ξf r = r := by
    funext k b
    rw [step_eq_entry, hr,
      ← run_entry P ω ξl ξf (allIdx q m) 0 pairwise_allIdx nodup_allIdx ⟨k, b⟩ (mem_allIdx _)]
  have hiter : ∀ n : ℕ, ∀ k : Fin q, (k : ℕ) < n → (P.step ω ξl ξf)^[n] 0 k = r k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk
      rw [Function.iterate_succ_apply']
      funext b
      rw [step_eq_entry]
      have h1 : entry P ω ξl ξf ((P.step ω ξl ξf)^[n] 0) ⟨k, b⟩ = entry P ω ξl ξf r ⟨k, b⟩ :=
        entry_congr P ω ξl ξf ⟨k, b⟩ fun j hj => ih j (by
          have : (j : ℕ) < (k : ℕ) := hj
          omega)
      rw [h1, ← step_eq_entry, hfix]
  funext k
  exact hiter q k k.2

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Seq ====================

section

/-!
# Sequential Gaussian conditioning for the shared model

Zhou, Suzuki, arXiv:2611.05813, Lemma 3.4 (Gaussian conditioning, p. 17), in the form used in the
proof of Theorem 3: when `Ξ ∼ N(0, I_E)` is measured one scalar at a time along adaptively chosen
vectors, the law of the record is an iterated integral of one-dimensional Gaussians.

The state after some measurements is a pair `(π, Q)`: `π` is the part of `Ξ` determined so far and
`Q` the orthogonal projection onto the orthogonal complement of the measured vectors, so that
`Ξ = π + Q G` with a fresh `G ∼ N(0, I_E)`. Measuring along `a` gives a value `x ∼ N(⟨π, a⟩, ‖Q a‖²)`
and the new state `(π + ((x − ⟨π, a⟩)/‖Q a‖²) Q a, Q − (Q a)(Q a)ᵀ/‖Q a‖²)`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Orthogonal projections as continuous linear maps -/

/-- `Q` is an orthogonal projection: idempotent and symmetric. -/
structure IsOProj (Q : E →L[ℝ] E) : Prop where
  idem : ∀ x, Q (Q x) = Q x
  symm : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫

/-- Remove the direction `Q a` from the projection `Q`. -/
noncomputable def Qstep (Q : E →L[ℝ] E) (a : E) : E →L[ℝ] E :=
  Q - (‖Q a‖ ^ 2)⁻¹ • (innerSL ℝ (Q a)).smulRight (Q a)

lemma Qstep_apply (Q : E →L[ℝ] E) (a y : E) :
    Qstep Q a y = Q y - ((‖Q a‖ ^ 2)⁻¹ * ⟪Q a, y⟫) • Q a := by
  simp [Qstep, innerSL_apply_apply, smul_smul]

lemma Qstep_of_eq_zero (Q : E →L[ℝ] E) {a : E} (h : Q a = 0) : Qstep Q a = Q := by
  ext y
  rw [Qstep_apply, h, smul_zero, sub_zero]

lemma IsOProj.id : IsOProj (ContinuousLinearMap.id ℝ E) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma IsOProj.step {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) : IsOProj (Qstep Q a) := by
  by_cases hb : Q a = 0
  · rw [Qstep_of_eq_zero Q hb]; exact hQ
  have hn : ‖Q a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  have hQb : Q (Q a) = Q a := hQ.idem a
  constructor
  · intro y
    rw [Qstep_apply, Qstep_apply, map_sub, map_smul, hQ.idem, hQb, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ← hQ.symm (Q a) y, hQb]
    have e : (‖Q a‖ ^ 2)⁻¹ * (⟪Q a, y⟫ - (‖Q a‖ ^ 2)⁻¹ * ⟪Q a, y⟫ * ‖Q a‖ ^ 2) = 0 := by
      field_simp
      ring
    rw [e, zero_smul, sub_zero]
  · intro x y
    rw [Qstep_apply, Qstep_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hQ.symm x y, real_inner_comm (Q a) x]
    ring

/-- The determined part of `Ξ` after measuring the value `x` along `a`. -/
noncomputable def pistep (π : E) (Q : E →L[ℝ] E) (a : E) (x : ℝ) : E :=
  π + ((x - ⟪π, a⟫) / ‖Q a‖ ^ 2) • Q a

lemma pistep_of_eq_zero (π : E) (Q : E →L[ℝ] E) {a : E} (h : Q a = 0) (x : ℝ) :
    pistep π Q a x = π := by
  rw [pistep, h, smul_zero, add_zero]

/-! ## Measurability of the sequential run -/

section Measurability

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

lemma measurable_upd (i : Idx q m) : Measurable fun p : Rec q m × ℝ => upd p.1 i p.2 := by
  unfold upd
  have h1 : Measurable fun p : Rec q m × ℝ => Function.update (p.1 i.1) i.2 p.2 :=
    (measurable_update' (a := i.2)).comp (f := fun p : Rec q m × ℝ => (p.1 i.1, p.2))
      (((measurable_pi_apply i.1).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_update' (a := i.1)).comp
    (f := fun p : Rec q m × ℝ => (p.1, Function.update (p.1 i.1) i.2 p.2))
    (measurable_fst.prodMk h1)

lemma measurable_entry (P : MeasProcess E O q m) (ω : O) (i : Idx q m) :
    Measurable fun p : Rec q m × E × E => entry P ω p.2.1 p.2.2 p.1 i := by
  unfold entry
  have hz : Measurable fun p : Rec q m × E × E => ((ω, p.1) : O × Rec q m) :=
    measurable_const.prodMk measurable_fst
  have hlab : Measurable fun p : Rec q m × E × E => P.label i.1 (ω, p.1) :=
    (P.label_measurable i.1).comp hz
  have hbat : Measurable fun p : Rec q m × E × E => P.batch i.1 (ω, p.1) i.2 :=
    (measurable_pi_apply i.2).comp ((P.batch_measurable i.1).comp hz)
  refine Measurable.ite (measurableSet_eq_fun hlab measurable_const) ?_ ?_
  · exact (measurable_snd.fst).inner hbat
  · exact (measurable_snd.snd).inner hbat

lemma measurable_run (P : MeasProcess E O q m) (ω : O) :
    ∀ steps : List (Idx q m),
      Measurable fun p : Rec q m × E × E => run P ω p.2.1 p.2.2 steps p.1 := by
  intro steps
  induction steps with
  | nil => exact measurable_fst
  | cons i rest ih =>
    have h1 : Measurable fun p : Rec q m × E × E =>
        ((upd p.1 i (entry P ω p.2.1 p.2.2 p.1 i), p.2) : Rec q m × E × E) :=
      ((measurable_upd i).comp (measurable_fst.prodMk (measurable_entry P ω i))).prodMk
        measurable_snd
    exact ih.comp h1

end Measurability

/-! ## The sequential value and the link with the record -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The value of `F` in the shared model, as an iterated integral of one-dimensional Gaussians
over the entries listed in `steps`, started from the record `z` in the state `(π, Q)`. -/
noncomputable def seqSh (P : MeasProcess E O q m) (ω : O) (F : Rec q m → ℝ≥0∞) :
    List (Idx q m) → Rec q m → E → (E →L[ℝ] E) → ℝ≥0∞
  | [], z, _, _ => F z
  | i :: rest, z, π, Q =>
      ∫⁻ x, seqSh P ω F rest (upd z i x) (pistep π Q (P.batch i.1 (ω, z) i.2) x)
          (Qstep Q (P.batch i.1 (ω, z) i.2))
        ∂(gaussianReal ⟪π, P.batch i.1 (ω, z) i.2⟫
          (Real.toNNReal (‖Q (P.batch i.1 (ω, z) i.2)‖ ^ 2)))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma entry_same (P : MeasProcess E O q m) (ω : O) (ξ : E) (z : Rec q m) (i : Idx q m) :
    entry P ω ξ ξ z i = ⟪ξ, P.batch i.1 (ω, z) i.2⟫ := by
  unfold entry
  split_ifs <;> rfl

lemma gaussianReal_affine (μ c : ℝ) :
    (gaussianReal 0 1).map (fun ζ : ℝ => μ + c * ζ) = gaussianReal μ (Real.toNNReal (c ^ 2)) := by
  have h1 : (fun ζ : ℝ => μ + c * ζ) = (fun x : ℝ => μ + x) ∘ (fun ζ : ℝ => c * ζ) := rfl
  rw [h1, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul c),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp [Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- **Sequential Gaussian conditioning.** With `Ξ = π + Q G`, `G ∼ N(0, I_E)` and `Q` an
orthogonal projection, the expectation of `F` along the sequential run is the sequential value. -/
theorem seqSh_eq (P : MeasProcess E O q m) (ω : O) {F : Rec q m → ℝ≥0∞} (hF : Measurable F) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (π : E) (Q : E →L[ℝ] E), IsOProj Q →
      seqSh P ω F steps z π Q =
        ∫⁻ G, F (run P ω (π + Q G) (π + Q G) steps z) ∂stdGaussian E := by
  intro steps
  induction steps with
  | nil =>
    intro z π Q _
    simp [seqSh, run]
  | cons i rest ih =>
    intro z π Q hQ
    obtain ⟨a, ha⟩ : ∃ a : E, a = P.batch i.1 (ω, z) i.2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : E, b = Q a := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ⟪π, a⟫ := ⟨_, rfl⟩
    have hentry : ∀ G : E, entry P ω (π + Q G) (π + Q G) z i = μ + ⟪G, b⟫ := by
      intro G
      rw [entry_same, ← ha, inner_add_left, hQ.symm G a, hμ, hb]
    have hrun : ∀ G : E, run P ω (π + Q G) (π + Q G) (i :: rest) z =
        run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫)) := by
      intro G
      rw [run, hentry G]
    have hLHS : seqSh P ω F (i :: rest) z π Q =
        ∫⁻ x, seqSh P ω F rest (upd z i x) (pistep π Q a x) (Qstep Q a)
          ∂(gaussianReal μ (Real.toNNReal (‖b‖ ^ 2))) := by
      rw [seqSh, ← ha, ← hb, ← hμ]
    rw [hLHS]
    simp_rw [hrun]
    by_cases hb0 : b = 0
    · -- a degenerate step: the value is determined
      have hQa : Q a = 0 := by rw [← hb]; exact hb0
      rw [hb0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
        gaussianReal_zero_var, inner_zero_right, add_zero]
      rw [lintegral_dirac, pistep_of_eq_zero π Q hQa, Qstep_of_eq_zero Q hQa]
      exact ih (upd z i μ) π Q hQ
    · -- a genuine step: split off the coordinate along `e = b / ‖b‖`
      have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb0
      have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
      obtain ⟨e, he⟩ : ∃ e : E, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
      have hen : ‖e‖ = 1 := by
        rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn]
      have hbe : b = ‖b‖ • e := by
        rw [he, smul_smul, mul_inv_cancel₀ hbn, one_smul]
      have hQb : Q b = b := by rw [hb]; exact hQ.idem a
      have hQe : Q e = e := by rw [he, map_smul, hQb]
      obtain ⟨Q', hQ'⟩ : ∃ Q' : E →L[ℝ] E, Q' = Qstep Q a := ⟨_, rfl⟩
      have hQ'proj : IsOProj Q' := by rw [hQ']; exact hQ.step a
      have hQ'app : ∀ y : E, Q' y = Q y - ⟪e, y⟫ • e := by
        intro y
        rw [hQ', Qstep_apply, ← hb]
        have h1 : ((‖b‖ ^ 2)⁻¹ * ⟪b, y⟫) • b = ⟪e, y⟫ • e := by
          rw [he, real_inner_smul_left, smul_smul]
          congr 1
          field_simp
        rw [h1]
      have hQ'e : Q' e = 0 := by
        rw [hQ'app, hQe, real_inner_self_eq_norm_sq, hen]
        simp
      have hinner : ∀ G : E, ⟪G, b⟫ = ‖b‖ * ⟪e, G⟫ := by
        intro G
        rw [real_inner_comm, he, real_inner_smul_left]
        field_simp
      -- the integrand as a function of the split coordinates
      obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ × E → ℝ≥0∞, Ψ = fun p =>
          F (run P ω (π + p.1 • e + Q' p.2) (π + p.1 • e + Q' p.2) rest
            (upd z i (μ + ‖b‖ * p.1))) := ⟨_, rfl⟩
      have hΨ : Measurable Ψ := by
        rw [hΨdef]
        have hξ : Measurable fun p : ℝ × E => π + p.1 • e + Q' p.2 :=
          (measurable_const.add (measurable_fst.smul_const e)).add
            (Q'.continuous.measurable.comp measurable_snd)
        have hz : Measurable fun p : ℝ × E => upd z i (μ + ‖b‖ * p.1) :=
          (measurable_upd i).comp
            (measurable_const.prodMk (measurable_const.add (measurable_fst.const_mul _)))
        exact hF.comp ((measurable_run P ω rest).comp (hz.prodMk (hξ.prodMk hξ)))
      have hsplit : ∀ G : E,
          F (run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫))) =
            Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
        intro G
        have h1 : π + ⟪e, G⟫ • e + Q' (G - ⟪e, G⟫ • e) = π + Q G := by
          rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero, hQ'app]
          abel
        rw [hΨdef]
        simp only
        rw [h1, hinner G]
      have hrest : ∀ (ζ : ℝ) (G : E), Ψ (ζ, G - ⟪e, G⟫ • e) =
          F (run P ω (π + ζ • e + Q' G) (π + ζ • e + Q' G) rest (upd z i (μ + ‖b‖ * ζ))) := by
        intro ζ G
        rw [hΨdef]
        simp only
        rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero]
      have hSm : Measurable fun G : E => ((⟪e, G⟫, G - ⟪e, G⟫ • e) : ℝ × E) :=
        (measurable_const.inner measurable_id).prodMk
          (measurable_id.sub ((measurable_const.inner measurable_id).smul_const e))
      have hRm : Measurable fun G : E => G - ⟪e, G⟫ • e :=
        measurable_id.sub ((measurable_const.inner measurable_id).smul_const e)
      -- the right-hand side as an iterated integral
      have hRHS : ∫⁻ G, F (run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫)))
            ∂stdGaussian E =
          ∫⁻ ζ, seqSh P ω F rest (upd z i (μ + ‖b‖ * ζ)) (π + ζ • e) Q' ∂(gaussianReal 0 1) := by
        calc ∫⁻ G, F (run P ω (π + Q G) (π + Q G) rest (upd z i (μ + ⟪G, b⟫))) ∂stdGaussian E
            = ∫⁻ G, Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E :=
              lintegral_congr hsplit
          _ = ∫⁻ p, Ψ p ∂((stdGaussian E).map fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) :=
              (lintegral_map hΨ hSm).symm
          _ = ∫⁻ p, Ψ p
                ∂((gaussianReal 0 1).prod ((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)) := by
              rw [stdGaussian_split e hen]
          _ = ∫⁻ ζ, ∫⁻ y, Ψ (ζ, y) ∂((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)
                ∂(gaussianReal 0 1) := lintegral_prod _ hΨ.aemeasurable
          _ = ∫⁻ ζ, ∫⁻ G, Ψ (ζ, G - ⟪e, G⟫ • e) ∂stdGaussian E ∂(gaussianReal 0 1) := by
              refine lintegral_congr fun ζ => ?_
              exact lintegral_map (hΨ.comp (measurable_const.prodMk measurable_id)) hRm
          _ = ∫⁻ ζ, seqSh P ω F rest (upd z i (μ + ‖b‖ * ζ)) (π + ζ • e) Q'
                ∂(gaussianReal 0 1) := by
              refine lintegral_congr fun ζ => ?_
              rw [ih (upd z i (μ + ‖b‖ * ζ)) (π + ζ • e) Q' hQ'proj]
              exact lintegral_congr fun G => hrest ζ G
      rw [hRHS, ← gaussianReal_affine μ ‖b‖]
      -- change of variables `x = μ + ‖b‖ ζ`
      let T : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ ‖b‖ hbn).trans (MeasurableEquiv.addLeft μ)
      have hT : (fun ζ : ℝ => μ + ‖b‖ * ζ) = ⇑T := by
        funext ζ
        simp [T]
      rw [hT, lintegral_map_equiv]
      refine lintegral_congr fun ζ => ?_
      have hTζ : T ζ = μ + ‖b‖ * ζ := by rw [← hT]
      rw [hTζ, ← hQ']
      congr 1
      rw [pistep, ← hμ, ← hb, he, smul_smul]
      congr 2
      field_simp
      ring

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.SeqInd ====================

section

/-!
# Sequential Gaussian conditioning for the independent model

The independent model of Zhou, Suzuki, arXiv:2611.05813, §3.3 (p. 18): local batches measure
`Ξ^local` and far batches an independent copy `Ξ^far`. The state is a pair of states of the shared
model, `Ξ^local = π_l + Q_l G_l` and `Ξ^far = π_f + Q_f G_f`, and one scalar measurement updates the
component named by the label. `gauss_step` is the one-step computation with a general
continuation; `seqInd_eq` identifies the law of the record with the iterated integral.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One step of Gaussian conditioning.** For `Ξ = π + Q G` with `Q` an orthogonal projection,
measuring along `a` gives `x ∼ N(⟨π, a⟩, ‖Q a‖²)`, and given `x` the vector is again of the same
form with the updated state. `Φ` is an arbitrary measurable continuation. -/
theorem gauss_step {Q : E →L[ℝ] E} (hQ : IsOProj Q) (π a : E) {Φ : ℝ × E → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ G, Φ (⟪π + Q G, a⟫, π + Q G) ∂stdGaussian E =
      ∫⁻ x, ∫⁻ G, Φ (x, pistep π Q a x + Qstep Q a G) ∂stdGaussian E
        ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) := by
  obtain ⟨b, hb⟩ : ∃ b : E, b = Q a := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ⟪π, a⟫ := ⟨_, rfl⟩
  have hval : ∀ G : E, ⟪π + Q G, a⟫ = μ + ⟪G, b⟫ := by
    intro G
    rw [inner_add_left, hQ.symm G a, hμ, hb]
  simp_rw [hval]
  rw [← hμ, ← hb]
  by_cases hb0 : b = 0
  · have hQa : Q a = 0 := by rw [← hb]; exact hb0
    rw [hb0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var, inner_zero_right, add_zero]
    rw [lintegral_dirac, pistep_of_eq_zero π Q hQa, Qstep_of_eq_zero Q hQa]
  · have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb0
    obtain ⟨e, he⟩ : ∃ e : E, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
    have hen : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn]
    have hQb : Q b = b := by rw [hb]; exact hQ.idem a
    have hQe : Q e = e := by rw [he, map_smul, hQb]
    obtain ⟨Q', hQ'⟩ : ∃ Q' : E →L[ℝ] E, Q' = Qstep Q a := ⟨_, rfl⟩
    have hQ'app : ∀ y : E, Q' y = Q y - ⟪e, y⟫ • e := by
      intro y
      rw [hQ', Qstep_apply, ← hb]
      have h1 : ((‖b‖ ^ 2)⁻¹ * ⟪b, y⟫) • b = ⟪e, y⟫ • e := by
        rw [he, real_inner_smul_left, smul_smul]
        congr 1
        field_simp
      rw [h1]
    have hQ'e : Q' e = 0 := by
      rw [hQ'app, hQe, real_inner_self_eq_norm_sq, hen]
      simp
    have hinner : ∀ G : E, ⟪G, b⟫ = ‖b‖ * ⟪e, G⟫ := by
      intro G
      rw [real_inner_comm, he, real_inner_smul_left]
      field_simp
    obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ × E → ℝ≥0∞,
        Ψ = fun p => Φ (μ + ‖b‖ * p.1, π + p.1 • e + Q' p.2) := ⟨_, rfl⟩
    have hΨ : Measurable Ψ := by
      rw [hΨdef]
      have hξ : Measurable fun p : ℝ × E => π + p.1 • e + Q' p.2 :=
        (measurable_const.add (measurable_fst.smul_const e)).add
          (Q'.continuous.measurable.comp measurable_snd)
      exact hΦ.comp ((measurable_const.add (measurable_fst.const_mul _)).prodMk hξ)
    have hsplit : ∀ G : E, Φ (μ + ⟪G, b⟫, π + Q G) = Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) := by
      intro G
      have h1 : π + ⟪e, G⟫ • e + Q' (G - ⟪e, G⟫ • e) = π + Q G := by
        rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero, hQ'app]
        abel
      rw [hΨdef]
      simp only
      rw [h1, hinner G]
    have hrest : ∀ (ζ : ℝ) (G : E),
        Ψ (ζ, G - ⟪e, G⟫ • e) = Φ (μ + ‖b‖ * ζ, π + ζ • e + Q' G) := by
      intro ζ G
      rw [hΨdef]
      simp only
      rw [map_sub, map_smul, hQ'e, smul_zero, sub_zero]
    have hSm : Measurable fun G : E => ((⟪e, G⟫, G - ⟪e, G⟫ • e) : ℝ × E) :=
      (measurable_const.inner measurable_id).prodMk
        (measurable_id.sub ((measurable_const.inner measurable_id).smul_const e))
    have hRm : Measurable fun G : E => G - ⟪e, G⟫ • e :=
      measurable_id.sub ((measurable_const.inner measurable_id).smul_const e)
    have hLHS : ∫⁻ G, Φ (μ + ⟪G, b⟫, π + Q G) ∂stdGaussian E =
        ∫⁻ ζ, ∫⁻ G, Φ (μ + ‖b‖ * ζ, π + ζ • e + Q' G) ∂stdGaussian E ∂(gaussianReal 0 1) := by
      calc ∫⁻ G, Φ (μ + ⟪G, b⟫, π + Q G) ∂stdGaussian E
          = ∫⁻ G, Ψ (⟪e, G⟫, G - ⟪e, G⟫ • e) ∂stdGaussian E := lintegral_congr hsplit
        _ = ∫⁻ p, Ψ p ∂((stdGaussian E).map fun G : E => (⟪e, G⟫, G - ⟪e, G⟫ • e)) :=
            (lintegral_map hΨ hSm).symm
        _ = ∫⁻ p, Ψ p
              ∂((gaussianReal 0 1).prod ((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)) := by
            rw [stdGaussian_split e hen]
        _ = ∫⁻ ζ, ∫⁻ y, Ψ (ζ, y) ∂((stdGaussian E).map fun G : E => G - ⟪e, G⟫ • e)
              ∂(gaussianReal 0 1) := lintegral_prod _ hΨ.aemeasurable
        _ = ∫⁻ ζ, ∫⁻ G, Ψ (ζ, G - ⟪e, G⟫ • e) ∂stdGaussian E ∂(gaussianReal 0 1) := by
            refine lintegral_congr fun ζ => ?_
            exact lintegral_map (hΨ.comp (measurable_const.prodMk measurable_id)) hRm
        _ = ∫⁻ ζ, ∫⁻ G, Φ (μ + ‖b‖ * ζ, π + ζ • e + Q' G) ∂stdGaussian E
              ∂(gaussianReal 0 1) := by
            refine lintegral_congr fun ζ => ?_
            exact lintegral_congr fun G => hrest ζ G
    rw [hLHS, ← gaussianReal_affine μ ‖b‖]
    let T : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ ‖b‖ hbn).trans (MeasurableEquiv.addLeft μ)
    have hT : (fun ζ : ℝ => μ + ‖b‖ * ζ) = ⇑T := by
      funext ζ
      simp [T]
    rw [hT, lintegral_map_equiv]
    refine lintegral_congr fun ζ => ?_
    have hTζ : T ζ = μ + ‖b‖ * ζ := by rw [← hT]
    have hpi : pistep π Q a (μ + ‖b‖ * ζ) = π + ζ • e := by
      rw [pistep, ← hμ, ← hb, he, smul_smul]
      congr 2
      field_simp
      ring
    rw [hTζ, ← hQ', hpi]

variable {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The value of `F` in the independent model, as an iterated integral of one-dimensional
Gaussians: the state `(π_l, Q_l)` of the local coefficients and `(π_f, Q_f)` of the far ones. -/
noncomputable def seqInd (P : MeasProcess E O q m) (ω : O) (F : Rec q m → ℝ≥0∞) :
    List (Idx q m) → Rec q m → E → (E →L[ℝ] E) → E → (E →L[ℝ] E) → ℝ≥0∞
  | [], z, _, _, _, _ => F z
  | i :: rest, z, πl, Ql, πf, Qf =>
      if P.label i.1 (ω, z) then
        ∫⁻ x, seqInd P ω F rest (upd z i x) (pistep πl Ql (P.batch i.1 (ω, z) i.2) x)
            (Qstep Ql (P.batch i.1 (ω, z) i.2)) πf Qf
          ∂(gaussianReal ⟪πl, P.batch i.1 (ω, z) i.2⟫
            (Real.toNNReal (‖Ql (P.batch i.1 (ω, z) i.2)‖ ^ 2)))
      else
        ∫⁻ x, seqInd P ω F rest (upd z i x) πl Ql (pistep πf Qf (P.batch i.1 (ω, z) i.2) x)
            (Qstep Qf (P.batch i.1 (ω, z) i.2))
          ∂(gaussianReal ⟪πf, P.batch i.1 (ω, z) i.2⟫
            (Real.toNNReal (‖Qf (P.batch i.1 (ω, z) i.2)‖ ^ 2)))

/-- **Sequential Gaussian conditioning, independent model.** -/
theorem seqInd_eq (P : MeasProcess E O q m) (ω : O) {F : Rec q m → ℝ≥0∞} (hF : Measurable F) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (πl : E) (Ql : E →L[ℝ] E) (πf : E)
      (Qf : E →L[ℝ] E), IsOProj Ql → IsOProj Qf →
      seqInd P ω F steps z πl Ql πf Qf =
        ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) steps z)
          ∂((stdGaussian E).prod (stdGaussian E)) := by
  intro steps
  induction steps with
  | nil =>
    intro z πl Ql πf Qf _ _
    simp [seqInd, run]
  | cons i rest ih =>
    intro z πl Ql πf Qf hQl hQf
    obtain ⟨a, ha⟩ : ∃ a : E, a = P.batch i.1 (ω, z) i.2 := ⟨_, rfl⟩
    -- the continuation: value of the rest of the run, as a function of the measured value and
    -- of the two coefficient vectors
    have hcont : Measurable fun p : ℝ × E × E =>
        F (run P ω p.2.1 p.2.2 rest (upd z i p.1)) :=
      hF.comp ((measurable_run P ω rest).comp
        (((measurable_upd i).comp (measurable_const.prodMk measurable_fst)).prodMk
          measurable_snd))
    by_cases hlab : P.label i.1 (ω, z) = true
    · have hentry : ∀ ξl ξf : E, entry P ω ξl ξf z i = ⟪ξl, a⟫ := by
        intro ξl ξf
        rw [entry, if_pos hlab, ha]
      have hL : seqInd P ω F (i :: rest) z πl Ql πf Qf =
          ∫⁻ x, seqInd P ω F rest (upd z i x) (pistep πl Ql a x) (Qstep Ql a) πf Qf
            ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2))) := by
        rw [seqInd, if_pos hlab, ← ha]
      rw [hL]
      -- integrate the far coefficients first
      obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × E → ℝ≥0∞, Φ = fun p =>
          ∫⁻ G2, F (run P ω p.2 (πf + Qf G2) rest (upd z i p.1)) ∂stdGaussian E := ⟨_, rfl⟩
      have hΦ : Measurable Φ := by
        rw [hΦdef]
        have h1 : Measurable fun p : (ℝ × E) × E =>
            F (run P ω p.1.2 (πf + Qf p.2) rest (upd z i p.1.1)) :=
          hcont.comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk
            (measurable_const.add (Qf.continuous.measurable.comp measurable_snd))))
        exact h1.lintegral_prod_right'
      have hprod : ∀ (x : ℝ) (π' : E) (Q' : E →L[ℝ] E),
          ∫⁻ G1, Φ (x, π' + Q' G1) ∂stdGaussian E =
            ∫⁻ G : E × E, F (run P ω (π' + Q' G.1) (πf + Qf G.2) rest (upd z i x))
              ∂((stdGaussian E).prod (stdGaussian E)) := by
        intro x π' Q'
        rw [hΦdef]
        have h2 : Measurable fun G : E × E =>
            F (run P ω (π' + Q' G.1) (πf + Qf G.2) rest (upd z i x)) :=
          hcont.comp (measurable_const.prodMk
            ((measurable_const.add (Q'.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Qf.continuous.measurable.comp measurable_snd))))
        exact (lintegral_prod _ h2.aemeasurable).symm
      have hrun : ∀ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) (i :: rest) z) =
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πl + Ql G.1, a⟫)) := by
        intro G
        rw [run, hentry]
      have hmeas : Measurable fun G : E × E =>
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πl + Ql G.1, a⟫)) := by
        have h3 : Measurable fun G : E × E => (⟪πl + Ql G.1, a⟫, πl + Ql G.1, πf + Qf G.2) :=
          ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).inner
            measurable_const).prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Qf.continuous.measurable.comp measurable_snd)))
        exact hcont.comp h3
      calc ∫⁻ x, seqInd P ω F rest (upd z i x) (pistep πl Ql a x) (Qstep Ql a) πf Qf
            ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2)))
          = ∫⁻ x, ∫⁻ G1, Φ (x, pistep πl Ql a x + Qstep Ql a G1) ∂stdGaussian E
              ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2))) := by
            refine lintegral_congr fun x => ?_
            rw [ih (upd z i x) _ _ πf Qf (hQl.step a) hQf, hprod]
        _ = ∫⁻ G1, Φ (⟪πl + Ql G1, a⟫, πl + Ql G1) ∂stdGaussian E :=
            (gauss_step hQl πl a hΦ).symm
        _ = ∫⁻ G1, ∫⁻ G2, F (run P ω (πl + Ql G1) (πf + Qf G2) rest
              (upd z i ⟪πl + Ql G1, a⟫)) ∂stdGaussian E ∂stdGaussian E := by
            rw [hΦdef]
        _ = ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest
              (upd z i ⟪πl + Ql G.1, a⟫)) ∂((stdGaussian E).prod (stdGaussian E)) :=
            (lintegral_prod _ hmeas.aemeasurable).symm
        _ = _ := (lintegral_congr hrun).symm
    · have hlab' : P.label i.1 (ω, z) = false := by simpa using hlab
      have hentry : ∀ ξl ξf : E, entry P ω ξl ξf z i = ⟪ξf, a⟫ := by
        intro ξl ξf
        rw [entry, if_neg hlab, ha]
      have hL : seqInd P ω F (i :: rest) z πl Ql πf Qf =
          ∫⁻ x, seqInd P ω F rest (upd z i x) πl Ql (pistep πf Qf a x) (Qstep Qf a)
            ∂(gaussianReal ⟪πf, a⟫ (Real.toNNReal (‖Qf a‖ ^ 2))) := by
        rw [seqInd, if_neg hlab, ← ha]
      rw [hL]
      -- integrate the local coefficients first
      obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × E → ℝ≥0∞, Φ = fun p =>
          ∫⁻ G1, F (run P ω (πl + Ql G1) p.2 rest (upd z i p.1)) ∂stdGaussian E := ⟨_, rfl⟩
      have hΦ : Measurable Φ := by
        rw [hΦdef]
        have h1 : Measurable fun p : (ℝ × E) × E =>
            F (run P ω (πl + Ql p.2) p.1.2 rest (upd z i p.1.1)) :=
          hcont.comp ((measurable_fst.fst).prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_snd)).prodMk
              measurable_fst.snd))
        exact h1.lintegral_prod_right'
      have hprod : ∀ (x : ℝ) (π' : E) (Q' : E →L[ℝ] E),
          ∫⁻ G2, Φ (x, π' + Q' G2) ∂stdGaussian E =
            ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (π' + Q' G.2) rest (upd z i x))
              ∂((stdGaussian E).prod (stdGaussian E)) := by
        intro x π' Q'
        rw [hΦdef]
        have h2 : Measurable fun G : E × E =>
            F (run P ω (πl + Ql G.1) (π' + Q' G.2) rest (upd z i x)) :=
          hcont.comp (measurable_const.prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Q'.continuous.measurable.comp measurable_snd))))
        exact (lintegral_prod_symm _ h2.aemeasurable).symm
      have hrun : ∀ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) (i :: rest) z) =
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πf + Qf G.2, a⟫)) := by
        intro G
        rw [run, hentry]
      have hmeas : Measurable fun G : E × E =>
          F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest (upd z i ⟪πf + Qf G.2, a⟫)) := by
        have h3 : Measurable fun G : E × E => (⟪πf + Qf G.2, a⟫, πl + Ql G.1, πf + Qf G.2) :=
          ((measurable_const.add (Qf.continuous.measurable.comp measurable_snd)).inner
            measurable_const).prodMk
            ((measurable_const.add (Ql.continuous.measurable.comp measurable_fst)).prodMk
              (measurable_const.add (Qf.continuous.measurable.comp measurable_snd)))
        exact hcont.comp h3
      calc ∫⁻ x, seqInd P ω F rest (upd z i x) πl Ql (pistep πf Qf a x) (Qstep Qf a)
            ∂(gaussianReal ⟪πf, a⟫ (Real.toNNReal (‖Qf a‖ ^ 2)))
          = ∫⁻ x, ∫⁻ G2, Φ (x, pistep πf Qf a x + Qstep Qf a G2) ∂stdGaussian E
              ∂(gaussianReal ⟪πf, a⟫ (Real.toNNReal (‖Qf a‖ ^ 2))) := by
            refine lintegral_congr fun x => ?_
            rw [ih (upd z i x) πl Ql _ _ hQl (hQf.step a), hprod]
        _ = ∫⁻ G2, Φ (⟪πf + Qf G2, a⟫, πf + Qf G2) ∂stdGaussian E :=
            (gauss_step hQf πf a hΦ).symm
        _ = ∫⁻ G2, ∫⁻ G1, F (run P ω (πl + Ql G1) (πf + Qf G2) rest
              (upd z i ⟪πf + Qf G2, a⟫)) ∂stdGaussian E ∂stdGaussian E := by
            rw [hΦdef]
        _ = ∫⁻ G : E × E, F (run P ω (πl + Ql G.1) (πf + Qf G.2) rest
              (upd z i ⟪πf + Qf G.2, a⟫)) ∂((stdGaussian E).prod (stdGaussian E)) :=
            (lintegral_prod_symm _ hmeas.aemeasurable).symm
        _ = _ := (lintegral_congr hrun).symm

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.OneDim ====================

section

/-!
# One-dimensional Gaussian comparisons

Two facts about `gaussianReal μ v` with `v ≠ 0`, used step by step in the proof of the Gaussian
decoupling theorem (Zhou, Suzuki, arXiv:2611.05813, Theorem 3, Facts 2 and 3, pp. 20–22):

* the density of `N(μ, v)` is the density of `N(μ', v')` times
  `√(v'/v) exp(−(x−μ)²/(2v) + (x−μ')²/(2v'))`, so an integral against `N(μ, v)` is bounded by an
  integral against `N(μ', v')` as soon as the integrands compare after multiplying by this ratio
  (no measurability of the integrands is needed);
* `∫ (x − μ)² / v dN(μ, v) = 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

/-- An integral against a nondegenerate Gaussian is a Lebesgue integral with the Gaussian
density, for an arbitrary integrand. -/
lemma lintegral_gaussianReal_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(gaussianReal μ v) = ∫⁻ x, gaussianPDF μ v x * g x := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF μ v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
  rfl

/-- The ratio of two Gaussian densities. -/
lemma gaussianPDFReal_eq_mul (μ μ' : ℝ) {v v' : ℝ≥0} (hv : v ≠ 0) (hv' : v' ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v x = gaussianPDFReal μ' v' x *
      (Real.sqrt (v' / v) *
        Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v'))) := by
  have ha : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have ha' : (0 : ℝ) < v' := by exact_mod_cast pos_iff_ne_zero.2 hv'
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 ha
  have hs' : 0 < Real.sqrt v' := Real.sqrt_pos.2 ha'
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    Real.sqrt_mul (by positivity) _
  have e2 : Real.sqrt (2 * Real.pi * v') = Real.sqrt (2 * Real.pi) * Real.sqrt v' :=
    Real.sqrt_mul (by positivity) _
  have e3 : Real.sqrt ((v' : ℝ) / v) = Real.sqrt v' / Real.sqrt v := Real.sqrt_div ha'.le _
  have e4 : Real.exp (-(x - μ) ^ 2 / (2 * v)) =
      Real.exp (-(x - μ') ^ 2 / (2 * v')) *
        Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v')) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  simp only
  rw [e1, e2, e3, e4]
  field_simp

/-- Comparison of integrals against two nondegenerate Gaussians through the density ratio. -/
lemma lintegral_gaussianReal_le_of_ratio (μ μ' : ℝ) {v v' : ℝ≥0} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h g : ℝ → ℝ≥0∞)
    (hle : ∀ x, ENNReal.ofReal (Real.sqrt (v' / v) *
      Real.exp (-(x - μ) ^ 2 / (2 * v) + (x - μ') ^ 2 / (2 * v'))) * h x ≤ g x) :
    ∫⁻ x, h x ∂(gaussianReal μ v) ≤ ∫⁻ x, g x ∂(gaussianReal μ' v') := by
  rw [lintegral_gaussianReal_eq μ hv, lintegral_gaussianReal_eq μ' hv']
  refine lintegral_mono fun x => ?_
  show ENNReal.ofReal (gaussianPDFReal μ v x) * h x ≤
    ENNReal.ofReal (gaussianPDFReal μ' v' x) * g x
  rw [gaussianPDFReal_eq_mul μ μ' hv hv' x,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]
  exact mul_le_mul_right (hle x) _

/-- `∫ (x − μ)² / v dN(μ, v) = 1`. -/
lemma lintegral_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal ((x - μ) ^ 2 / v) ∂(gaussianReal μ v) = 1 := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal μ v) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have h1 : ∫⁻ x, ENNReal.ofReal ((x - μ) ^ 2) ∂(gaussianReal μ v) = ENNReal.ofReal v := by
    have h2 := evariance_eq_lintegral_ofReal (fun x : ℝ => x) (gaussianReal μ v)
    simp only [integral_id_gaussianReal] at h2
    rw [← h2, ← ofReal_variance hmem, variance_fun_id_gaussianReal]
  have h3 : ∀ x : ℝ, ENNReal.ofReal ((x - μ) ^ 2 / v) =
      ENNReal.ofReal ((x - μ) ^ 2) * ENNReal.ofReal ((v : ℝ)⁻¹) := by
    intro x
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [h3]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_mul hv0.le,
    mul_inv_cancel₀ hv0.ne', ENNReal.ofReal_one]

/-- `∫ (B + c (x − μ)² / v) dN(μ, v) = B + c` for `B, c ≥ 0`. -/
lemma lintegral_add_mul_sq_div_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (B + c * ((x - μ) ^ 2 / v)) ∂(gaussianReal μ v) =
      ENNReal.ofReal (B + c) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h : ∀ x : ℝ, ENNReal.ofReal (B + c * ((x - μ) ^ 2 / v)) =
      ENNReal.ofReal B + ENNReal.ofReal c * ENNReal.ofReal ((x - μ) ^ 2 / v) := by
    intro x
    rw [ENNReal.ofReal_add hB (mul_nonneg hc (div_nonneg (sq_nonneg _) hv0.le)),
      ENNReal.ofReal_mul hc]
  simp_rw [h]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sq_div_gaussianReal μ hv, mul_one,
    ENNReal.ofReal_add hB hc]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Core ====================

section

/-!
# The joint state of the shared and the independent model

Zhou, Suzuki, arXiv:2611.05813, proof of Theorem 3 (pp. 19–22). After some scalar measurements,
let `L_t`, `F_t` be the spans of the local and of the far measurement vectors used so far. The
shared model is in the state `(π, Q)` with `Q` the orthogonal projection with kernel `L_t ⊔ F_t`, and
the independent model in the states `(π_l, Q_l)`, `(π_f, Q_f)` with kernels `L_t`, `F_t`. Along a run
of the shared model the three are linked by `π_l = π − Q_l π`, `π_f = π − Q_f π` (`Core`).

The comparison of the two models uses the potential `Φ = ‖π_l‖² + ‖π_f‖² − ‖π‖²` in place of the
Gram matrices of the source: one scalar measurement changes `Φ` by
`(x − μ_ind)²/v_ind − (x − μ_sh)²/v_sh`, which is twice the exponent of the ratio of the two
one-dimensional Gaussian densities. With `‖P_L P_F‖ ≤ ρ` one has `v_sh ≥ (1 − ρ) v_ind`
(`Core.var_le`, Fact 1 of the source) and `Φ ≤ ρ ‖π‖²` (`Core.phi_le`).

* `Core.tilt_step`: one step of the tilted comparison (Fact 2 of the source in sequential form);
* `err_step`: one step of the bound for the expectation of `‖π‖²` (Fact 3).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Orthogonal projections -/

lemma IsOProj.inner_self {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) : ⟪Q a, a⟫ = ‖Q a‖ ^ 2 := by
  have h := hQ.symm a (Q a)
  rw [hQ.idem] at h
  rw [real_inner_comm, ← h, real_inner_self_eq_norm_sq]

lemma IsOProj.norm_le {Q : E →L[ℝ] E} (hQ : IsOProj Q) (y : E) : ‖Q y‖ ≤ ‖y‖ := by
  have h1 : ‖Q y‖ * ‖Q y‖ ≤ ‖Q y‖ * ‖y‖ := by
    rw [← sq, ← hQ.inner_self y]
    exact real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (Q y)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h1 hpos

lemma Qstep_self {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) : Qstep Q a a = 0 := by
  by_cases hb : Q a = 0
  · rw [Qstep_of_eq_zero Q hb]; exact hb
  · have hn : ‖Q a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
    rw [Qstep_apply, hQ.inner_self a, inv_mul_cancel₀ hn, one_smul, sub_self]

lemma Qstep_of_ker {Q : E →L[ℝ] E} (hQ : IsOProj Q) (a : E) {w : E} (hw : Q w = 0) :
    Qstep Q a w = 0 := by
  rw [Qstep_apply, hQ.symm a w, hw, inner_zero_right, mul_zero, zero_smul, sub_zero]

/-- Removing the direction `Q a` enlarges the kernel by `a`. -/
lemma IsOProj.ker_step {Q : E →L[ℝ] E} (hQ : IsOProj Q) {W : Submodule ℝ E}
    (hker : ∀ y, Q y = 0 ↔ y ∈ W) (a : E) (y : E) :
    Qstep Q a y = 0 ↔ y ∈ W ⊔ Submodule.span ℝ {a} := by
  constructor
  · intro h
    rw [Qstep_apply] at h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (‖Q a‖ ^ 2)⁻¹ * ⟪Q a, y⟫ := ⟨_, rfl⟩
    rw [← hc] at h
    have h1 : Q (y - c • a) = 0 := by rw [map_sub, map_smul]; exact h
    rw [Submodule.mem_sup]
    exact ⟨y - c • a, (hker _).1 h1, c • a, Submodule.mem_span_singleton.2 ⟨c, rfl⟩,
      sub_add_cancel _ _⟩
  · intro h
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_add, map_smul, Qstep_of_ker hQ a ((hker w).2 hw), Qstep_self hQ a, smul_zero,
      add_zero]

lemma IsOProj.norm_pistep {Q : E →L[ℝ] E} (hQ : IsOProj Q) {π : E} (hπ : Q π = 0) {a : E}
    (ha : Q a ≠ 0) (x : ℝ) :
    ‖pistep π Q a x‖ ^ 2 = ‖π‖ ^ 2 + (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2 := by
  have hn : ‖Q a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h0 : ⟪π, Q a⟫ = 0 := by rw [← hQ.symm π a, hπ, inner_zero_left]
  rw [pistep, norm_add_sq_real, real_inner_smul_right, h0, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp
  ring

lemma IsOProj.Qstep_pistep {Q : E →L[ℝ] E} (hQ : IsOProj Q) {π : E} (hπ : Q π = 0) (a : E)
    (x : ℝ) : Qstep Q a (pistep π Q a x) = 0 := by
  have h2 : Q (a - Q a) = 0 := by rw [map_sub, hQ.idem, sub_self]
  have h : Qstep Q a (Q a) = 0 := by
    have h1 : Qstep Q a (Q a) = Qstep Q a a - Qstep Q a (a - Q a) := by
      rw [← map_sub, sub_sub_cancel]
    rw [h1, Qstep_self hQ a, Qstep_of_ker hQ a h2, sub_zero]
  rw [pistep, map_add, map_smul, Qstep_of_ker hQ a hπ, zero_add, h, smul_zero]

/-! ## The joint state -/

/-- The linear-algebraic invariant of the joint state: `Q`, `Q_l`, `Q_f` are the orthogonal
projections with kernels `L_t ⊔ F_t`, `L_t`, `F_t`; `π` is orthogonal to the range of `Q`; and
`π_l`, `π_f` are the projections of `π` onto `L_t`, `F_t`. -/
structure Core (π : E) (Q : E →L[ℝ] E) (πl : E) (Ql : E →L[ℝ] E) (πf : E) (Qf : E →L[ℝ] E)
    (Lt Ft : Submodule ℝ E) : Prop where
  hQ : IsOProj Q
  hQl : IsOProj Ql
  hQf : IsOProj Qf
  kerQ : ∀ y, Q y = 0 ↔ y ∈ Lt ⊔ Ft
  kerQl : ∀ y, Ql y = 0 ↔ y ∈ Lt
  kerQf : ∀ y, Qf y = 0 ↔ y ∈ Ft
  Qπ : Q π = 0
  hπl : πl = π - Ql π
  hπf : πf = π - Qf π

/-- The potential `Φ = ‖π_l‖² + ‖π_f‖² − ‖π‖²`. -/
def Phi (π πl πf : E) : ℝ := ‖πl‖ ^ 2 + ‖πf‖ ^ 2 - ‖π‖ ^ 2

omit [InnerProductSpace ℝ E] in
lemma Phi_comm (π πl πf : E) : Phi π πl πf = Phi π πf πl := by
  unfold Phi
  ring

omit [InnerProductSpace ℝ E] in
lemma Phi_zero : Phi (0 : E) 0 0 = 0 := by
  simp [Phi]

/-- If `w` has inner products `‖x‖²`, `‖y‖²` with `x`, `y` and `|⟨x, y⟩| ≤ ρ ‖x‖ ‖y‖`, then
`‖x‖² + ‖y‖² ≤ (1 + ρ) ‖w‖²`. -/
lemma norm_sq_add_le_of_abs_inner {ρ : ℝ} (hρ : 0 ≤ ρ) {x y w : E} (hwx : ⟪w, x⟫ = ‖x‖ ^ 2)
    (hwy : ⟪w, y⟫ = ‖y‖ ^ 2) (hxy : |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (1 + ρ) * ‖w‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖x‖ ^ 2 + ‖y‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h1 : s = ⟪w, x + y⟫ := by rw [inner_add_right, hwx, hwy, hs]
  have h2 : s ≤ ‖w‖ * ‖x + y‖ := by rw [h1]; exact real_inner_le_norm _ _
  have h3 : ‖x + y‖ ^ 2 ≤ (1 + ρ) * s := by
    have h4 := abs_le.1 hxy
    have h5 : 2 * (‖x‖ * ‖y‖) ≤ s := by rw [hs]; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h6 : ρ * (2 * (‖x‖ * ‖y‖)) ≤ ρ * s := mul_le_mul_of_nonneg_left h5 hρ
    rw [norm_add_sq_real]
    nlinarith [h4.2, hs, h6]
  have h4 : s ^ 2 ≤ ‖w‖ ^ 2 * ((1 + ρ) * s) := by
    calc s ^ 2 ≤ (‖w‖ * ‖x + y‖) ^ 2 := pow_le_pow_left₀ hs0 h2 2
      _ = ‖w‖ ^ 2 * ‖x + y‖ ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 * ((1 + ρ) * s) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  rw [← hs]
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · rw [← h0]; positivity
  · have h5 : s * s ≤ (1 + ρ) * ‖w‖ ^ 2 * s := by nlinarith
    exact le_of_mul_le_mul_right h5 hpos

/-- `1/(1 − ρ) ≤ e^{2ρ}` for `0 ≤ ρ < 1/2`. -/
lemma one_div_one_sub_le_exp_sq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2) :
    1 / (1 - ρ) ≤ Real.exp ρ ^ 2 := by
  have h1 : 1 / (1 - ρ) ≤ 1 + 2 * ρ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hρ0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ρ)]
  have h2 : 1 + 2 * ρ ≤ Real.exp (2 * ρ) := by
    have := Real.add_one_le_exp (2 * ρ)
    linarith
  have h3 : Real.exp ρ ^ 2 = Real.exp (2 * ρ) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h3]
  linarith

namespace Core

variable {π πl πf : E} {Q Ql Qf : E →L[ℝ] E} {Lt Ft : Submodule ℝ E}

/-- The initial state: nothing measured. -/
lemma init : Core (0 : E) (ContinuousLinearMap.id ℝ E) 0 (ContinuousLinearMap.id ℝ E) 0
    (ContinuousLinearMap.id ℝ E) ⊥ ⊥ where
  hQ := IsOProj.id
  hQl := IsOProj.id
  hQf := IsOProj.id
  kerQ := fun y => by simp
  kerQl := fun y => by simp
  kerQf := fun y => by simp
  Qπ := by simp
  hπl := by simp
  hπf := by simp

/-- The invariant is symmetric in the two groups. -/
lemma symm (h : Core π Q πl Ql πf Qf Lt Ft) : Core π Q πf Qf πl Ql Ft Lt where
  hQ := h.hQ
  hQl := h.hQf
  hQf := h.hQl
  kerQ := fun y => by rw [sup_comm]; exact h.kerQ y
  kerQl := h.kerQf
  kerQf := h.kerQl
  Qπ := h.Qπ
  hπl := h.hπf
  hπf := h.hπl

lemma Q_Ql (h : Core π Q πl Ql πf Qf Lt Ft) (y : E) : Q (Ql y) = Q y := by
  have h1 : Ql (y - Ql y) = 0 := by rw [map_sub, h.hQl.idem, sub_self]
  have h2 : Q (y - Ql y) = 0 := (h.kerQ _).2 (Submodule.mem_sup_left ((h.kerQl _).1 h1))
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

lemma Ql_Q (h : Core π Q πl Ql πf Qf Lt Ft) (y : E) : Ql (Q y) = Q y := by
  refine ext_inner_right ℝ fun w => ?_
  rw [h.hQl.symm, h.hQ.symm y (Ql w), h.Q_Ql, ← h.hQ.symm]

lemma Ql_πl (h : Core π Q πl Ql πf Qf Lt Ft) : Ql πl = 0 := by
  rw [h.hπl, map_sub, h.hQl.idem, sub_self]

lemma inner_πl (h : Core π Q πl Ql πf Qf Lt Ft) (a : E) : ⟪πl, a⟫ = ⟪π, a⟫ - ⟪π, Ql a⟫ := by
  rw [h.hπl, inner_sub_left, h.hQl.symm]

lemma inner_πl_of_eq_zero (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (ha : Ql a = 0) :
    ⟪πl, a⟫ = ⟪π, a⟫ := by
  rw [h.inner_πl, ha, inner_zero_right, sub_zero]

lemma inner_π_πl (h : Core π Q πl Ql πf Qf Lt Ft) : ⟪π, πl⟫ = ‖πl‖ ^ 2 := by
  have h1 : π = πl + Ql π := by rw [h.hπl]; exact (sub_add_cancel _ _).symm
  have h2 : ⟪Ql π, πl⟫ = 0 := by rw [h.hQl.symm, h.Ql_πl, inner_zero_right]
  calc ⟪π, πl⟫ = ⟪πl + Ql π, πl⟫ := by rw [← h1]
    _ = ‖πl‖ ^ 2 := by rw [inner_add_left, h2, add_zero, real_inner_self_eq_norm_sq]

lemma Ql_ne (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (ha : Q a ≠ 0) : Ql a ≠ 0 := by
  intro h0
  apply ha
  rw [← h.Q_Ql, h0, map_zero]

/-- **Fact 1 (variances).** `v_sh ≥ (1 − ρ) v_ind` for a vector of the local group. -/
lemma var_le (h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L F : Submodule ℝ E} (hsep : ∀ x ∈ L, ∀ y ∈ F, |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖)
    (hLt : Lt ≤ L) (hFt : Ft ≤ F) {a : E} (ha : a ∈ L) :
    (1 - ρ) * ‖Ql a‖ ^ 2 ≤ ‖Q a‖ ^ 2 := by
  have h1 : Q (a - Q a) = 0 := by rw [map_sub, h.hQ.idem, sub_self]
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((h.kerQ _).1 h1)
  obtain ⟨u, hu⟩ : ∃ u : E, u = a - x := ⟨_, rfl⟩
  have hQa : Q a = u - y := by rw [hu, sub_sub, hxy, sub_sub_cancel]
  have huL : u ∈ L := by rw [hu]; exact L.sub_mem ha (hLt hx)
  have h2 := abs_le.1 (hsep u huL y (hFt hy))
  have h3 : 2 * (‖u‖ * ‖y‖) ≤ ‖u‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖y‖)]
  have h4 : ρ * (2 * (‖u‖ * ‖y‖)) ≤ ρ * (‖u‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h3 hρ0
  have h5 : (1 - ρ) * (‖u‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖Q a‖ ^ 2 := by
    rw [hQa, norm_sub_sq_real]
    nlinarith [h2.2]
  have h6 : ‖Ql a‖ ≤ ‖u‖ := by
    have e : Ql a = Ql u := by rw [hu, map_sub, (h.kerQl x).2 hx, sub_zero]
    rw [e]
    exact h.hQl.norm_le _
  have h7 : ‖Ql a‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have h8 : (1 - ρ) * ‖Ql a‖ ^ 2 ≤ (1 - ρ) * (‖u‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖y‖]) (by linarith)
  exact h8.trans h5

/-- A degenerate step of the shared model is degenerate in the independent model. -/
lemma Ql_eq_zero_of_var_le (_h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ1 : ρ < 1 / 2) {a : E}
    (hvar : (1 - ρ) * ‖Ql a‖ ^ 2 ≤ ‖Q a‖ ^ 2) (hQa : Q a = 0) : Ql a = 0 := by
  rw [hQa, norm_zero] at hvar
  have h1 : ‖Ql a‖ ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ρ) (sq_nonneg ‖Ql a‖)]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _)))

/-- The invariant after one scalar measurement along a vector of the local group. -/
lemma step (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (hdeg : Q a = 0 → Ql a = 0) (x : ℝ) :
    Core (pistep π Q a x) (Qstep Q a) (pistep πl Ql a x) (Qstep Ql a) πf Qf
      (Lt ⊔ Submodule.span ℝ {a}) Ft where
  hQ := h.hQ.step a
  hQl := h.hQl.step a
  hQf := h.hQf
  kerQ := fun y => by
    rw [sup_right_comm]
    exact h.hQ.ker_step h.kerQ a y
  kerQl := h.hQl.ker_step h.kerQl a
  kerQf := h.kerQf
  Qπ := h.hQ.Qstep_pistep h.Qπ a x
  hπl := by
    by_cases hQa : Q a = 0
    · have hQla := hdeg hQa
      rw [pistep_of_eq_zero π Q hQa, pistep_of_eq_zero πl Ql hQla, Qstep_of_eq_zero Ql hQla]
      exact h.hπl
    · have hn : ‖Q a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hQa)
      have e1 : Ql (pistep π Q a x) = Ql π + ((x - ⟪π, a⟫) / ‖Q a‖ ^ 2) • Q a := by
        rw [pistep, map_add, map_smul, h.Ql_Q]
      have e2 : ⟪Ql a, pistep π Q a x⟫ = x - ⟪πl, a⟫ := by
        rw [pistep, inner_add_right, real_inner_smul_right, h.hQl.symm a (Q a), h.Ql_Q,
          real_inner_comm (Q a) a, h.hQ.inner_self, h.inner_πl, real_inner_comm π (Ql a),
          div_mul_cancel₀ _ hn]
        ring
      rw [Qstep_apply, e1, e2, pistep, pistep, div_eq_inv_mul (x - ⟪πl, a⟫) (‖Ql a‖ ^ 2),
        h.hπl]
      abel
  hπf := by
    rw [pistep, map_add, map_smul, h.symm.Ql_Q a, h.hπf]
    abel

/-- `Φ ≤ ρ ‖π‖²`. -/
lemma phi_le (h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {L F : Submodule ℝ E}
    (hsep : ∀ x ∈ L, ∀ y ∈ F, |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖) (hLt : Lt ≤ L) (hFt : Ft ≤ F) :
    Phi π πl πf ≤ ρ * ‖π‖ ^ 2 := by
  have hxl : πl ∈ L := hLt ((h.kerQl _).1 h.Ql_πl)
  have hyf : πf ∈ F := hFt ((h.kerQf _).1 h.symm.Ql_πl)
  have h1 := norm_sq_add_le_of_abs_inner hρ0 h.inner_π_πl h.symm.inner_π_πl (hsep _ hxl _ hyf)
  unfold Phi
  linarith

/-- The change of the potential in a nondegenerate step. -/
lemma Phi_step (h : Core π Q πl Ql πf Qf Lt Ft) {a : E} (ha : Q a ≠ 0) (x : ℝ) :
    Phi (pistep π Q a x) (pistep πl Ql a x) πf =
      Phi π πl πf + ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2) := by
  unfold Phi
  rw [h.hQ.norm_pistep h.Qπ ha, h.hQl.norm_pistep h.Ql_πl (h.Ql_ne ha)]
  ring

/-- **One step of the tilted comparison.** If, after the step, the value `U` in the shared model
is at most `e^{c − Φ'/2}` times the value `W` in the independent model, then before the step the
same holds with `c + ρ`: the ratio of the two one-dimensional densities is
`√(v_ind/v_sh) e^{(Φ' − Φ)/2}` and `√(v_ind/v_sh) ≤ e^ρ`. -/
lemma tilt_step (h : Core π Q πl Ql πf Qf Lt Ft) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    {a : E} (hvar : (1 - ρ) * ‖Ql a‖ ^ 2 ≤ ‖Q a‖ ^ 2) (c : ℝ) (U W : ℝ → ℝ≥0∞)
    (hUW : ∀ x, (Q a = 0 → x = ⟪π, a⟫) →
      U x ≤ ENNReal.ofReal (Real.exp (c - Phi (pistep π Q a x) (pistep πl Ql a x) πf / 2)) *
        W x) :
    ∫⁻ x, U x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) ≤
      ENNReal.ofReal (Real.exp (c + ρ - Phi π πl πf / 2)) *
        ∫⁻ x, W x ∂(gaussianReal ⟪πl, a⟫ (Real.toNNReal (‖Ql a‖ ^ 2))) := by
  by_cases hQa : Q a = 0
  · have hQla : Ql a = 0 := h.Ql_eq_zero_of_var_le hρ1 hvar hQa
    have hx := hUW ⟪π, a⟫ (fun _ => rfl)
    rw [pistep_of_eq_zero π Q hQa, pistep_of_eq_zero πl Ql hQla] at hx
    rw [h.inner_πl_of_eq_zero hQla, hQa, hQla, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    rw [lintegral_dirac, lintegral_dirac]
    refine hx.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl)
    linarith
  · have hQla := h.Ql_ne hQa
    have hn : 0 < ‖Q a‖ ^ 2 := pow_pos (norm_pos_iff.2 hQa) 2
    have hnl : 0 < ‖Ql a‖ ^ 2 := pow_pos (norm_pos_iff.2 hQla) 2
    have hv : Real.toNNReal (‖Q a‖ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hn
    have hv' : Real.toNNReal (‖Ql a‖ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hnl
    have hcv : ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ) = ‖Q a‖ ^ 2 := Real.coe_toNNReal _ hn.le
    have hcv' : ((Real.toNNReal (‖Ql a‖ ^ 2) : ℝ≥0) : ℝ) = ‖Ql a‖ ^ 2 :=
      Real.coe_toNNReal _ hnl.le
    have hsq : Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) ≤ Real.exp ρ := by
      have h1 : ‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2 ≤ 1 / (1 - ρ) := by
        rw [div_le_div_iff₀ hn (by linarith)]
        linarith
      calc Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) ≤ Real.sqrt (Real.exp ρ ^ 2) :=
            Real.sqrt_le_sqrt (h1.trans (one_div_one_sub_le_exp_sq hρ0 hρ1))
        _ = Real.exp ρ := Real.sqrt_sq (Real.exp_pos ρ).le
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_gaussianReal_le_of_ratio _ _ hv hv' U _ fun x => ?_
    rw [hcv, hcv']
    have hx := hUW x (fun h0 => absurd h0 hQa)
    rw [h.Phi_step hQa x] at hx
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) *
        Real.exp (-(x - ⟪π, a⟫) ^ 2 / (2 * ‖Q a‖ ^ 2) + (x - ⟪πl, a⟫) ^ 2 / (2 * ‖Ql a‖ ^ 2)) :=
      ⟨_, rfl⟩
    rw [← hR]
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    have hreal : R * Real.exp (c - (Phi π πl πf +
        ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2) ≤
        Real.exp (c + ρ - Phi π πl πf / 2) := by
      have e : -(x - ⟪π, a⟫) ^ 2 / (2 * ‖Q a‖ ^ 2) + (x - ⟪πl, a⟫) ^ 2 / (2 * ‖Ql a‖ ^ 2) +
          (c - (Phi π πl πf +
            ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2) =
          c - Phi π πl πf / 2 := by
        ring
      rw [hR, mul_assoc, ← Real.exp_add, e]
      calc Real.sqrt (‖Ql a‖ ^ 2 / ‖Q a‖ ^ 2) * Real.exp (c - Phi π πl πf / 2)
          ≤ Real.exp ρ * Real.exp (c - Phi π πl πf / 2) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = Real.exp (c + ρ - Phi π πl πf / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    calc ENNReal.ofReal R * U x
        ≤ ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (c - (Phi π πl πf +
            ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2)) * W x) :=
          mul_le_mul' le_rfl hx
      _ = ENNReal.ofReal (R * Real.exp (c - (Phi π πl πf +
            ((x - ⟪πl, a⟫) ^ 2 / ‖Ql a‖ ^ 2 - (x - ⟪π, a⟫) ^ 2 / ‖Q a‖ ^ 2)) / 2)) * W x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hR0]
      _ ≤ ENNReal.ofReal (Real.exp (c + ρ - Phi π πl πf / 2)) * W x :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl

end Core

/-- **One step of the bound for `‖π‖²`.** In a nondegenerate step `‖π‖²` grows by
`(x − μ)²/v`, whose mean under `N(μ, v)` is `1`. -/
lemma err_step {Q : E →L[ℝ] E} (hQ : IsOProj Q) {π : E} (hπ : Q π = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (a : E) {A : ℝ} (hA : 0 ≤ A) (U V : ℝ → ℝ≥0∞)
    (hUV : ∀ x, (Q a = 0 → x = ⟪π, a⟫) →
      U x ≤ V x + ENNReal.ofReal (A + ρ / 2 * ‖pistep π Q a x‖ ^ 2)) :
    ∫⁻ x, U x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) ≤
      ∫⁻ x, V x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) +
        ENNReal.ofReal (A + ρ / 2 * (‖π‖ ^ 2 + 1)) := by
  by_cases hQa : Q a = 0
  · have hx := hUV ⟪π, a⟫ (fun _ => rfl)
    rw [pistep_of_eq_zero π Q hQa] at hx
    rw [hQa, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      gaussianReal_zero_var]
    rw [lintegral_dirac, lintegral_dirac]
    refine hx.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    linarith
  · have hn : 0 < ‖Q a‖ ^ 2 := pow_pos (norm_pos_iff.2 hQa) 2
    have hv : Real.toNNReal (‖Q a‖ ^ 2) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hn
    have hcv : ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ) = ‖Q a‖ ^ 2 := Real.coe_toNNReal _ hn.le
    have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (A + ρ / 2 * ‖π‖ ^ 2 +
        ρ / 2 * ((x - ⟪π, a⟫) ^ 2 / ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul
        (((measurable_id.sub measurable_const).pow_const 2).div_const _)))
    calc ∫⁻ x, U x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2)))
        ≤ ∫⁻ x, (V x + ENNReal.ofReal (A + ρ / 2 * ‖π‖ ^ 2 +
            ρ / 2 * ((x - ⟪π, a⟫) ^ 2 / ((Real.toNNReal (‖Q a‖ ^ 2) : ℝ≥0) : ℝ))))
            ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) := by
          refine lintegral_mono fun x => ?_
          have hx := hUV x (fun h0 => absurd h0 hQa)
          rw [hQ.norm_pistep hπ hQa x] at hx
          rw [hcv]
          refine hx.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
          ring
      _ = ∫⁻ x, V x ∂(gaussianReal ⟪π, a⟫ (Real.toNNReal (‖Q a‖ ^ 2))) +
            ENNReal.ofReal (A + ρ / 2 * ‖π‖ ^ 2 + ρ / 2) := by
          rw [lintegral_add_right _ hmeas, lintegral_add_mul_sq_div_gaussianReal _ hv
            (add_nonneg hA (mul_nonneg (by linarith) (sq_nonneg _))) (by linarith)]
      _ = _ := by
          congr 2
          ring

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Gauss.Joint ====================

section

/-!
# Comparison of the shared and the independent model along a run

Zhou, Suzuki, arXiv:2611.05813, proof of Theorem 3 (pp. 19–22), in sequential form. Fix the seed.

* `seqJ` is the sequential value in the shared model of a terminal function that may depend on
  the final joint state `(π, π_l, π_f)`; for a function of the record alone it is `seqSh`.
* `Frozen` records that the spans `L_t`, `F_t` of the vectors used so far lie in the local and the
  far span of every record that agrees with the current one on the rounds that are complete.
  Together with `Core` it is preserved by every step (`step_data_local`, `step_data_far`), by
  non-anticipation.
* `seqJ_tilt`: `E_sh[F e^{c − Φ_T/2}] ≤ e^{c + ρ n − Φ/2} E_ind[F]` for `n` remaining steps.
* `seqJ_err`: `E_sh[G + (c' + Φ_T/2)₊] ≤ E_sh[G] + c' + (ρ/2)(‖π‖² + n)`.
* `seqSh_le_seqInd`: for `0 ≤ F ≤ 1`, `E_sh[F] ≤ E_ind[F] + (3/2) ρ M` with `M` the number of
  scalar measurements, from `F ≤ F e^{−θ} + θ₊` with `θ = ρ M + Φ_T/2`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-- The sequential value, in the shared model, of a terminal function of the record and of the
final joint state. The states of the independent model are carried along the run. -/
noncomputable def seqJ (P : MeasProcess E O q m) (ω : O) (T : Rec q m → E → E → E → ℝ≥0∞) :
    List (Idx q m) → Rec q m → E → (E →L[ℝ] E) → E → (E →L[ℝ] E) → E → (E →L[ℝ] E) → ℝ≥0∞
  | [], z, π, _, πl, _, πf, _ => T z π πl πf
  | i :: rest, z, π, Q, πl, Ql, πf, Qf =>
      if P.label i.1 (ω, z) then
        ∫⁻ x, seqJ P ω T rest (upd z i x) (pistep π Q (P.batch i.1 (ω, z) i.2) x)
            (Qstep Q (P.batch i.1 (ω, z) i.2)) (pistep πl Ql (P.batch i.1 (ω, z) i.2) x)
            (Qstep Ql (P.batch i.1 (ω, z) i.2)) πf Qf
          ∂(gaussianReal ⟪π, P.batch i.1 (ω, z) i.2⟫
            (Real.toNNReal (‖Q (P.batch i.1 (ω, z) i.2)‖ ^ 2)))
      else
        ∫⁻ x, seqJ P ω T rest (upd z i x) (pistep π Q (P.batch i.1 (ω, z) i.2) x)
            (Qstep Q (P.batch i.1 (ω, z) i.2)) πl Ql (pistep πf Qf (P.batch i.1 (ω, z) i.2) x)
            (Qstep Qf (P.batch i.1 (ω, z) i.2))
          ∂(gaussianReal ⟪π, P.batch i.1 (ω, z) i.2⟫
            (Real.toNNReal (‖Q (P.batch i.1 (ω, z) i.2)‖ ^ 2)))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a function of the record alone, the joint value is the value in the shared model. -/
lemma seqJ_const (P : MeasProcess E O q m) (ω : O) (F : Rec q m → ℝ≥0∞) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (π : E) (Q : E →L[ℝ] E) (πl : E) (Ql : E →L[ℝ] E)
      (πf : E) (Qf : E →L[ℝ] E),
      seqJ P ω (fun z _ _ _ => F z) steps z π Q πl Ql πf Qf = seqSh P ω F steps z π Q := by
  intro steps
  induction steps with
  | nil => intro z π Q πl Ql πf Qf; rfl
  | cons i rest ih =>
    intro z π Q πl Ql πf Qf
    rw [seqJ, seqSh]
    split_ifs
    · exact lintegral_congr fun x => ih _ _ _ _ _ _ _
    · exact lintegral_congr fun x => ih _ _ _ _ _ _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma seqJ_mono (P : MeasProcess E O q m) (ω : O) {T T' : Rec q m → E → E → E → ℝ≥0∞}
    (hT : ∀ z π πl πf, T z π πl πf ≤ T' z π πl πf) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (π : E) (Q : E →L[ℝ] E) (πl : E) (Ql : E →L[ℝ] E)
      (πf : E) (Qf : E →L[ℝ] E),
      seqJ P ω T steps z π Q πl Ql πf Qf ≤ seqJ P ω T' steps z π Q πl Ql πf Qf := by
  intro steps
  induction steps with
  | nil => intro z π Q πl Ql πf Qf; exact hT z π πl πf
  | cons i rest ih =>
    intro z π Q πl Ql πf Qf
    rw [seqJ, seqJ]
    split_ifs
    · exact lintegral_mono fun x => ih _ _ _ _ _ _ _
    · exact lintegral_mono fun x => ih _ _ _ _ _ _ _

/-! ## The spans of the vectors used so far -/

/-- `L_t` and `F_t` lie in the local and the far span of every record that agrees with `z` on the
rounds preceding all remaining steps. -/
def Frozen (P : MeasProcess E O q m) (ω : O) (steps : List (Idx q m)) (z : Rec q m)
    (Lt Ft : Submodule ℝ E) : Prop :=
  ∀ z' : Rec q m, (∀ j : Fin q, (∀ i ∈ steps, j < i.1) → z' j = z j) →
    Lt ≤ P.localSpan ω z' ∧ Ft ≤ P.farSpan ω z'

section Frozen

variable {P : MeasProcess E O q m} {ω : O} {i : Idx q m} {rest steps : List (Idx q m)}
  {z : Rec q m} {Lt Ft : Submodule ℝ E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma Frozen.init : Frozen P ω steps z ⊥ ⊥ := fun _ _ => ⟨bot_le, bot_le⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma Frozen.self (h : Frozen P ω steps z Lt Ft) :
    Lt ≤ P.localSpan ω z ∧ Ft ≤ P.farSpan ω z :=
  h z fun _ _ => rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma Frozen.step (h : Frozen P ω (i :: rest) z Lt Ft) (hpw : ∀ i' ∈ rest, i.1 ≤ i'.1) (x : ℝ)
    (z' : Rec q m) (hz' : ∀ j : Fin q, (∀ i' ∈ rest, j < i'.1) → z' j = upd z i x j) :
    (Lt ≤ P.localSpan ω z' ∧ Ft ≤ P.farSpan ω z') ∧
      P.label i.1 (ω, z') = P.label i.1 (ω, z) ∧ P.batch i.1 (ω, z') = P.batch i.1 (ω, z) := by
  have hlt : ∀ j, j < i.1 → z' j = z j := by
    intro j hj
    rw [hz' j (fun i' hi' => lt_of_lt_of_le hj (hpw i' hi')), upd_row_of_ne _ _ _ (ne_of_lt hj)]
  exact ⟨h z' fun j hj => hlt j (hj i List.mem_cons_self),
    P.label_nonanticipating i.1 ω z' z hlt, P.batch_nonanticipating i.1 ω z' z hlt⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma Frozen.step_local (h : Frozen P ω (i :: rest) z Lt Ft) (hpw : ∀ i' ∈ rest, i.1 ≤ i'.1)
    (hlab : P.label i.1 (ω, z) = true) (x : ℝ) :
    Frozen P ω rest (upd z i x) (Lt ⊔ Submodule.span ℝ {P.batch i.1 (ω, z) i.2}) Ft := by
  intro z' hz'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.step hpw x z' hz'
  refine ⟨sup_le h1 ?_, h2⟩
  rw [Submodule.span_singleton_le_iff_mem]
  have hmem : P.batch i.1 (ω, z) i.2 ∈
      {a | ∃ k b, P.label k (ω, z') = true ∧ P.batch k (ω, z') b = a} :=
    ⟨i.1, i.2, by rw [h3, hlab], by rw [h4]⟩
  exact Submodule.subset_span hmem

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma Frozen.step_far (h : Frozen P ω (i :: rest) z Lt Ft) (hpw : ∀ i' ∈ rest, i.1 ≤ i'.1)
    (hlab : P.label i.1 (ω, z) = false) (x : ℝ) :
    Frozen P ω rest (upd z i x) Lt (Ft ⊔ Submodule.span ℝ {P.batch i.1 (ω, z) i.2}) := by
  intro z' hz'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.step hpw x z' hz'
  refine ⟨h1, sup_le h2 ?_⟩
  rw [Submodule.span_singleton_le_iff_mem]
  have hmem : P.batch i.1 (ω, z) i.2 ∈
      {a | ∃ k b, P.label k (ω, z') = false ∧ P.batch k (ω, z') b = a} :=
    ⟨i.1, i.2, by rw [h3, hlab], by rw [h4]⟩
  exact Submodule.subset_span hmem

end Frozen

/-! ## One step of the run -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma abs_inner_swap {L F : Submodule ℝ E} {ρ : ℝ}
    (h : ∀ x ∈ L, ∀ y ∈ F, |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖) :
    ∀ y ∈ F, ∀ x ∈ L, |⟪y, x⟫| ≤ ρ * ‖y‖ * ‖x‖ := by
  intro y hy x hx
  rw [real_inner_comm, mul_right_comm]
  exact h x hx y hy

omit [BorelSpace E] in
lemma sep_abs (P : MeasProcess E O q m) (ω : O) {ρ : ℝ}
    (hsep : ∀ z : Rec q m,
      ‖(P.localSpan ω z).starProjection ∘L (P.farSpan ω z).starProjection‖ ≤ ρ) (z : Rec q m) :
    ∀ x ∈ P.localSpan ω z, ∀ y ∈ P.farSpan ω z, |⟪x, y⟫| ≤ ρ * ‖x‖ * ‖y‖ :=
  fun _ hx _ hy => abs_inner_le_of_sep (hsep z) hx hy

section StepData

variable (P : MeasProcess E O q m) (ω : O) {ρ : ℝ} {i : Idx q m} {rest : List (Idx q m)}
  {z : Rec q m} {π πl πf : E} {Q Ql Qf : E →L[ℝ] E} {Lt Ft : Submodule ℝ E}

omit [BorelSpace E] in
/-- A step labelled local: the comparison of the variances, and the invariants after the step. -/
lemma step_data_local (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ z : Rec q m,
      ‖(P.localSpan ω z).starProjection ∘L (P.farSpan ω z).starProjection‖ ≤ ρ)
    (hpw : ∀ i' ∈ rest, i.1 ≤ i'.1) (hC : Core π Q πl Ql πf Qf Lt Ft)
    (hFr : Frozen P ω (i :: rest) z Lt Ft) (hlab : P.label i.1 (ω, z) = true) :
    (1 - ρ) * ‖Ql (P.batch i.1 (ω, z) i.2)‖ ^ 2 ≤ ‖Q (P.batch i.1 (ω, z) i.2)‖ ^ 2 ∧
      ∀ x : ℝ,
        Core (pistep π Q (P.batch i.1 (ω, z) i.2) x) (Qstep Q (P.batch i.1 (ω, z) i.2))
          (pistep πl Ql (P.batch i.1 (ω, z) i.2) x) (Qstep Ql (P.batch i.1 (ω, z) i.2)) πf Qf
          (Lt ⊔ Submodule.span ℝ {P.batch i.1 (ω, z) i.2}) Ft ∧
        Frozen P ω rest (upd z i x) (Lt ⊔ Submodule.span ℝ {P.batch i.1 (ω, z) i.2}) Ft := by
  obtain ⟨hLt, hFt⟩ := hFr.self
  have haL : P.batch i.1 (ω, z) i.2 ∈ P.localSpan ω z := by
    have hmem : P.batch i.1 (ω, z) i.2 ∈
        {a | ∃ k b, P.label k (ω, z) = true ∧ P.batch k (ω, z) b = a} := ⟨i.1, i.2, hlab, rfl⟩
    exact Submodule.subset_span hmem
  have hvar := hC.var_le hρ0 (by linarith) (sep_abs P ω hsep z) hLt hFt haL
  exact ⟨hvar, fun x =>
    ⟨hC.step (hC.Ql_eq_zero_of_var_le hρ1 hvar) x, hFr.step_local hpw hlab x⟩⟩

omit [BorelSpace E] in
/-- A step labelled far. -/
lemma step_data_far (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ z : Rec q m,
      ‖(P.localSpan ω z).starProjection ∘L (P.farSpan ω z).starProjection‖ ≤ ρ)
    (hpw : ∀ i' ∈ rest, i.1 ≤ i'.1) (hC : Core π Q πl Ql πf Qf Lt Ft)
    (hFr : Frozen P ω (i :: rest) z Lt Ft) (hlab : P.label i.1 (ω, z) = false) :
    (1 - ρ) * ‖Qf (P.batch i.1 (ω, z) i.2)‖ ^ 2 ≤ ‖Q (P.batch i.1 (ω, z) i.2)‖ ^ 2 ∧
      ∀ x : ℝ,
        Core (pistep π Q (P.batch i.1 (ω, z) i.2) x) (Qstep Q (P.batch i.1 (ω, z) i.2)) πl Ql
          (pistep πf Qf (P.batch i.1 (ω, z) i.2) x) (Qstep Qf (P.batch i.1 (ω, z) i.2))
          Lt (Ft ⊔ Submodule.span ℝ {P.batch i.1 (ω, z) i.2}) ∧
        Frozen P ω rest (upd z i x) Lt (Ft ⊔ Submodule.span ℝ {P.batch i.1 (ω, z) i.2}) := by
  obtain ⟨hLt, hFt⟩ := hFr.self
  have haF : P.batch i.1 (ω, z) i.2 ∈ P.farSpan ω z := by
    have hmem : P.batch i.1 (ω, z) i.2 ∈
        {a | ∃ k b, P.label k (ω, z) = false ∧ P.batch k (ω, z) b = a} := ⟨i.1, i.2, hlab, rfl⟩
    exact Submodule.subset_span hmem
  have hvar := hC.symm.var_le hρ0 (by linarith) (abs_inner_swap (sep_abs P ω hsep z)) hFt hLt haF
  exact ⟨hvar, fun x =>
    ⟨(hC.symm.step (hC.symm.Ql_eq_zero_of_var_le hρ1 hvar) x).symm, hFr.step_far hpw hlab x⟩⟩

end StepData

/-! ## The two inductions -/

omit [BorelSpace E] in
/-- **The tilted comparison.** `E_sh[F e^{c − Φ_T/2}] ≤ e^{c + ρ n − Φ/2} E_ind[F]`, where `n` is
the number of remaining steps. -/
theorem seqJ_tilt (P : MeasProcess E O q m) (ω : O) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ z : Rec q m,
      ‖(P.localSpan ω z).starProjection ∘L (P.farSpan ω z).starProjection‖ ≤ ρ)
    (F : Rec q m → ℝ≥0∞) (c : ℝ) :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (π : E) (Q : E →L[ℝ] E) (πl : E) (Ql : E →L[ℝ] E)
      (πf : E) (Qf : E →L[ℝ] E) (Lt Ft : Submodule ℝ E),
      steps.Pairwise (fun i j => i.1 ≤ j.1) → Core π Q πl Ql πf Qf Lt Ft →
      Frozen P ω steps z Lt Ft →
      seqJ P ω (fun z π πl πf => F z * ENNReal.ofReal (Real.exp (c - Phi π πl πf / 2)))
          steps z π Q πl Ql πf Qf ≤
        ENNReal.ofReal (Real.exp (c + ρ * (steps.length : ℝ) - Phi π πl πf / 2)) *
          seqInd P ω F steps z πl Ql πf Qf := by
  intro steps
  induction steps with
  | nil =>
    intro z π Q πl Ql πf Qf Lt Ft _ _ _
    simp only [seqJ, seqInd, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    rw [mul_comm]
  | cons i rest ih =>
    intro z π Q πl Ql πf Qf Lt Ft hpw hC hFr
    rw [List.pairwise_cons] at hpw
    have hlen : c + ρ * ((i :: rest).length : ℝ) = c + ρ * (rest.length : ℝ) + ρ := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen]
    by_cases hlab : P.label i.1 (ω, z) = true
    · obtain ⟨hvar, hstep⟩ := step_data_local P ω hρ0 hρ1 hsep hpw.1 hC hFr hlab
      rw [seqJ, if_pos hlab, seqInd, if_pos hlab]
      refine hC.tilt_step hρ0 hρ1 hvar (c + ρ * (rest.length : ℝ)) _ _ fun x _ => ?_
      exact ih _ _ _ _ _ _ _ _ _ hpw.2 (hstep x).1 (hstep x).2
    · have hlab' : P.label i.1 (ω, z) = false := by simpa using hlab
      obtain ⟨hvar, hstep⟩ := step_data_far P ω hρ0 hρ1 hsep hpw.1 hC hFr hlab'
      rw [seqJ, if_neg hlab, seqInd, if_neg hlab, Phi_comm π πl πf]
      refine hC.symm.tilt_step hρ0 hρ1 hvar (c + ρ * (rest.length : ℝ)) _ _ fun x _ => ?_
      rw [Phi_comm _ _ πl]
      exact ih _ _ _ _ _ _ _ _ _ hpw.2 (hstep x).1 (hstep x).2

omit [BorelSpace E] in
/-- **The error term.** `E_sh[G + (c' + Φ_T/2)₊] ≤ E_sh[G] + c' + (ρ/2)(‖π‖² + n)`. -/
theorem seqJ_err (P : MeasProcess E O q m) (ω : O) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ z : Rec q m,
      ‖(P.localSpan ω z).starProjection ∘L (P.farSpan ω z).starProjection‖ ≤ ρ)
    (G : Rec q m → E → E → E → ℝ≥0∞) {c' : ℝ} (hc' : 0 ≤ c') :
    ∀ (steps : List (Idx q m)) (z : Rec q m) (π : E) (Q : E →L[ℝ] E) (πl : E) (Ql : E →L[ℝ] E)
      (πf : E) (Qf : E →L[ℝ] E) (Lt Ft : Submodule ℝ E),
      steps.Pairwise (fun i j => i.1 ≤ j.1) → Core π Q πl Ql πf Qf Lt Ft →
      Frozen P ω steps z Lt Ft →
      seqJ P ω (fun z π πl πf => G z π πl πf + ENNReal.ofReal (c' + Phi π πl πf / 2))
          steps z π Q πl Ql πf Qf ≤
        seqJ P ω G steps z π Q πl Ql πf Qf +
          ENNReal.ofReal (c' + ρ / 2 * (‖π‖ ^ 2 + (steps.length : ℝ))) := by
  intro steps
  induction steps with
  | nil =>
    intro z π Q πl Ql πf Qf Lt Ft _ hC hFr
    simp only [seqJ, List.length_nil, Nat.cast_zero, add_zero]
    obtain ⟨hLt, hFt⟩ := hFr.self
    have h := hC.phi_le hρ0 (sep_abs P ω hsep z) hLt hFt
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    linarith
  | cons i rest ih =>
    intro z π Q πl Ql πf Qf Lt Ft hpw hC hFr
    rw [List.pairwise_cons] at hpw
    have hlen : c' + ρ / 2 * (‖π‖ ^ 2 + ((i :: rest).length : ℝ)) =
        c' + ρ / 2 * (rest.length : ℝ) + ρ / 2 * (‖π‖ ^ 2 + 1) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen]
    have hA : 0 ≤ c' + ρ / 2 * (rest.length : ℝ) :=
      add_nonneg hc' (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    by_cases hlab : P.label i.1 (ω, z) = true
    · obtain ⟨-, hstep⟩ := step_data_local P ω hρ0 hρ1 hsep hpw.1 hC hFr hlab
      rw [seqJ, if_pos hlab, seqJ, if_pos hlab]
      refine err_step hC.hQ hC.Qπ hρ0 _ hA _ _ fun x _ => ?_
      refine (ih _ _ _ _ _ _ _ _ _ hpw.2 (hstep x).1 (hstep x).2).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      ring
    · have hlab' : P.label i.1 (ω, z) = false := by simpa using hlab
      obtain ⟨-, hstep⟩ := step_data_far P ω hρ0 hρ1 hsep hpw.1 hC hFr hlab'
      rw [seqJ, if_neg hlab, seqJ, if_neg hlab]
      refine err_step hC.hQ hC.Qπ hρ0 _ hA _ _ fun x _ => ?_
      refine (ih _ _ _ _ _ _ _ _ _ hpw.2 (hstep x).1 (hstep x).2).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      ring

/-! ## The comparison for a fixed seed -/

/-- `t ≤ t e^{−θ} + θ₊` for `0 ≤ t ≤ 1`. -/
lemma le_mul_exp_neg_add {t : ℝ≥0∞} (ht : t ≤ 1) (θ : ℝ) :
    t ≤ t * ENNReal.ofReal (Real.exp (-θ)) + ENNReal.ofReal θ := by
  rcases le_or_gt θ 0 with h | h
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-θ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    calc t = t * 1 := (mul_one t).symm
      _ ≤ t * ENNReal.ofReal (Real.exp (-θ)) := mul_le_mul' le_rfl h1
      _ ≤ _ := le_self_add
  · have h1 : 1 - Real.exp (-θ) ≤ θ := by linarith [Real.add_one_le_exp (-θ)]
    have h2 : 0 ≤ 1 - Real.exp (-θ) := by
      have : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have h3 : ENNReal.ofReal (Real.exp (-θ)) + ENNReal.ofReal (1 - Real.exp (-θ)) = 1 := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le h2, add_sub_cancel, ENNReal.ofReal_one]
    calc t = t * (ENNReal.ofReal (Real.exp (-θ)) + ENNReal.ofReal (1 - Real.exp (-θ))) := by
          rw [h3, mul_one]
      _ = t * ENNReal.ofReal (Real.exp (-θ)) + t * ENNReal.ofReal (1 - Real.exp (-θ)) :=
          mul_add _ _ _
      _ ≤ t * ENNReal.ofReal (Real.exp (-θ)) + 1 * ENNReal.ofReal θ :=
          add_le_add le_rfl (mul_le_mul' ht (ENNReal.ofReal_le_ofReal h1))
      _ = _ := by rw [one_mul]

omit [BorelSpace E] in
/-- **Theorem 3 for a fixed seed, in sequential form.** For `0 ≤ F ≤ 1` the value in the shared
model exceeds the value in the independent model by at most `(3/2) ρ M`. -/
theorem seqSh_le_seqInd (P : MeasProcess E O q m) (ω : O) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1 / 2)
    (hsep : ∀ z : Rec q m,
      ‖(P.localSpan ω z).starProjection ∘L (P.farSpan ω z).starProjection‖ ≤ ρ)
    {F : Rec q m → ℝ≥0∞} (hF1 : ∀ z, F z ≤ 1) :
    seqSh P ω F (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E) ≤
      seqInd P ω F (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E) 0 (ContinuousLinearMap.id ℝ E) +
        ENNReal.ofReal (3 / 2 * ρ * ((allIdx q m).length : ℝ)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((allIdx q m).length : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  have hpt : ∀ (z : Rec q m) (π πl πf : E), F z ≤
      F z * ENNReal.ofReal (Real.exp (-(ρ * M) - Phi π πl πf / 2)) +
        ENNReal.ofReal (ρ * M + Phi π πl πf / 2) := by
    intro z π πl πf
    have e : -(ρ * M) - Phi π πl πf / 2 = -(ρ * M + Phi π πl πf / 2) := by ring
    rw [e]
    exact le_mul_exp_neg_add (hF1 z) _
  have hinit : Frozen P ω (allIdx q m) (0 : Rec q m) (⊥ : Submodule ℝ E) ⊥ := Frozen.init
  calc seqSh P ω F (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E)
      = seqJ P ω (fun z _ _ _ => F z) (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E) 0
          (ContinuousLinearMap.id ℝ E) 0 (ContinuousLinearMap.id ℝ E) :=
        (seqJ_const P ω F _ _ _ _ _ _ _ _).symm
    _ ≤ seqJ P ω (fun z π πl πf =>
          F z * ENNReal.ofReal (Real.exp (-(ρ * M) - Phi π πl πf / 2)) +
            ENNReal.ofReal (ρ * M + Phi π πl πf / 2)) (allIdx q m) 0 0
          (ContinuousLinearMap.id ℝ E) 0 (ContinuousLinearMap.id ℝ E) 0
          (ContinuousLinearMap.id ℝ E) :=
        seqJ_mono P ω hpt _ _ _ _ _ _ _ _
    _ ≤ seqJ P ω (fun z π πl πf =>
          F z * ENNReal.ofReal (Real.exp (-(ρ * M) - Phi π πl πf / 2))) (allIdx q m) 0 0
          (ContinuousLinearMap.id ℝ E) 0 (ContinuousLinearMap.id ℝ E) 0
          (ContinuousLinearMap.id ℝ E) +
        ENNReal.ofReal (ρ * M + ρ / 2 * (‖(0 : E)‖ ^ 2 + ((allIdx q m).length : ℝ))) :=
        seqJ_err P ω hρ0 hρ1 hsep _ (mul_nonneg hρ0 hM0) _ _ _ _ _ _ _ _ ⊥ ⊥ pairwise_allIdx
          Core.init hinit
    _ ≤ ENNReal.ofReal (Real.exp (-(ρ * M) + ρ * ((allIdx q m).length : ℝ) -
            Phi (0 : E) 0 0 / 2)) *
          seqInd P ω F (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E) 0
            (ContinuousLinearMap.id ℝ E) +
        ENNReal.ofReal (ρ * M + ρ / 2 * (‖(0 : E)‖ ^ 2 + ((allIdx q m).length : ℝ))) :=
        add_le_add (seqJ_tilt P ω hρ0 hρ1 hsep F (-(ρ * M)) _ _ _ _ _ _ _ _ ⊥ ⊥ pairwise_allIdx
          Core.init hinit) le_rfl
    _ = _ := by
        rw [← hM, Phi_zero, norm_zero]
        have e1 : -(ρ * M) + ρ * M - 0 / 2 = 0 := by ring
        have e2 : ρ * M + ρ / 2 * (0 ^ 2 + M) = 3 / 2 * ρ * M := by ring
        rw [e1, e2, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end SampQueryLB.Dev.Gauss

end

-- ==================== P2M.SampQueryLB.Theorem3 ====================

section

/-!
# Theorem 3: Gaussian decoupling under subspace separation

Zhou, Suzuki, arXiv:2611.05813, Theorem 3 (p. 19): if along every transcript the spans of the
local and of the far measurement vectors satisfy `‖P_L P_F‖ ≤ ρ < 1/2`, then the laws of the full
transcript in the shared and in the independent model are within `(3/2) ρ M` in total variation,
`M` the total number of scalar measurements; hence so are the laws of every measurable function of
the transcript.

The comparison for a fixed seed is `seqSh_le_seqInd`. Here the two laws are written as integrals
over the seed of the sequential values (`seqSh_eq`, `seqInd_eq`, `record_eq_run`), and the one-sided
bound for a measurable set and for its complement gives the two-sided bound.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling
open scoped RealInnerProductSpace ENNReal NNReal

namespace SampQueryLB.Dev.Gauss

open SampQueryLB.WarmSLC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {O : Type*} [MeasurableSpace O] {q : ℕ} {m : Fin q → ℕ}

/-! ## Measurability of the record -/

lemma measurable_step (P : MeasProcess E O q m) :
    Measurable fun p : (O × E × E) × Rec q m => P.step p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun b => ?_
  unfold MeasProcess.step
  have hz : Measurable fun p : (O × E × E) × Rec q m => ((p.1.1, p.2) : O × Rec q m) :=
    (measurable_fst.fst).prodMk measurable_snd
  have hlab : Measurable fun p : (O × E × E) × Rec q m => P.label k (p.1.1, p.2) :=
    (P.label_measurable k).comp hz
  have hbat : Measurable fun p : (O × E × E) × Rec q m => P.batch k (p.1.1, p.2) b :=
    (measurable_pi_apply b).comp ((P.batch_measurable k).comp hz)
  refine Measurable.ite (measurableSet_eq_fun hlab measurable_const) ?_ ?_
  · exact (measurable_fst.snd.fst).inner hbat
  · exact (measurable_fst.snd.snd).inner hbat

lemma measurable_iterate_step (P : MeasProcess E O q m) (n : ℕ) :
    Measurable fun p : O × E × E => (P.step p.1 p.2.1 p.2.2)^[n] 0 := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact measurable_const
  | succ n ih =>
    have h : (fun p : O × E × E => (P.step p.1 p.2.1 p.2.2)^[n + 1] 0) =
        fun p => P.step p.1 p.2.1 p.2.2 ((P.step p.1 p.2.1 p.2.2)^[n] 0) := by
      funext p
      rw [Function.iterate_succ_apply']
    rw [h]
    exact (measurable_step P).comp (measurable_id.prodMk ih)

/-- The record is jointly measurable in the seed and the two hidden vectors. -/
lemma measurable_record (P : MeasProcess E O q m) :
    Measurable fun p : O × E × E => P.record p.1 p.2.1 p.2.2 :=
  measurable_iterate_step P q

/-! ## The two laws as integrals of sequential values -/

lemma length_allIdx : (allIdx q m).length = ∑ k, m k := by
  unfold allIdx
  rw [List.length_flatMap, Fin.sum_univ_def]
  simp

lemma sh_inner_eq (P : MeasProcess E O q m) (ω : O) {F : Rec q m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, F (P.record ω G G) ∂(stdGaussian E) =
      seqSh P ω F (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E) := by
  rw [seqSh_eq P ω hF (allIdx q m) 0 0 _ IsOProj.id]
  refine lintegral_congr fun G => ?_
  rw [record_eq_run]
  simp

lemma ind_inner_eq (P : MeasProcess E O q m) (ω : O) {F : Rec q m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G : E × E, F (P.record ω G.1 G.2) ∂((stdGaussian E).prod (stdGaussian E)) =
      seqInd P ω F (allIdx q m) 0 0 (ContinuousLinearMap.id ℝ E) 0
        (ContinuousLinearMap.id ℝ E) := by
  rw [seqInd_eq P ω hF (allIdx q m) 0 0 _ 0 _ IsOProj.id IsOProj.id]
  refine lintegral_congr fun G => ?_
  rw [record_eq_run]
  simp

lemma shLaw_apply (P : MeasProcess E O q m) (μO : Measure O) [IsProbabilityMeasure μO]
    {A : Set (O × Rec q m)} (hA : MeasurableSet A) :
    P.shLaw μO A = ∫⁻ ω, ∫⁻ G, A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, P.record ω G G)
      ∂(stdGaussian E) ∂μO := by
  have hg : Measurable fun p : O × E => ((p.1, P.record p.1 p.2 p.2) : O × Rec q m) :=
    measurable_fst.prodMk
      ((measurable_record P).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))
  have hind : Measurable (A.indicator (1 : O × Rec q m → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA]
  unfold MeasProcess.shLaw
  rw [lintegral_map hind hg]
  exact lintegral_prod
    (fun p : O × E => A.indicator (1 : O × Rec q m → ℝ≥0∞) (p.1, P.record p.1 p.2 p.2))
    (hind.comp hg).aemeasurable

lemma indLaw_apply (P : MeasProcess E O q m) (μO : Measure O) [IsProbabilityMeasure μO]
    {A : Set (O × Rec q m)} (hA : MeasurableSet A) :
    P.indLaw μO A = ∫⁻ ω, ∫⁻ G : E × E,
      A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, P.record ω G.1 G.2)
        ∂((stdGaussian E).prod (stdGaussian E)) ∂μO := by
  have hg : Measurable fun p : O × E × E => ((p.1, P.record p.1 p.2.1 p.2.2) : O × Rec q m) :=
    measurable_fst.prodMk (measurable_record P)
  have hind : Measurable (A.indicator (1 : O × Rec q m → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA]
  unfold MeasProcess.indLaw
  rw [lintegral_map hind hg]
  exact lintegral_prod
    (fun p : O × E × E => A.indicator (1 : O × Rec q m → ℝ≥0∞) (p.1, P.record p.1 p.2.1 p.2.2))
    (hind.comp hg).aemeasurable

/-- The one-sided bound for a measurable set of transcripts. -/
theorem shLaw_le (P : MeasProcess E O q m) (μO : Measure O) [IsProbabilityMeasure μO] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ (w : O) (z : Rec q m),
      ‖(P.localSpan w z).starProjection ∘L (P.farSpan w z).starProjection‖ ≤ ρ)
    {A : Set (O × Rec q m)} (hA : MeasurableSet A) :
    P.shLaw μO A ≤ P.indLaw μO A + ENNReal.ofReal (3 / 2 * ρ * ∑ k, (m k : ℝ)) := by
  have hlen : ((allIdx q m).length : ℝ) = ∑ k, (m k : ℝ) := by
    rw [length_allIdx]
    push_cast
    rfl
  rw [shLaw_apply P μO hA, indLaw_apply P μO hA]
  calc ∫⁻ ω, ∫⁻ G, A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, P.record ω G G)
        ∂(stdGaussian E) ∂μO
      ≤ ∫⁻ ω, (∫⁻ G : E × E, A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, P.record ω G.1 G.2)
          ∂((stdGaussian E).prod (stdGaussian E)) +
            ENNReal.ofReal (3 / 2 * ρ * ∑ k, (m k : ℝ))) ∂μO := by
        refine lintegral_mono fun ω => ?_
        have hF : Measurable fun z : Rec q m =>
            A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, z) :=
          (measurable_one.indicator hA).comp measurable_prodMk_left
        have hF1 : ∀ z : Rec q m, A.indicator (1 : O × Rec q m → ℝ≥0∞) (ω, z) ≤ 1 := by
          intro z
          by_cases h : (ω, z) ∈ A <;> simp [h]
        rw [sh_inner_eq P ω hF, ind_inner_eq P ω hF, ← hlen]
        exact seqSh_le_seqInd P ω hρ0 hρ1 (hsep ω) hF1
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Theorem 3 (Gaussian decoupling under subspace separation).** -/
theorem theorem_3_main (μO : Measure O) [IsProbabilityMeasure μO]
    (_hq : 1 ≤ q) (P : MeasProcess E O q m) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ (w : O) (z : Rec q m),
      ‖(P.localSpan w z).starProjection ∘L (P.farSpan w z).starProjection‖ ≤ ρ) :
    ∀ (β : Type) [MeasurableSpace β] (f : O × Rec q m → β), Measurable f →
      TVAtMost ((P.shLaw μO).map f) ((P.indLaw μO).map f) (3 / 2 * ρ * ∑ k, (m k : ℝ)) := by
  intro β _ f hf s hs
  have hε : 0 ≤ 3 / 2 * ρ * ∑ k, (m k : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hρ0) (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)
  have : IsProbabilityMeasure (P.shLaw μO) := by
    unfold MeasProcess.shLaw
    exact Measure.isProbabilityMeasure_map (measurable_fst.prodMk ((measurable_record P).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)))).aemeasurable
  have : IsProbabilityMeasure (P.indLaw μO) := by
    unfold MeasProcess.indLaw
    exact Measure.isProbabilityMeasure_map
      (measurable_fst.prodMk (measurable_record P)).aemeasurable
  have key : ∀ A : Set (O × Rec q m), MeasurableSet A →
      (P.shLaw μO).real A ≤ (P.indLaw μO).real A + 3 / 2 * ρ * ∑ k, (m k : ℝ) := by
    intro A hA
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      (shLaw_le P μO hρ0 hρ1 hsep hA)
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε] at h
    exact h
  have h1 := key _ (hf hs)
  have h2 := key _ (hf hs).compl
  rw [probReal_compl_eq_one_sub (hf hs), probReal_compl_eq_one_sub (hf hs)] at h2
  rw [map_measureReal_apply hf hs, map_measureReal_apply hf hs, abs_le]
  constructor <;> linarith

end SampQueryLB.Dev.Gauss

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory
open SampQueryLB.WarmSLC

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {O : Type*} [MeasurableSpace O] [StandardBorelSpace O] (μO : Measure O)
    [IsProbabilityMeasure μO] {q : ℕ} (hq : 1 ≤ q) {m : Fin q → ℕ} (P : MeasProcess E O q m)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hsep : ∀ (w : O) (z : Rec q m),
      ‖(P.localSpan w z).starProjection ∘L (P.farSpan w z).starProjection‖ ≤ ρ) :
    ∀ (β : Type) [MeasurableSpace β] (f : O × Rec q m → β), Measurable f →
      TVAtMost ((P.shLaw μO).map f) ((P.indLaw μO).map f) (3 / 2 * ρ * ∑ k, (m k : ℝ)) :=
  SampQueryLB.Dev.Gauss.theorem_3_main μO hq P ρ hρ0 hρ1 hsep

end
