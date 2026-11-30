-- Prove2me | solution 1 for Phillips.finite_sum_eventually_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:08.59569+00:00
-- url     : https://prove2.me/submissions/517f4c43-7611-4b07-9068-0fa481c9e14e

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
public import Theorems.hex_aa.hex_c7.Thm_Phillips_diagonal_tendsto_zero
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply
section
@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
namespace Phillips
attribute [local instance] Classical.propDecidable
variable {𝕜 : Type*} [RCLike 𝕜]
end Phillips
namespace Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
private theorem phase_mul (z : 𝕜) : phase z * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · exact div_mul_cancel₀ _ hz
private theorem norm_phase_le (z : 𝕜) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · have hn : ‖z‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hz)
    simpa only [phase, norm_div,
      RCLike.norm_of_nonneg (norm_nonneg z), div_self hn] using
      (le_refl (1 : ℝ))
private theorem finiteVector_apply (s : Finset ℕ) (c : ℕ → 𝕜) (k : ℕ) :
    finiteVector s c k = if k ∈ s then c k else 0 := by
  classical
  simp only [finiteVector, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply, e_apply, smul_eq_mul]
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    calc
      (∑ j ∈ s, c j * (if k = j then 1 else 0)) =
          c k * (if k = k then 1 else 0) := by
        apply Finset.sum_eq_single k
        · intro j hj hjk
          simp [Ne.symm hjk]
        · intro hnot
          exact (hnot hk).elim
      _ = c k := by simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hkj : k ≠ j := by
      intro h
      exact hk (h.symm ▸ hj)
    simp [hkj]
private theorem norm_eval_finiteVector
    (φ : Linfty 𝕜 →L[𝕜] 𝕜) (s : Finset ℕ) :
    ‖φ (finiteVector s (fun k => phase (φ (e k))))‖ =
      ∑ k ∈ s, ‖φ (e k)‖ := by
  have heval : φ (finiteVector s (fun k => phase (φ (e k)))) =
      ((∑ k ∈ s, ‖φ (e k)‖ : ℝ) : 𝕜) := by
    simp only [finiteVector, map_sum, map_smul, smul_eq_mul, phase_mul]
  rw [heval]
  exact RCLike.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
private theorem exists_block_operator
    (s : ℕ → Finset ℕ)
    (hs : ∀ i j k : ℕ, k ∈ s i → k ∈ s j → i = j)
    (c : ℕ → ℕ → 𝕜)
    (hc : ∀ i k : ℕ, ‖c i k‖ ≤ 1) :
    ∃ S : Linfty 𝕜 →L[𝕜] Linfty 𝕜,
      ∀ i : ℕ, S (e i) = finiteVector (s i) (c i) := by
  classical
  -- p k is the (unique, when it exists) block containing coordinate k.
  let p : ℕ → ℕ := fun k =>
    if h : ∃ i : ℕ, k ∈ s i then Classical.choose h else 0
  let w : ℕ → 𝕜 := fun k =>
    if ∃ i : ℕ, k ∈ s i then c (p k) k else 0
  have hw (k : ℕ) : ‖w k‖ ≤ 1 := by
    dsimp [w]
    by_cases h : ∃ i : ℕ, k ∈ s i
    · simpa only [if_pos h] using hc (p k) k
    · simp [h]
  have hbound (a : Linfty 𝕜) (k : ℕ) :
      ‖w k * a (p k)‖ ≤ ‖a‖ := by
    calc
      ‖w k * a (p k)‖ = ‖w k‖ * ‖a (p k)‖ := norm_mul _ _
      _ ≤ 1 * ‖a‖ :=
        mul_le_mul (hw k) (BoundedContinuousFunction.norm_coe_le_norm a (p k))
          (norm_nonneg _) (by positivity)
      _ = ‖a‖ := one_mul _
  let L : Linfty 𝕜 →ₗ[𝕜] Linfty 𝕜 :=
    { toFun := fun a =>
        BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun k => w k * a (p k)) ‖a‖ (hbound a)
      map_add' := by
        intro a b
        apply BoundedContinuousFunction.ext
        intro k
        change w k * (a (p k) + b (p k)) =
          w k * a (p k) + w k * b (p k)
        exact mul_add _ _ _
      map_smul' := by
        intro t a
        apply BoundedContinuousFunction.ext
        intro k
        change w k * (t * a (p k)) = t * (w k * a (p k))
        exact mul_left_comm _ _ _ }
  have hL (a : Linfty 𝕜) : ‖L a‖ ≤ 1 * ‖a‖ := by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg a)).2
    intro k
    exact hbound a k
  refine ⟨L.mkContinuous 1 hL, ?_⟩
  intro i
  apply BoundedContinuousFunction.ext
  intro k
  change w k * (e i) (p k) = finiteVector (s i) (c i) k
  rw [finiteVector_apply, e_apply]
  by_cases hk : k ∈ s i
  · have hex : ∃ j : ℕ, k ∈ s j := ⟨i, hk⟩
    have hp : p k = i := by
      dsimp [p]
      rw [dif_pos hex]
      exact hs _ _ k (Classical.choose_spec hex) hk
    simp [hk, w, hex, hp]
  · by_cases hex : ∃ j : ℕ, k ∈ s j
    · have hpk : k ∈ s (p k) := by
        dsimp [p]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      have hp : p k ≠ i := by
        intro h
        exact hk (h ▸ hpk)
      simp [hk, hp]
    · simp [w, hex, hk]
end Phillips
namespace Phillips
open Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
end Phillips
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]
namespace Phillips
theorem _root_.solution
    (μ : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜))
    (hμ : ∀ a : Linfty 𝕜, Tendsto (fun n => μ n a) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ s : Finset ℕ, (∑ k ∈ s, ‖μ n (e k)‖) < ε := by
  classical
  by_contra hnot
  have hbad : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ s : Finset ℕ, ε ≤ ∑ k ∈ s, ‖μ n (e k)‖ := by
    push Not at hnot
    exact hnot
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity

  -- A fixed finite set of coordinates has total mass tending to zero.
  have hfinite (F : Finset ℕ) :
      Tendsto (fun n => ∑ k ∈ F, ‖μ n (e k)‖) atTop (𝓝 (0 : ℝ)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert k F hk ih =>
        have hkzero : Tendsto (fun n => ‖μ n (e k)‖) atTop (𝓝 (0 : ℝ)) := by
          simpa only [norm_zero] using (hμ (e k)).norm
        simpa only [Finset.sum_insert hk, add_zero] using hkzero.add ih

  -- After excluding any finite set F, a sufficiently late bad functional
  -- still has a finite block of mass at least δ outside F.
  have hstep : ∀ (F : Finset ℕ) (N : ℕ),
      ∃ (n : ℕ) (s : Finset ℕ), N ≤ n ∧
        (∀ k ∈ s, k ∉ F) ∧ δ ≤ ∑ k ∈ s, ‖μ n (e k)‖ := by
    intro F N
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 (hfinite F)) δ hδ
    obtain ⟨n, hn, t, ht⟩ := hbad (max N K)
    have hnN : N ≤ n := (le_max_left N K).trans hn
    have hnK : K ≤ n := (le_max_right N K).trans hn
    have hFnonneg : 0 ≤ ∑ k ∈ F, ‖μ n (e k)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hFsmall : (∑ k ∈ F, ‖μ n (e k)‖) < δ := by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hFnonneg]
        using hK n hnK
    have hsubset : t ⊆ F ∪ (t \ F) := by
      intro k hk
      by_cases hkF : k ∈ F
      · exact Finset.mem_union.mpr (Or.inl hkF)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hk, hkF⟩))
    have hdisj : Disjoint F (t \ F) := by
      apply Finset.disjoint_left.mpr
      intro k hkF hkt
      exact (Finset.mem_sdiff.mp hkt).2 hkF
    have hmass : (∑ k ∈ t, ‖μ n (e k)‖) ≤
        (∑ k ∈ F, ‖μ n (e k)‖) + (∑ k ∈ t \ F, ‖μ n (e k)‖) := by
      calc
        (∑ k ∈ t, ‖μ n (e k)‖) ≤
            ∑ k ∈ F ∪ (t \ F), ‖μ n (e k)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun _ _ _ => norm_nonneg _)
        _ = (∑ k ∈ F, ‖μ n (e k)‖) + (∑ k ∈ t \ F, ‖μ n (e k)‖) :=
          Finset.sum_union hdisj
    refine ⟨n, t \ F, hnN, ?_, ?_⟩
    · intro k hk
      exact (Finset.mem_sdiff.mp hk).2
    · dsimp [δ] at hFsmall ⊢
      linarith only [ht, hFsmall, hmass]

  choose pick block hpick havoid hmass using hstep
  -- F i is the union of the blocks selected before stage i.
  let F : ℕ → Finset ℕ := Nat.rec ∅ (fun i F => F ∪ block F i)
  let s : ℕ → Finset ℕ := fun i => block (F i) i
  let r : ℕ → ℕ := fun i => pick (F i) i
  have hFs (i : ℕ) : F (i + 1) = F i ∪ s i := rfl
  have hFmono : Monotone F := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hFs]
    exact Finset.subset_union_left
  have hsF (i : ℕ) : s i ⊆ F (i + 1) := by
    rw [hFs]
    exact Finset.subset_union_right
  have hsavoid (i k : ℕ) (hk : k ∈ s i) : k ∉ F i :=
    havoid (F i) i k hk
  have hs : ∀ i j k : ℕ, k ∈ s i → k ∈ s j → i = j := by
    intro i j k hi hj
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim
        (hsavoid j k hj (hFmono (Nat.succ_le_of_lt hij) (hsF i hi)))
    · exact hij
    · exact False.elim
        (hsavoid i k hi (hFmono (Nat.succ_le_of_lt hji) (hsF j hj)))
  have hr (i : ℕ) : i ≤ r i := hpick (F i) i
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr tendsto_id
  have hlarge (i : ℕ) : δ ≤ ∑ k ∈ s i, ‖μ (r i) (e k)‖ :=
    hmass (F i) i

  let c : ℕ → ℕ → 𝕜 := fun i k => phase (μ (r i) (e k))
  obtain ⟨S, hS⟩ := exists_block_operator s hs c (fun i k => norm_phase_le _)
  let ν : ℕ → (Linfty 𝕜 →L[𝕜] 𝕜) := fun i => (μ (r i)).comp S
  have hν : ∀ a : Linfty 𝕜, Tendsto (fun i => ν i a) atTop (𝓝 0) := by
    intro a
    change Tendsto (fun i => μ (r i) (S a)) atTop (𝓝 0)
    exact (hμ (S a)).comp hr_top
  have hνlarge (i : ℕ) : δ ≤ ‖ν i (e i)‖ := by
    change δ ≤ ‖μ (r i) (S (e i))‖
    rw [hS i]
    change δ ≤ ‖μ (r i) (finiteVector (s i)
      (fun k => phase (μ (r i) (e k))))‖
    rw [norm_eval_finiteVector]
    exact hlarge i

  -- Contradiction with the diagonal statement (Step 1).
  have hdiag := diagonal_tendsto_zero ν hν
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdiag) δ hδ
  have hsmall : ‖ν N (e N)‖ < δ := by
    simpa only [dist_zero_right] using hN N (le_refl N)
  exact (not_lt_of_ge (hνlarge N)) hsmall
end Phillips
