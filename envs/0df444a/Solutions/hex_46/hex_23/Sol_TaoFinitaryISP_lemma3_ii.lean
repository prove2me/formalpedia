-- Prove2me | solution 1 for TaoFinitaryISP.lemma3_ii
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:38:28.407472+00:00
-- url     : https://prove2.me/submissions/88b94384-19ae-4b53-89a7-2223739b1ff5

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_lemma3_ii

theorem tailSq_le_iff (x : ℕ → ℂ) (M : ℕ) (c : ℝ≥0∞) :
    tailSq x M ≤ c ↔
      ∀ s : Finset ℕ, (∀ i ∈ s, M ≤ i + 1) → ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2 ≤ c := by
  unfold tailSq
  constructor
  · intro h s hs
    calc ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2
        = ∑ i ∈ s, (if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0) :=
          Finset.sum_congr rfl fun i hi => (if_pos (hs i hi)).symm
      _ ≤ ∑' i, (if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0) := ENNReal.sum_le_tsum s
      _ ≤ c := h
  · intro h
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    calc ∑ i ∈ s, (if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0)
        = ∑ i ∈ s.filter (fun i => M ≤ i + 1), (‖x i‖₊ : ℝ≥0∞) ^ 2 := by
          rw [Finset.sum_filter]
      _ ≤ c := h _ (fun i hi => (Finset.mem_filter.mp hi).2)

theorem real_sum_le_of_enn (x : ℕ → ℂ) (s : Finset ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal δ) : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ δ := by
  have e : ENNReal.ofReal (∑ i ∈ s, ‖x i‖ ^ 2) = ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]
  rw [← e] at h
  exact (ENNReal.ofReal_le_ofReal_iff hδ).mp h


theorem norm_coeff_col (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖coeff T i j‖₊ = ‖(T (lp.single 2 j (1 : ℂ))) i‖₊ := by
  unfold coeff
  rw [lp.inner_single_left]
  simp

theorem norm_coeff_row (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖coeff T i j‖₊ = ‖(ContinuousLinearMap.adjoint T (lp.single 2 i (1 : ℂ))) j‖₊ := by
  unfold coeff
  rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right]
  simp

theorem coeff_eq_col (T : L2 →L[ℂ] L2) (i j : ℕ) :
    coeff T i j = (T (lp.single 2 j (1 : ℂ))) i := by
  unfold coeff
  rw [lp.inner_single_left]
  simp

theorem row_eq (T : L2 →L[ℂ] L2) (i j : ℕ) :
    (ContinuousLinearMap.adjoint T (lp.single 2 i (1 : ℂ))) j = (starRingEnd ℂ) (coeff T i j) := by
  unfold coeff
  rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_single_right]
  simp

theorem tailSq_le_of_tendsto (x : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (M : ℕ) (c : ℝ≥0∞)
    (hlim : ∀ i, Filter.Tendsto (fun k => x k i) Filter.atTop (nhds (a i)))
    (h : ∀ᶠ k in Filter.atTop, tailSq (x k) M ≤ c) : tailSq a M ≤ c := by
  rw [tailSq_le_iff]
  intro s hs
  have ht : Filter.Tendsto (fun k => ∑ i ∈ s, (‖x k i‖₊ : ℝ≥0∞) ^ 2) Filter.atTop
      (nhds (∑ i ∈ s, (‖a i‖₊ : ℝ≥0∞) ^ 2)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : Filter.Tendsto (fun k => (‖x k i‖₊ : ℝ≥0∞)) Filter.atTop
        (nhds (‖a i‖₊ : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp ((continuous_nnnorm.tendsto _).comp (hlim i))
    exact ((ENNReal.continuous_pow 2).tendsto _).comp h1
  refine le_of_tendsto ht ?_
  filter_upwards [h] with k hk
  exact (tailSq_le_iff _ _ _).mp hk s hs

/-- Coordinatewise convergence of a bounded sequence with uniformly small tails is norm
convergence. -/
theorem strong_of_pointwise (u : ℕ → L2) (a : ℕ → ℂ) (hb : ∀ k, ‖u k‖ ≤ 1)
    (hlim : ∀ i, Filter.Tendsto (fun k => u k i) Filter.atTop (nhds (a i)))
    (htail : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ k, tailSq (fun i => u k i) M ≤ ENNReal.ofReal δ) :
    ∃ v : L2, (∀ i, v i = a i) ∧ Filter.Tendsto u Filter.atTop (nhds v) := by
  have hbdd : Bornology.IsBounded (Set.range u) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : L2)).mpr ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hb k
  have hmemlp : Memℓp a 2 := lp.memℓp_of_tendsto hbdd (tendsto_pi_nhds.mpr hlim)
  refine ⟨⟨a, hmemlp⟩, fun i => rfl, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε ^ 2 / 32 := by positivity
  obtain ⟨M, hM⟩ := htail _ hδ
  have hta : tailSq a M ≤ ENNReal.ofReal (ε ^ 2 / 32) :=
    tailSq_le_of_tendsto (fun k i => u k i) a M _ hlim (Filter.Eventually.of_forall hM)
  have hhead : Filter.Tendsto (fun k => ∑ i ∈ Finset.range M, ‖u k i - a i‖ ^ 2)
      Filter.atTop (nhds (∑ i ∈ Finset.range M, ‖a i - a i‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (((hlim i).sub_const (a i)).norm.pow 2)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hhead
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hhead).2 (ε ^ 2 / 8) (by positivity))
  refine ⟨K, fun k hk => ?_⟩
  have hk1 := hK k hk
  have htk := hM k
  rw [dist_eq_norm]
  have hle : ‖u k - (⟨a, hmemlp⟩ : L2)‖ ≤ ε / 2 := by
    refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s => ?_
    have e1 : ∀ i, ‖(u k - (⟨a, hmemlp⟩ : L2)) i‖ ^ (2 : ℝ) = ‖u k i - a i‖ ^ 2 := by
      intro i
      rw [Real.rpow_two]
      rfl
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Finset.sum_congr rfl fun i _ => e1 i]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i + 1 < M)]
    have hA : ∑ i ∈ s.filter (fun i => i + 1 < M), ‖u k i - a i‖ ^ 2 ≤ ε ^ 2 / 8 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity)
        hk1.le
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      omega
    have hB : ∑ i ∈ s.filter (fun i => ¬ i + 1 < M), ‖u k i - a i‖ ^ 2 ≤ ε ^ 2 / 8 := by
      have hs' : ∀ i ∈ s.filter (fun i => ¬ i + 1 < M), M ≤ i + 1 := by
        intro i hi
        rw [Finset.mem_filter] at hi
        omega
      have h1 := real_sum_le_of_enn (fun i => u k i) _ _ hδ.le
        ((tailSq_le_iff _ _ _).mp htk _ hs')
      have h2 := real_sum_le_of_enn a _ _ hδ.le ((tailSq_le_iff _ _ _).mp hta _ hs')
      have h3 : ∀ i ∈ s.filter (fun i => ¬ i + 1 < M), ‖u k i - a i‖ ^ 2 ≤
          2 * ‖u k i‖ ^ 2 + 2 * ‖a i‖ ^ 2 := by
        intro i _
        have hn1 := norm_sub_le (u k i) (a i)
        nlinarith [norm_nonneg (u k i - a i), norm_nonneg (u k i), norm_nonneg (a i),
          sq_nonneg (‖u k i‖ - ‖a i‖)]
      calc ∑ i ∈ s.filter (fun i => ¬ i + 1 < M), ‖u k i - a i‖ ^ 2
          ≤ ∑ i ∈ s.filter (fun i => ¬ i + 1 < M),
              (2 * ‖u k i‖ ^ 2 + 2 * ‖a i‖ ^ 2) := Finset.sum_le_sum h3
        _ = 2 * ∑ i ∈ s.filter (fun i => ¬ i + 1 < M), ‖u k i‖ ^ 2 +
              2 * ∑ i ∈ s.filter (fun i => ¬ i + 1 < M), ‖a i‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ ε ^ 2 / 8 := by linarith
    calc _ ≤ ε ^ 2 / 8 + ε ^ 2 / 8 := add_le_add hA hB
      _ ≤ (ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
  linarith

/-- A uniformly bounded sequence of operators converging on the standard basis converges
pointwise everywhere. -/
theorem dense_ext (g : ℕ → L2 →L[ℂ] L2) (hg : ∀ k, ‖g k‖ ≤ 1)
    (h : ∀ j, ∃ y, Filter.Tendsto (fun k => g k (lp.single 2 j (1 : ℂ))) Filter.atTop (nhds y)) :
    ∀ x : L2, ∃ y, Filter.Tendsto (fun k => g k x) Filter.atTop (nhds y) := by
  intro x
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsum := lp.hasSum_single (p := 2) (by norm_num) x
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ < ε / 3 := by
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hsum) (ε / 3) (by positivity)
    have h1 := hs s le_rfl
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact ⟨s, h1⟩
  have hconv : ∃ y, Filter.Tendsto (fun k => g k (∑ i ∈ s, lp.single 2 i (x i)))
      Filter.atTop (nhds y) := by
    choose y hy using h
    refine ⟨∑ i ∈ s, x i • y i, ?_⟩
    have e : ∀ k, g k (∑ i ∈ s, lp.single 2 i (x i)) =
        ∑ i ∈ s, x i • g k (lp.single 2 i (1 : ℂ)) := by
      intro k
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
    simp_rw [e]
    exact tendsto_finsetSum _ fun i _ => (hy i).const_smul (x i)
  obtain ⟨y, hy⟩ := hconv
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
  refine ⟨K, fun m hm n hn => ?_⟩
  have hbound : ∀ m, ‖g m x - g m (∑ i ∈ s, lp.single 2 i (x i))‖ ≤
      ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ := by
    intro m
    rw [← map_sub]
    exact ((g m).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hg m))
  have h1 := hbound m
  have h2 := hbound n
  have h3 := hK m hm n hn
  rw [dist_eq_norm] at h3 ⊢
  calc ‖g m x - g n x‖
      = ‖(g m x - g m (∑ i ∈ s, lp.single 2 i (x i))) +
          (g m (∑ i ∈ s, lp.single 2 i (x i)) - g n (∑ i ∈ s, lp.single 2 i (x i))) -
          (g n x - g n (∑ i ∈ s, lp.single 2 i (x i)))‖ := by
        congr 1
        abel
    _ ≤ ‖g m x - g m (∑ i ∈ s, lp.single 2 i (x i))‖ +
          ‖g m (∑ i ∈ s, lp.single 2 i (x i)) - g n (∑ i ∈ s, lp.single 2 i (x i))‖ +
          ‖g n x - g n (∑ i ∈ s, lp.single 2 i (x i))‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

theorem lemma3_ii' (F : ℕ → ℕ) (hF : IsGrowthFunction F) (Ts : ℕ → (L2 →L[ℂ] L2))
    (hTs : ∀ k, ‖Ts k‖ ≤ 1 ∧ IsFTight F (coeff (Ts k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ IsFTight F (coeff T) ∧
      (∀ x : L2, Filter.Tendsto (fun k => Ts (φ k) x) Filter.atTop (nhds (T x))) ∧
      (∀ x : L2, Filter.Tendsto (fun k => ContinuousLinearMap.adjoint (Ts (φ k)) x) Filter.atTop
        (nhds (ContinuousLinearMap.adjoint T x))) := by
  have hsingle : ∀ j : ℕ, ‖(lp.single 2 j (1 : ℂ) : L2)‖ = 1 := by
    intro j
    rw [lp.norm_single (by norm_num)]
    exact norm_one
  have hadj : ∀ k, ‖ContinuousLinearMap.adjoint (Ts k)‖ ≤ 1 := by
    intro k
    rw [LinearIsometryEquiv.norm_map]
    exact (hTs k).1
  have hcolb : ∀ k j, ‖Ts k (lp.single 2 j (1 : ℂ))‖ ≤ 1 := by
    intro k j
    have h := (Ts k).le_opNorm (lp.single 2 j (1 : ℂ))
    rw [hsingle, mul_one] at h
    exact h.trans (hTs k).1
  have hrowb : ∀ k i, ‖ContinuousLinearMap.adjoint (Ts k) (lp.single 2 i (1 : ℂ))‖ ≤ 1 := by
    intro k i
    have h := (ContinuousLinearMap.adjoint (Ts k)).le_opNorm (lp.single 2 i (1 : ℂ))
    rw [hsingle, mul_one] at h
    exact h.trans (hadj k)
  have hcb : ∀ k i j, ‖coeff (Ts k) i j‖ ≤ 1 := by
    intro k i j
    rw [coeff_eq_col]
    exact (lp.norm_apply_le_norm (by norm_num) _ i).trans (hcolb k j)
  have hmem : ∀ k, (fun p : ℕ × ℕ => coeff (Ts k) p.1 p.2) ∈
      Set.pi Set.univ (fun _ : ℕ × ℕ => Metric.closedBall (0 : ℂ) 1) := by
    intro k p _
    rw [mem_closedBall_zero_iff]
    exact hcb k p.1 p.2
  obtain ⟨B, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : ℕ × ℕ => isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  have hlim' : ∀ i j, Filter.Tendsto (fun k => coeff (Ts (φ k)) i j) Filter.atTop
      (nhds (B (i, j))) := fun i j => (tendsto_pi_nhds.mp hlim) (i, j)
  have hcol : ∀ k j N, j < N →
      tailSq (fun i => (Ts k (lp.single 2 j (1 : ℂ))) i) (F N) ≤ ((N : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k j N hjN
    have h := ((hTs k).2 N (by omega)).2 j hjN
    unfold tailSq
    simpa only [norm_coeff_col] using h
  have hrow : ∀ k i N, i < N →
      tailSq (fun j => (ContinuousLinearMap.adjoint (Ts k) (lp.single 2 i (1 : ℂ))) j) (F N) ≤
        ((N : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k i N hiN
    have h := ((hTs k).2 N (by omega)).1 i hiN
    unfold tailSq
    simpa only [norm_coeff_row] using h
  have hsmall : ∀ (j : ℕ) (δ : ℝ), 0 < δ →
      ∃ N : ℕ, j < N ∧ ((N : ℕ) : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal δ := by
    intro j δ hδ
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := ENNReal.ofReal δ)
      (ENNReal.ofReal_pos.mpr hδ).ne'
    exact ⟨max n (j + 1), lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _),
      (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (le_max_left n (j + 1)))).trans hn.le⟩
  have hc : ∀ j, ∃ y : L2, Filter.Tendsto (fun k => Ts (φ k) (lp.single 2 j (1 : ℂ)))
      Filter.atTop (nhds y) := by
    intro j
    obtain ⟨v, -, hv⟩ := strong_of_pointwise (fun k => Ts (φ k) (lp.single 2 j (1 : ℂ)))
      (fun i => B (i, j)) (fun k => hcolb (φ k) j)
      (fun i => Filter.Tendsto.congr (fun k => coeff_eq_col (Ts (φ k)) i j) (hlim' i j))
      (fun δ hδ => by
        obtain ⟨N, hjN, hN⟩ := hsmall j δ hδ
        exact ⟨F N, fun k => (hcol (φ k) j N hjN).trans hN⟩)
    exact ⟨v, hv⟩
  have hr : ∀ i, ∃ y : L2, Filter.Tendsto
      (fun k => ContinuousLinearMap.adjoint (Ts (φ k)) (lp.single 2 i (1 : ℂ)))
      Filter.atTop (nhds y) := by
    intro i
    obtain ⟨v, -, hv⟩ := strong_of_pointwise
      (fun k => ContinuousLinearMap.adjoint (Ts (φ k)) (lp.single 2 i (1 : ℂ)))
      (fun j => (starRingEnd ℂ) (B (i, j))) (fun k => hrowb (φ k) i)
      (fun j => Filter.Tendsto.congr (fun k => (row_eq (Ts (φ k)) i j).symm)
        ((Complex.continuous_conj.tendsto (B (i, j))).comp (hlim' i j)))
      (fun δ hδ => by
        obtain ⟨N, hiN, hN⟩ := hsmall i δ hδ
        exact ⟨F N, fun k => (hrow (φ k) i N hiN).trans hN⟩)
    exact ⟨v, hv⟩
  have hall := dense_ext (fun k => Ts (φ k)) (fun k => (hTs (φ k)).1) hc
  have halla := dense_ext (fun k => ContinuousLinearMap.adjoint (Ts (φ k)))
    (fun k => hadj (φ k)) hr
  choose f hf using hall
  choose f' hf' using halla
  obtain ⟨T, hT⟩ : ∃ T : L2 →L[ℂ] L2, ∀ x, T x = f x :=
    ⟨continuousLinearMapOfTendsto (fun k => Ts (φ k)) (tendsto_pi_nhds.mpr hf), fun x => rfl⟩
  have hTlim : ∀ x : L2, Filter.Tendsto (fun k => Ts (φ k) x) Filter.atTop (nhds (T x)) := by
    intro x
    rw [hT]
    exact hf x
  have hTnorm : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun x => ?_
    refine le_of_tendsto' (hTlim x).norm fun k => ?_
    exact ((Ts (φ k)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hTs (φ k)).1 (norm_nonneg x))
  have hadjT : ∀ x, f' x = ContinuousLinearMap.adjoint T x := by
    intro x
    refine ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : Filter.Tendsto (fun k => ⟪ContinuousLinearMap.adjoint (Ts (φ k)) x, y⟫_ℂ)
        Filter.atTop (nhds ⟪f' x, y⟫_ℂ) := (hf' x).inner tendsto_const_nhds
    have h2 : Filter.Tendsto (fun k => ⟪x, Ts (φ k) y⟫_ℂ)
        Filter.atTop (nhds ⟪x, T y⟫_ℂ) := tendsto_const_nhds.inner (hTlim y)
    have h3 : (fun k => ⟪ContinuousLinearMap.adjoint (Ts (φ k)) x, y⟫_ℂ) =
        fun k => ⟪x, Ts (φ k) y⟫_ℂ :=
      funext fun k => ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have hcoefflim : ∀ i j, Filter.Tendsto (fun k => coeff (Ts (φ k)) i j) Filter.atTop
      (nhds (coeff T i j)) := by
    intro i j
    unfold coeff
    exact tendsto_const_nhds.inner (hTlim _)
  refine ⟨φ, hφ, T, hTnorm, fun N hN => ⟨fun i hi => ?_, fun j hj => ?_⟩, hTlim, fun x => ?_⟩
  · exact tailSq_le_of_tendsto (fun k j => coeff (Ts (φ k)) i j) (fun j => coeff T i j) (F N) _
      (fun j => hcoefflim i j)
      (Filter.Eventually.of_forall fun k => ((hTs (φ k)).2 N hN).1 i hi)
  · exact tailSq_le_of_tendsto (fun k i => coeff (Ts (φ k)) i j) (fun i => coeff T i j) (F N) _
      (fun i => hcoefflim i j)
      (Filter.Eventually.of_forall fun k => ((hTs (φ k)).2 N hN).2 j hj)
  · rw [← hadjT]
    exact hf' x


end TaoAux_lemma3_ii

open TaoAux_lemma3_ii

theorem solution (F : ℕ → ℕ) (hF : IsGrowthFunction F) (Ts : ℕ → (L2 →L[ℂ] L2))
    (hTs : ∀ k, ‖Ts k‖ ≤ 1 ∧ IsFTight F (coeff (Ts k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ IsFTight F (coeff T) ∧
      (∀ x : L2, Filter.Tendsto (fun k => Ts (φ k) x) Filter.atTop (nhds (T x))) ∧
      (∀ x : L2, Filter.Tendsto (fun k => ContinuousLinearMap.adjoint (Ts (φ k)) x) Filter.atTop
        (nhds (ContinuousLinearMap.adjoint T x))) :=
  lemma3_ii' F hF Ts hTs
