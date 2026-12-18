-- Prove2me | solution 1 for ScreeningFrontiers.grid_representatives
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:37.409125+00:00
-- url     : https://prove2.me/submissions/1d3421c5-efca-4a21-a9b9-0ce4d4e154f0

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers

namespace GridRepAux

lemma exists_net (T : Set ℝ) (hT : IsCompact T) (hTne : T.Nonempty) (N : Set ℝ)
    (hdense : ∀ t ∈ T, ∀ ε > 0, ∃ s ∈ T, s ∉ N ∧ |s - t| < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ z ∈ S, z ∈ T ∧ z ∉ N) ∧
      ∀ y ∈ T, ∃ z ∈ S, |y - z| < δ / 2 := by
  choose f hfT hfN hfd using fun t (ht : t ∈ T) => hdense t ht (δ / 4) (by positivity)
  obtain ⟨t, ht⟩ := hT.elim_nhds_subcover' (fun x hx => Metric.ball (f x hx) (δ / 2)) (by
    intro x hx
    apply Metric.isOpen_ball.mem_nhds
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    linarith [hfd x hx])
  refine ⟨t.image (fun x => f x.1 x.2), ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hTne
    have := ht hy
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, -⟩ := this
    exact ⟨_, Finset.mem_image_of_mem _ hx⟩
  · intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact ⟨hfT _ _, hfN _ _⟩
  · intro y hy
    have := ht hy
    simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq] at this
    obtain ⟨x, hx, hd⟩ := this
    exact ⟨_, Finset.mem_image_of_mem _ hx, hd⟩

open Classical in
noncomputable def cellOf (s : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℕ :=
  Nat.findGreatest (fun k => k = 0 ∨ (s (k - 1) + s k) / 2 ≤ t) (M - 1)

lemma cellOf_lt (s : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (t : ℝ) : cellOf s M t < M := by
  unfold cellOf
  exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)

lemma cellOf_mono (s : ℕ → ℝ) (M : ℕ) : Monotone (cellOf s M) := by
  intro t t' h
  unfold cellOf
  exact Nat.findGreatest_mono_left (fun k hk => hk.imp_right (fun hk => hk.trans h)) _

lemma cellOf_voronoi (s : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hs : ∀ i j, i < j → j < M → s i < s j) (t : ℝ) (j : ℕ) (hj : j < M) :
    |t - s (cellOf s M t)| ≤ |t - s j| := by
  classical
  have hcM : cellOf s M t < M := cellOf_lt s M hM t
  have h1 : cellOf s M t = 0 ∨ (s (cellOf s M t - 1) + s (cellOf s M t)) / 2 ≤ t := by
    unfold cellOf
    exact Nat.findGreatest_spec (P := fun k => k = 0 ∨ (s (k - 1) + s k) / 2 ≤ t) (m := 0)
      (Nat.zero_le _) (Or.inl rfl)
  have h2 : ∀ n, cellOf s M t < n → n ≤ M - 1 → ¬(n = 0 ∨ (s (n - 1) + s n) / 2 ≤ t) := by
    unfold cellOf; exact (Nat.findGreatest_eq_iff.1 rfl).2.2
  generalize cellOf s M t = c at hcM h1 h2 ⊢
  rcases lt_trichotomy j c with hjc | hjc | hjc
  · have hc1 : (s (c - 1) + s c) / 2 ≤ t := h1.resolve_left (by omega)
    have hsj : s j ≤ s (c - 1) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hjc) with h | h
      · rw [h]
      · exact (hs _ _ h (by omega)).le
    have hsc : s (c - 1) < s c := hs _ _ (by omega) hcM
    have : |t - s j| = t - s j := abs_of_nonneg (by linarith)
    rw [this, abs_le]; constructor <;> linarith
  · rw [hjc]
  · have hc1 : t < (s c + s (c + 1)) / 2 := by
      have := h2 (c + 1) (by omega) (by omega)
      push Not at this
      simpa using this.2
    have hsj : s (c + 1) ≤ s j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjc) with h | h
      · rw [← h]
      · exact (hs _ _ h hj).le
    have hsc : s c < s (c + 1) := hs _ _ (by omega) (by omega)
    have : |t - s j| = s j - t := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [this, abs_le]; constructor <;> linarith

lemma exists_rep (T : Set ℝ) (μ : Measure ℝ) (hμ : IsTypeDistribution T μ) (N : Set ℝ)
    (hN : μ N = 0) (g : ℝ → ℝ) (hg : Integrable g μ) (C : Set ℝ) (hC : MeasurableSet C)
    (hpos : μ C ≠ 0) :
    ∃ x ∈ C, x ∈ T ∧ x ∉ N ∧ ∫ t in C, g t ∂μ ≤ μ.real C * g x := by
  have := hμ.1
  have hν : μ.restrict C ≠ 0 := by
    intro h; apply hpos; rw [← Measure.restrict_apply_univ, h]; rfl
  have hnull : μ.restrict C (N ∪ Tᶜ ∪ Cᶜ) = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hN.le)
    · exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hμ.2.le)
    · rw [Measure.restrict_apply hC.compl, compl_inter_self, measure_empty]
  obtain ⟨x, hxN, hx⟩ := exists_notMem_null_average_le hν hg.restrict hnull
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hxN
  have hreal : (μ.restrict C).real univ = μ.real C := by
    simp [Measure.real]
  have hpos' : 0 < μ.real C := ENNReal.toReal_pos hpos (measure_ne_top μ C)
  rw [average_eq, hreal, smul_eq_mul, inv_mul_le_iff₀ hpos'] at hx
  exact ⟨x, hxN.2, hxN.1.2, hxN.1.1, hx⟩

end GridRepAux

theorem solution (T : Set ℝ) (hT : IsCompact T) (hTne : T.Nonempty)
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ) (N : Set ℝ) (hN : μ N = 0)
    (hdense : ∀ t ∈ T, ∀ ε > 0, ∃ s ∈ T, s ∉ N ∧ |s - t| < ε)
    (g : ℝ → ℝ) (hg : Integrable g μ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (r : ℕ → ℝ) (cell : ℝ → ℕ), 0 < n ∧
      (∀ i j, i < j → j < n → r i < r j) ∧ (∀ i < n, r i ∈ T ∧ r i ∉ N) ∧
      Measurable cell ∧ (∀ t ∈ T, cell t < n ∧ |t - r (cell t)| ≤ δ) ∧
      ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal = 1 ∧
      ∫ t, g t ∂μ ≤ ∑ i ∈ Finset.range n, (μ {t | cell t = i}).toReal * g (r i) := by
  classical
  have := hμ.1
  obtain ⟨S, hSne, hST, hSnet⟩ := GridRepAux.exists_net T hT hTne N hdense δ hδ
  obtain ⟨M, hMdef⟩ : ∃ M, S.card = M := ⟨_, rfl⟩
  have hM : 0 < M := hMdef ▸ Finset.card_pos.2 hSne
  let e := S.orderEmbOfFin hMdef
  let s : ℕ → ℝ := fun k => if h : k < M then e ⟨k, h⟩ else 0
  have hs : ∀ i j, i < j → j < M → s i < s j := by
    intro i j hij hj
    simp only [s, dif_pos hj, dif_pos (hij.trans hj)]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  have hs_mem : ∀ k < M, s k ∈ S := by
    intro k hk; simp only [s, dif_pos hk]; exact Finset.orderEmbOfFin_mem _ _ _
  have hS_enum : ∀ z ∈ S, ∃ j < M, s j = z := by
    intro z hz
    have : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
    obtain ⟨⟨j, hj⟩, hje⟩ := this
    exact ⟨j, hj, by simp only [s, dif_pos hj]; exact hje⟩
  set cell := GridRepAux.cellOf s M with hcell
  have hcell_lt : ∀ t, cell t < M := GridRepAux.cellOf_lt s M hM
  have hcell_mono : Monotone cell := GridRepAux.cellOf_mono s M
  have hcell_meas : Measurable cell := hcell_mono.measurable
  have hvor : ∀ t, ∀ j < M, |t - s (cell t)| ≤ |t - s j| :=
    fun t j hj => GridRepAux.cellOf_voronoi s M hM hs t j hj
  have hcell_s : ∀ k < M, cell (s k) = k := by
    intro k hk
    have h := hvor (s k) k hk
    simp only [sub_self, abs_zero] at h
    have heq : s (cell (s k)) = s k := by
      have := abs_nonneg (s k - s (cell (s k)))
      have h0 : s k - s (cell (s k)) = 0 := abs_eq_zero.1 (le_antisymm h this)
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd heq (hs _ _ h' hk).ne
    · exact absurd heq (hs _ _ h' (hcell_lt _)).ne'
  have hnear : ∀ t ∈ T, |t - s (cell t)| < δ / 2 := by
    intro t ht
    obtain ⟨z, hz, hd⟩ := hSnet t ht
    obtain ⟨j, hj, rfl⟩ := hS_enum z hz
    exact (hvor t j hj).trans_lt hd
  let C : ℕ → Set ℝ := fun k => {t | cell t = k}
  have hCmeas : ∀ k, MeasurableSet (C k) := fun k => hcell_meas (measurableSet_singleton k)
  let r : ℕ → ℝ := fun k => if h : μ (C k) ≠ 0 then
    (GridRepAux.exists_rep T μ hμ N hN g hg (C k) (hCmeas k) h).choose else s k
  have hr : ∀ k < M, r k ∈ C k ∧ r k ∈ T ∧ r k ∉ N ∧
      ∫ t in C k, g t ∂μ ≤ μ.real (C k) * g (r k) := by
    intro k hk
    by_cases h : μ (C k) ≠ 0
    · have := (GridRepAux.exists_rep T μ hμ N hN g hg (C k) (hCmeas k) h).choose_spec
      simp only [r, dif_pos h]
      exact this
    · have h' : μ (C k) = 0 := not_not.1 h
      simp only [r, dif_neg h]
      refine ⟨hcell_s k hk, (hST _ (hs_mem k hk)).1, (hST _ (hs_mem k hk)).2, ?_⟩
      rw [setIntegral_measure_zero _ h', Measure.real, h']
      simp
  have hUnion : (⋃ i ∈ Finset.range M, C i) = univ := by
    ext t
    simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
    exact ⟨cell t, hcell_lt t, rfl⟩
  have hdisj : PairwiseDisjoint (↑(Finset.range M)) C := by
    intro i _ j _ hij
    exact Set.disjoint_left.2 (fun t (hi : cell t = i) (hj : cell t = j) => hij (hi.symm.trans hj))
  refine ⟨M, r, cell, hM, ?_, ?_, hcell_meas, ?_, ?_, ?_⟩
  · intro i j hij hjM
    by_contra hcon
    push Not at hcon
    have := hcell_mono hcon
    have h1 : cell (r j) = j := (hr j hjM).1
    have h2 : cell (r i) = i := (hr i (hij.trans hjM)).1
    rw [h1, h2] at this
    omega
  · intro i hi
    exact ⟨(hr i hi).2.1, (hr i hi).2.2.1⟩
  · intro t ht
    refine ⟨hcell_lt t, ?_⟩
    obtain ⟨hrC, hrT, -, -⟩ := hr (cell t) (hcell_lt t)
    have h1 : |t - s (cell t)| < δ / 2 := hnear t ht
    have h2 : |r (cell t) - s (cell t)| < δ / 2 := by
      have := hnear (r (cell t)) hrT
      have hc : cell (r (cell t)) = cell t := hrC
      rwa [hc] at this
    have := abs_sub_le t (s (cell t)) (r (cell t))
    rw [abs_sub_comm (s (cell t))] at this
    linarith
  · show ∑ i ∈ Finset.range M, μ.real (C i) = 1
    rw [← measureReal_biUnion_finset hdisj (fun b _ => hCmeas b), hUnion]
    simp
  · show ∫ t, g t ∂μ ≤ ∑ i ∈ Finset.range M, μ.real (C i) * g (r i)
    rw [← setIntegral_univ, ← hUnion,
      integral_biUnion_finset _ (fun i _ => hCmeas i) hdisj (fun i _ => hg.integrableOn)]
    exact Finset.sum_le_sum (fun i hi => (hr i (Finset.mem_range.1 hi)).2.2.2)
