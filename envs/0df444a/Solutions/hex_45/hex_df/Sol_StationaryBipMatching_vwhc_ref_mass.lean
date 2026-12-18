-- Prove2me | solution 1 for StationaryBipMatching.vwhc_ref_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:02.760564+00:00
-- url     : https://prove2.me/submissions/6ba3751a-7605-48d3-a83c-c5821e05922b

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

open StationaryBipMatching DynStochMatching.Reward

namespace EASYvwhc

variable {m k : ℕ} (M : Market m k)

lemma cand_nonneg (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) (r : ℝ)
    (hr : r ∈ M.bgCands x ε ε' j) : 0 ≤ r := by
  unfold Market.bgCands at hr
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hr).1 with h | h
  · exact h.ge
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    exact M.reward_nonneg i j

lemma gainj_eq (x : LPSol m k) (j : Fin k) :
    M.lpGainSet x {j} = ∑ i, M.reward i j * x.edge i j := by
  simp [Market.lpGainSet]

lemma col_le (x : LPSol m k) (hx : M.onFeasible x) (j : Fin k) :
    ∑ i, x.edge i j ≤ M.onRate j := by
  have h := hx.1.2.1 j Finset.univ
  have : M.onRate j * (1 - Real.exp (-(∑ i, M.offRate i / M.patience i))) ≤ M.onRate j := by
    have := Real.exp_pos (-(∑ i, M.offRate i / M.patience i))
    nlinarith [M.onRate_pos j]
  linarith

lemma cand_bound (x : LPSol m k) (hx : M.onFeasible x) (ε ε' : ℝ) (hε : 0 < ε) (j : Fin k)
    (r : ℝ) (hr : r ∈ M.bgCands x ε ε' j) :
    (1 - ε) * M.lpGainSet x {j} ≤ (1 + ε) * (M.onRate j * r) := by
  have r0 := cand_nonneg M x ε ε' j r hr
  have hc := (Finset.mem_filter.mp hr).2.1
  refine hc.trans ?_
  unfold Market.lpGainBand
  calc ∑ i ∈ univ.filter (fun i => r ≤ M.reward i j ∧ M.reward i j ≤ r * (1 + ε)),
        x.edge i j * M.reward i j
      ≤ ∑ i ∈ univ.filter (fun i => r ≤ M.reward i j ∧ M.reward i j ≤ r * (1 + ε)),
        x.edge i j * (r * (1 + ε)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.2 (hx.1.2.2.1 i j)
    _ ≤ ∑ i, x.edge i j * (r * (1 + ε)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hx.1.2.2.1 i j) (by positivity))
    _ = (∑ i, x.edge i j) * (r * (1 + ε)) := by rw [Finset.sum_mul]
    _ ≤ M.onRate j * (r * (1 + ε)) :=
        mul_le_mul_of_nonneg_right (col_le M x hx j) (by positivity)
    _ = (1 + ε) * (M.onRate j * r) := by ring

lemma hard_cands (x : LPSol m k) (hx : M.onFeasible x) (ε ε' : ℝ) (hε : 0 < ε) (j : Fin k)
    (hj : M.IsHard x ε ε' j) : (M.bgCands x ε ε' j).Nonempty := by
  classical
  obtain ⟨rj, hrj0, hband, hprob⟩ := hj
  set F := univ.filter (fun i => rj ≤ M.reward i j ∧ M.reward i j ≤ rj * (1 + ε)) with hF
  have tnn1 : ∀ i, 0 ≤ x.edge i j * M.reward i j :=
    fun i => mul_nonneg (hx.1.2.2.1 i j) (M.reward_nonneg i j)
  have tnn2 : ∀ i, 0 ≤ x.edge i j / M.onRate j :=
    fun i => div_nonneg (hx.1.2.2.1 i j) (M.onRate_pos j).le
  by_cases hFn : F.Nonempty
  · have hIm : (F.image (fun i => M.reward i j)).Nonempty := hFn.image _
    set r' := (F.image (fun i => M.reward i j)).min' hIm with hr'
    obtain ⟨i0, hi0, hi0r⟩ := Finset.mem_image.mp (Finset.min'_mem _ hIm)
    have hi0F := (Finset.mem_filter.mp hi0).2
    have hr'ge : rj ≤ r' := by rw [hr', ← hi0r]; exact hi0F.1
    have hmin : ∀ i ∈ F, r' ≤ M.reward i j := fun i hi =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    have hsub : ∀ i ∈ F, r' ≤ M.reward i j ∧ M.reward i j ≤ r' * (1 + ε) := by
      intro i hi
      refine ⟨hmin i hi, (Finset.mem_filter.mp hi).2.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right hr'ge (by linarith)
    refine ⟨r', ?_⟩
    unfold Market.bgCands
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      rw [hr', ← hi0r]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · refine hband.trans ?_
      unfold Market.lpGainBand
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i hi⟩
      · intro i _ _; exact tnn1 i
    · refine le_trans hprob ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hi
        have := hsub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.1, this.2, h3⟩
      · intro i _ _; exact tnn2 i
  · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFn
    have hb0 : M.lpGainBand x j rj (rj * (1 + ε)) = 0 := by
      unfold Market.lpGainBand; rw [← hF, hFe, Finset.sum_empty]
    have hp0 : ∑ i ∈ univ.filter (fun i => rj ≤ M.reward i j ∧ M.reward i j ≤ rj * (1 + ε) ∧
        1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.mp hi
      have : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      rw [hFe] at this; simp at this
    refine ⟨0, ?_⟩
    unfold Market.bgCands
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [hb0] at hband
      refine hband.trans ?_
      unfold Market.lpGainBand
      exact Finset.sum_nonneg (fun i _ => tnn1 i)
    · rw [hp0] at hprob
      refine hprob.trans ?_
      exact Finset.sum_nonneg (fun i _ => tnn2 i)

lemma rStar_nonneg (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) : 0 ≤ M.rStar x ε ε' j := by
  unfold Market.rStar Market.bgRef
  split_ifs with h
  · exact cand_nonneg M x ε ε' j _ (Finset.min'_mem _ h)
  · exact le_rfl

lemma rStar_hard (x : LPSol m k) (hx : M.onFeasible x) (ε ε' : ℝ) (hε : 0 < ε) (j : Fin k)
    (hj : M.IsHard x ε ε' j) :
    (1 - ε) * M.lpGainSet x {j} ≤ (1 + ε) * (M.onRate j * M.rStar x ε ε' j) := by
  have hne := hard_cands M x hx ε ε' hε j hj
  have : M.rStar x ε ε' j = (M.bgCands x ε ε' j).min' hne := by
    unfold Market.rStar Market.bgRef; rw [dif_pos hne]; rfl
  rw [this]
  exact cand_bound M x hx ε ε' hε j _ (Finset.min'_mem _ hne)

end EASYvwhc

open EASYvwhc in
theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ)
    (hx : M.IsTLPonOptimal x) (hv : M.IsVWHC x ε ε') (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) ^ 2 / (1 + ε) * M.lpGain x ≤ ∑ j, M.onRate j * M.rStar x ε ε' j := by
  classical
  have hf : M.onFeasible x := hx.1
  set H := M.hardSet x ε ε'
  have hsplit : M.lpGainSet x Finset.univ = M.lpGainSet x H + M.lpGainSet x (univ \ H) := by
    unfold Market.lpGainSet
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hGain : M.lpGain x = M.lpGainSet x Finset.univ := by
    unfold Market.lpGain Market.lpGainSet; exact Finset.sum_comm
  have hH : (1 - ε) * M.lpGainSet x univ ≤ M.lpGainSet x H := by
    unfold Market.IsVWHC at hv; linarith
  have hHsum : (1 - ε) * M.lpGainSet x H ≤ (1 + ε) * ∑ j ∈ H, M.onRate j * M.rStar x ε ε' j := by
    rw [Finset.mul_sum]
    have : M.lpGainSet x H = ∑ j ∈ H, M.lpGainSet x {j} := by
      unfold Market.lpGainSet; simp
    rw [this, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : M.IsHard x ε ε' j := (Finset.mem_filter.mp hj).2
    exact rStar_hard M x hf ε ε' hε j hj'
  have hall : ∑ j ∈ H, M.onRate j * M.rStar x ε ε' j ≤ ∑ j, M.onRate j * M.rStar x ε ε' j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => mul_nonneg (M.onRate_pos j).le (rStar_nonneg M x ε ε' j))
  have h1e : 0 < 1 + ε := by linarith
  rw [hGain, div_mul_eq_mul_div, div_le_iff₀ h1e]
  have h1 : 0 ≤ 1 - ε := by linarith
  calc (1 - ε) ^ 2 * M.lpGainSet x univ = (1 - ε) * ((1 - ε) * M.lpGainSet x univ) := by ring
    _ ≤ (1 - ε) * M.lpGainSet x H := mul_le_mul_of_nonneg_left hH h1
    _ ≤ (1 + ε) * ∑ j ∈ H, M.onRate j * M.rStar x ε ε' j := hHsum
    _ ≤ (1 + ε) * ∑ j, M.onRate j * M.rStar x ε ε' j := mul_le_mul_of_nonneg_left hall h1e.le
    _ = (∑ j, M.onRate j * M.rStar x ε ε' j) * (1 + ε) := by ring
