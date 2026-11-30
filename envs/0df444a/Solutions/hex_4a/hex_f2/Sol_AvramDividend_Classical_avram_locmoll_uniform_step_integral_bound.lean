-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_uniform_step_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:34:11.658168+00:00
-- url     : https://prove2.me/submissions/972035f9-6633-4275-ac9d-81b298d6e75e

import Mathlib
import Theorems.hex_35.hex_83.Thm_Kyprianou_Ch04_kw47_grid_cell_exists_unique
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_8d.hex_64.Thm_AvramDividend_Classical_avram_bvb23b_finite_step_indicator_integral
import Theorems.hex_38.hex_46.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_source_jump_cells_sided_limits
open AvramDividend.Classical
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (T : ℝ≥0) (c : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ n i, |c n i| ≤ B) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T/((n : ℝ≥0)+1)
    let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
    let S : ℕ → ℝ → ℝ := fun n t => ∑ i ∈ Finset.range (n+1),
      if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0
    (∀ n, AEStronglyMeasurable (S n) μ) ∧
      (∀ n, ∀ᵐ t ∂μ, ‖S n t‖ ≤ B) ∧
      (∀ n, (∫ t, S n t ∂μ) =
        ∑ i ∈ Finset.range (n+1), ((T : ℝ)/((n : ℝ)+1))*c n i) := by 
  classical
  intro u μ S
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hmono : ∀ n, Monotone (u n) := (avram_locmoll_band_uniform_grid_properties T id).1
  have hz (n : ℕ) : u n 0 = 0 := (avram_locmoll_band_uniform_grid_properties T id).2.1 n
  have hend (n : ℕ) : u n (n+1) = T := (avram_locmoll_band_uniform_grid_properties T id).2.2 n
  have hloc (n : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 (T : ℝ)) :=
    Kyprianou.Ch04.kw47_grid_cell_exists_unique (fun i => (u n i : ℝ))
      (fun i j hij => NNReal.coe_le_coe.mpr (hmono n hij)) (n+1) t
      (by change t ∈ Ioc (u n 0 : ℝ) (u n (n+1) : ℝ); rw [hz,hend,NNReal.coe_zero]; exact ht)
  have hcell (n : ℕ) (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      u n (i+1) ≤ T := by
    have h := hmono n (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    exact h.trans_eq ((avram_locmoll_band_uniform_grid_properties T id).2.2 n)
  have hcellval (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (μ (Ioc (u n i : ℝ) (u n (i+1) : ℝ))).toReal = (T : ℝ)/((n : ℝ)+1) := by
    have hsub : Ioc (u n i : ℝ) (u n (i+1) : ℝ) ⊆ Ioc 0 (T : ℝ) :=
      fun t ht => ⟨lt_of_le_of_lt (u n i).2 ht.1, ht.2.trans (NNReal.coe_le_coe.mpr (hcell n i hi))⟩
    rw [show μ (Ioc (u n i : ℝ) (u n (i+1) : ℝ)) =
      volume (Ioc (u n i : ℝ) (u n (i+1) : ℝ)) by
        change (volume.restrict (Ioc 0 (T : ℝ))) _ = _
        rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub],
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmono n (Nat.le_succ i))))]
    dsimp [u]; push_cast; ring
  have hSm : ∀ n, AEStronglyMeasurable (S n) μ := by
    intro n
    exact (Finset.measurable_sum _ (fun i _ => Measurable.ite measurableSet_Ioc measurable_const measurable_const)).aestronglyMeasurable
  have hSval (n i : ℕ) (t : ℝ) (hi : i ∈ Finset.range (n+1))
      (ht : t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ)) : S n t = c n i := by
    dsimp [S]
    rw [Finset.sum_eq_single i,if_pos ht]
    · intro j hj hji
      apply if_neg
      intro hjt
      rcases lt_or_gt_of_ne hji with h | h
      · exact (not_lt_of_ge (NNReal.coe_le_coe.mpr (hmono n (Nat.succ_le_of_lt h)))) (ht.1.trans_le hjt.2)
      · exact (not_lt_of_ge (NNReal.coe_le_coe.mpr (hmono n (Nat.succ_le_of_lt h)))) (hjt.1.trans_le ht.2)
    · exact fun h => (h hi).elim
  have hSbd : ∀ n, ∀ᵐ t ∂μ, ‖S n t‖ ≤ B := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨i,hi,hit,_⟩ := hloc n t ht
    rw [hSval n i t hi hit,Real.norm_eq_abs]; exact hc n i
  have hEq : ∀ n, (∫ t, S n t ∂μ) = (∑ i ∈ Finset.range (n+1), ((T : ℝ)/((n : ℝ)+1))*c n i) := by
    intro n
    change (∫ t, ∑ i ∈ Finset.range (n+1), if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0 ∂μ) = _
    simpa only [Set.indicator_apply] using
      (avram_bvb23b_finite_step_indicator_integral μ (fun i => Ioc (u n i : ℝ) (u n (i+1) : ℝ))
        (fun _ => measurableSet_Ioc) (c n) (n+1)).trans
        (Finset.sum_congr rfl (fun i hi => by rw [hcellval n i hi,mul_comm]))
  exact ⟨hSm,hSbd,hEq⟩
