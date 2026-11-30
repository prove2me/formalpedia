-- Prove2me | solution 1 for ExoticMean.Counterexample.exists_local_control_from_mean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:15.321786+00:00
-- url     : https://prove2.me/submissions/d923a555-dad4-4e59-98ae-1e4461242ddb

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_2a.hex_3a.Thm_ExoticMean_Counterexample_cell_subset_halfline
public import Theorems.hex_aa.hex_70.Thm_ExoticMean_PeriodicSet_indicator_ae
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae
public import Theorems.hex_6e.hex_6e.Thm_ExoticMean_Periodization_mean_interval
public import Theorems.hex_e7.hex_8d.Thm_ExoticMean_Periodization_mean_support_bound
public import Theorems.hex_75.hex_46.Thm_ExoticMean_Periodization_periodize_add
public import Theorems.hex_0b.hex_3c.Thm_ExoticMean_Periodization_periodize_congr
public import Theorems.hex_1d.hex_7b.Thm_ExoticMean_Periodization_periodize_shifted
public import Theorems.hex_c8.hex_25.Thm_ExoticMean_Periodization_raw_cell_recovery
public import Theorems.hex_2d.hex_14.Thm_ExoticMean_linfty_ae_norm_le

section
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
namespace ExoticMean.Counterexample
open Periodization
private lemma truncated_bound (t : ℝ) (u : Input) :
    ∀ᵐ r ∂volume, ‖(truncated t u).val r‖ ≤
      (Ioc (0 : ℝ) t).indicator (fun _ => ‖u‖) r := by
  filter_upwards [input_ae_on_halfline (linfty_ae_norm_le u)] with r hr
  change ‖(Ioc (0 : ℝ) t).indicator (⇑u) r‖ ≤ _
  by_cases h : r ∈ Ioc (0 : ℝ) t
  · simpa [h] using hr h.1.le
  · simp [h]
namespace LocalControlData
variable {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
end LocalControlData
end ExoticMean.Counterexample
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
theorem _root_.solution
    (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (h1 : m one = 1) (hT : ∀ a f, m (translate a f) = m f) :
    Nonempty (LocalControlData m) := by
  refine ⟨{
    out := localOutput m
    formula := ?_
    bound := ?_
    one_value := ?_
    composition := ?_
    periodic_test := ?_ }⟩
  · intro t ht u
    exact ⟨periodize (truncated t u), (truncated t u).periodize_ae, rfl⟩
  · intro t ht u
    exact mean_support_bound m hpos h1 hT (truncated t u) 0 t ‖u‖ ht
      (norm_nonneg _) (truncated_bound t u) |>.trans_eq (by simp)
  · intro t ht
    change m (periodize (truncated t inputOne)) = t
    have heq : periodize (truncated t inputOne) = periodize (interval 0 t 1) := by
      apply periodize_congr
      filter_upwards [input_ae_on_halfline (linftyConst_ae muPlus 1)] with r hr
      change (Ioc (0 : ℝ) t).indicator (⇑inputOne) r =
        (Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ)) r
      by_cases h : r ∈ Ioc (0 : ℝ) t
      · simpa [h, inputOne] using hr h.1.le
      · simp [h]
    rw [heq, mean_interval m hpos h1 hT 0 t ht, sub_zero]
  · intro τ t hτ ht u v w hw
    change m (periodize (truncated (τ + t) w)) =
      m (periodize (truncated τ u)) + m (periodize (truncated t v))
    have heq : periodize (truncated (τ + t) w) =
        periodize (truncated τ u) + periodize (shifted τ (truncated t v)) := by
      apply periodize_add
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ τ := by
        exact ae_iff.mpr (by simp)
      filter_upwards [input_ae_on_halfline hw, hne] with r hr hne
      change (Ioc (0 : ℝ) (τ + t)).indicator (⇑w) r =
        (Ioc (0 : ℝ) τ).indicator (⇑u) r +
          (Ioc (0 : ℝ) t).indicator (⇑v) (-τ + r)
      by_cases h0 : 0 < r
      · have hwr := hr h0.le
        change w r = if r < τ then u r else v (r - τ) at hwr
        by_cases hτr : r < τ
        · have hleft : r ∈ Ioc (0 : ℝ) τ := ⟨h0, hτr.le⟩
          have hall : r ∈ Ioc (0 : ℝ) (τ + t) := ⟨h0, by linarith⟩
          have hoff : -τ + r ∉ Ioc (0 : ℝ) t := by intro h; linarith [h.1]
          simp [hleft, hall, hoff, hwr, hτr]
        · have hτlt : τ < r := lt_of_le_of_ne (not_lt.mp hτr) (Ne.symm hne)
          have hoff : r ∉ Ioc (0 : ℝ) τ := by intro h; linarith [h.2]
          have hiff : -τ + r ∈ Ioc (0 : ℝ) t ↔ r ∈ Ioc (0 : ℝ) (τ + t) := by
            constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
          simp only [Set.indicator, hoff, hiff, ite_false, zero_add]
          split_ifs with h
          · simpa [hτr, sub_eq_neg_add] using hwr
          · rfl
      · have hoff1 : r ∉ Ioc (0 : ℝ) (τ + t) := fun h => h0 h.1
        have hoff2 : r ∉ Ioc (0 : ℝ) τ := fun h => h0 h.1
        have hoff3 : -τ + r ∉ Ioc (0 : ℝ) t := by intro h; linarith [h.1]
        simp [hoff1, hoff2, hoff3]
    rw [heq, map_add, periodize_shifted, hT]
  · intro O
    let u := inputIndicator (O.carrier ∩ cell) (O.measurable.inter cell_measurable)
    change m (periodize (truncated 1 u)) = m O.indicator
    congr 1
    apply Subtype.ext
    apply Lp.ext
    have hcut : (truncated 1 u).val =ᵐ[volume]
        cell.indicator (O.carrier.indicator (fun _ => (1 : ℝ))) := by
      filter_upwards [input_ae_on_halfline
        (linftyIndicator_ae muPlus (O.carrier ∩ cell) (O.measurable.inter cell_measurable))]
        with r hr
      change cell.indicator (⇑u) r = _
      by_cases h : r ∈ cell
      · dsimp [u, inputIndicator]
        rw [indicator_of_mem h, hr (cell_subset_halfline h), indicator_of_mem h]
        by_cases hO : r ∈ O.carrier <;> simp [hO, h]
      · simp [h]
    have hp : Function.Periodic (O.carrier.indicator (fun _ => (1 : ℝ))) 1 := by
      have hmem : Function.Periodic (fun r : ℝ => r ∈ O.carrier) (-1) := by
        intro r
        exact propext (by simpa [add_comm] using O.period r)
      intro r
      have h : (r + 1 ∈ O.carrier) = (r ∈ O.carrier) := by simpa using hmem.neg r
      by_cases hr : r ∈ O.carrier
      · have hr' : r + 1 ∈ O.carrier := Eq.mp h.symm hr
        simp [Set.indicator, hr, hr']
      · have hr' : r + 1 ∉ O.carrier := fun hx => hr (Eq.mp h hx)
        simp [Set.indicator, hr, hr']
    filter_upwards [(truncated 1 u).periodize_ae, O.indicator_ae, ae_shifts hcut]
      with r hr hO hcut
    rw [hr, hO]
    unfold raw
    rw [tsum_congr hcut]
    exact raw_cell_recovery _ hp r
end ExoticMean.Counterexample
