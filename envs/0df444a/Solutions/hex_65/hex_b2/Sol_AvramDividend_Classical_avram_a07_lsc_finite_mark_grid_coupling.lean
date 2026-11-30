-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_finite_mark_grid_coupling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:04:15.035793+00:00
-- url     : https://prove2.me/submissions/ce9cd498-09bd-4597-bf1e-e2efc4c82c88

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_f6.hex_33.Thm_AvramDividend_Classical_avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard
import Theorems.hex_0d.hex_44.Thm_AvramDividend_Classical_avram_ja34_original_all_negative_borel_expected_count_exact
import Theorems.hex_3a.hex_5c.Thm_AvramDividend_Classical_avram_p2_e_compensator_finite_nu_count_ae_finite
import Theorems.hex_8f.hex_1d.Thm_AvramDividend_Classical_avram_a20_original_borel_window_finite_marked_times_card
import Theorems.hex_f6.hex_79.Thm_AvramDividend_Classical_avram_a27_original_finite_marked_support_grid_mismatch_forces_double_source_cell_20261116
import Theorems.hex_37.hex_ab.Thm_AvramDividend_Classical_avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
import Theorems.hex_5c.hex_b1.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_intrinsic_marked_count_measurable
import Theorems.hex_83.hex_97.Thm_AvramDividend_Classical_avram_a26_quadratic_uniform_cell_collision_budget_vanishes_20261116
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

private theorem a07_finite_times
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤) :
    ∀ᵐ ω ∂P, ({u : ℝ≥0 |
      0 < u ∧ u ≤ T ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B}).Finite := by
  let N : Ω → ℝ≥0∞ := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      (Ioc 0 T ×ˢ B)
  have hFin : ∀ᵐ ω ∂P, N ω < ⊤ := by
    apply avram_p2_e_compensator_finite_nu_count_ae_finite
      X 0 T (show (0 : ℝ≥0) ≤ T from zero_le) B hB hν
    simpa only [tsub_zero, N] using
      (avram_ja34_original_all_negative_borel_expected_count_exact X T B hB hNeg)
  filter_upwards [hFin] with ω hω
  let R : Set ℝ≥0 := {u : ℝ≥0 |
    0 < u ∧ (0 : ℝ≥0) < u ∧ u ≤ T ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
    X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B}
  have hCount : N ω = R.encard := by
    simpa only [R, N] using
      (avram_wave4_04a_actual_intrinsic_jump_measure_rectangle_encard
        X ω 0 T B hB)
  have hRawFinite : R.Finite := by
    apply Set.encard_lt_top_iff.mp
    have hE : (R.encard : ℝ≥0∞) < ⊤ := by
      rw [← hCount]
      exact hω
    exact_mod_cast hE
  have hEq : R = {u : ℝ≥0 |
      0 < u ∧ u ≤ T ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
      X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B} := by
    ext u
    simp only [R, Set.mem_setOf_eq]
    tauto
  simpa only [hEq] using hRawFinite

private theorem a07_support
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    ∀ᵐ ω ∂P,
      ∃ S : Finset ℝ≥0,
        (∀ u : ℝ≥0, u ∈ S ↔
          0 < u ∧ u ≤ T ∧
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0 ∧
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ∈ B) ∧
        K ω = S.card := by
  classical
  have hSupport :=
    a07_finite_times
      X T B hB hNeg hν
  filter_upwards [hSupport, hCount] with ω hS hCountω
  let S : Finset ℝ≥0 := hS.toFinset
  refine ⟨S, ?_, ?_⟩
  · intro u
    simp [S]
  · have hFilter : (hS.toFinset.filter
        (fun u : ℝ≥0 => 0 < u ∧ u ≤ T)) = hS.toFinset := by
      ext u
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · exact And.left
      · intro h
        exact ⟨h, ⟨h.1, h.2.1⟩⟩
    have hCard := avram_a20_original_borel_window_finite_marked_times_card
      X ω T B hB 0 T (by exact bot_le) (le_refl _) hS
    have hToReal := congrArg ENNReal.toReal hCard
    have hResult : (K ω : ℝ) = (S.card : ℝ) := by
      rw [hCountω]
      simpa only [hFilter, S, ENNReal.toReal_natCast] using hToReal
    exact_mod_cast hResult

private theorem a07_mismatch
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
      K ω ≠ Z n ω →
      ∃ i ∈ Finset.range n,
        (2 : ℝ) ≤
          (NX ω (Ioc ((i : ℝ≥0) * δ n)
            (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal := by
  classical
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun n ω =>
    ((Finset.range n).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
  change ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
    K ω ≠ Z n ω →
    ∃ i ∈ Finset.range n,
      (2 : ℝ) ≤ (NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal
  filter_upwards [
    a07_support
      X T B hB hNeg hν K hK hCount] with ω hω
  obtain ⟨S, hS, hKω⟩ := hω
  intro n hn hDiff
  have hSource :=
    avram_a27_original_finite_marked_support_grid_mismatch_forces_double_source_cell_20261116
      X ω T B hB S hS n hn
  dsimp only at hSource
  apply hSource
  simpa only [hKω, NX, δ, Z] using hDiff

private theorem a07_shift_collision
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (s T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let r : ℝ := ((T : ℝ)*L)
    (P {ω | (2 : ℝ) ≤ (NX ω (Ioc s (s + T) ×ˢ B)).toReal}).toReal ≤
      r ^ 2 / 2 := by
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let A : Set ℝ≥0∞ := {z | (2 : ℝ) ≤ z.toReal}
  have hA : MeasurableSet A := by
    change MeasurableSet (ENNReal.toReal ⁻¹' Ici (2 : ℝ))
    exact ENNReal.measurable_toReal measurableSet_Ici
  have hShift :
      Measurable (fun ω : Ω => NX ω (Ioc s (s + T) ×ˢ B)) := by
    simpa only [NX] using
      (avram_p2_e_compensator_original_intrinsic_marked_count_measurable
        X s (s + T) (show s ≤ s + T from le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ T from zero_le)) B hB)
  have hOrigin :
      Measurable (fun ω : Ω => NX ω (Ioc 0 T ×ˢ B)) := by
    simpa only [NX] using
      (avram_p2_e_compensator_original_intrinsic_marked_count_measurable
        X 0 T (show (0 : ℝ≥0) ≤ T from zero_le) B hB)
  have hLaw :
      Measure.map (fun ω : Ω => NX ω (Ioc s (s + T) ×ˢ B)) P =
      Measure.map (fun ω : Ω => NX ω (Ioc 0 T ×ˢ B)) P :=
    avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
      X NX (by intro ω; rfl) s T B hB
  have hSame :
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc s (s + T) ×ˢ B)).toReal}).toReal =
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc 0 T ×ˢ B)).toReal}).toReal := by
    change (P ((fun ω => NX ω (Ioc s (s + T) ×ˢ B)) ⁻¹' A)).toReal =
      (P ((fun ω => NX ω (Ioc 0 T ×ˢ B)) ⁻¹' A)).toReal
    rw [← Measure.map_apply hShift hA, ← Measure.map_apply hOrigin hA, hLaw]
  have hBound := hCollision T
  have hBound' :
      (P {ω | (2 : ℝ) ≤ (NX ω (Ioc 0 T ×ˢ B)).toReal}).toReal ≤
        (((T : ℝ)*L)) ^ 2 / 2 := by
    simpa only [NX] using hBound
  exact hSame.le.trans hBound'

private theorem a07_union_collision
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ≥0) (n : ℕ) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let E : ℕ → Set Ω := fun i =>
      {ω | (2 : ℝ) ≤
        (NX ω (Ioc ((i : ℝ≥0) * δ)
          ((i : ℝ≥0) * δ + δ) ×ˢ B)).toReal}
    (P (⋃ i ∈ Finset.range n, E i)).toReal ≤
      (n : ℝ) * (((δ : ℝ)*L) ^ 2 / 2) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let E : ℕ → Set Ω := fun i =>
    {ω | (2 : ℝ) ≤
      (NX ω (Ioc ((i : ℝ≥0) * δ)
        ((i : ℝ≥0) * δ + δ) ×ˢ B)).toReal}
  let r : ℝ := ((δ : ℝ)*L)
  change (P (⋃ i ∈ Finset.range n, E i)).toReal ≤
    (n : ℝ) * (r ^ 2 / 2)
  have hCell (i : ℕ) : (P (E i)).toReal ≤ r ^ 2 / 2 := by
    simpa only [E, NX, r] using
      (a07_shift_collision
        X ((i : ℝ≥0) * δ) δ B hB hNeg hν L hCollision)
  have hCellENN (i : ℕ) :
      P (E i) ≤ ENNReal.ofReal (r ^ 2 / 2) := by
    have hFin : P (E i) ≠ ⊤ := measure_ne_top P (E i)
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal (hCell i)
  have hUnion : P (⋃ i ∈ Finset.range n, E i) ≤
      ∑ i ∈ Finset.range n, P (E i) := by
    exact measure_biUnion_finset_le (Finset.range n) E
  have hSum : (∑ i ∈ Finset.range n, P (E i)) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2) := by
    calc
      (∑ i ∈ Finset.range n, P (E i)) ≤
          ∑ i ∈ Finset.range n, ENNReal.ofReal (r ^ 2 / 2) := by
        exact Finset.sum_le_sum (fun i hi => hCellENN i)
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2) := by
        simp [nsmul_eq_mul]
  have hFinR : (n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (by simp)
  calc
    (P (⋃ i ∈ Finset.range n, E i)).toReal ≤
        ((n : ℝ≥0∞) * ENNReal.ofReal (r ^ 2 / 2)).toReal :=
      ENNReal.toReal_mono hFinR (hUnion.trans hSum)
    _ = (n : ℝ) * (r ^ 2 / 2) := by
      have hq : 0 ≤ r ^ 2 / 2 := by positivity
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]


private theorem a07_coupling
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    ∀ n : ℕ, 0 < n →
      (P {ω : Ω | K ω ≠ Z n ω}).toReal ≤
        (n : ℝ) * (((δ n : ℝ)*L) ^ 2 / 2) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  dsimp only
  intro n hn
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun m => T / (m : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun m ω =>
    ((Finset.range m).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ m)
        (((i + 1 : ℕ) : ℝ≥0) * δ m) ×ˢ B) ≠ 0)).card
  have hRight (i : ℕ) :
      (((i + 1 : ℕ) : ℝ≥0) * δ n) =
        (i : ℝ≥0) * δ n + δ n := by
    simp [Nat.cast_add, add_mul]
  have hPath :=
    a07_mismatch
      X T B hB hNeg hν K hK hCount
  dsimp only at hPath
  have hAE : ∀ᵐ ω ∂P,
      ω ∈ {ω : Ω | K ω ≠ Z n ω} →
      ω ∈ (⋃ i ∈ Finset.range n,
        {ω : Ω | (2 : ℝ) ≤
          (NX ω (Ioc ((i : ℝ≥0) * δ n)
            (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal}) := by
    filter_upwards [hPath] with ω hω
    intro hBad
    rcases hω n hn hBad with ⟨i, hi, htwo⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, htwo⟩⟩
  have hBound :=
    a07_union_collision
      X (δ n) n B hB hNeg hν L hCollision
  dsimp only at hBound
  have hBound' :
      (P (⋃ i ∈ Finset.range n,
        {ω : Ω | (2 : ℝ) ≤
          (NX ω (Ioc ((i : ℝ≥0) * δ n)
            (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal})).toReal ≤
        (n : ℝ) * (((δ n : ℝ)*L) ^ 2 / 2) := by
    simpa only [NX, δ, hRight] using hBound
  change (P {ω : Ω | K ω ≠ Z n ω}).toReal ≤
      (n : ℝ) * (((δ n : ℝ)*L) ^ 2 / 2)
  have hmon := measure_mono_ae hAE
  have hfinite : P (⋃ i ∈ Finset.range n,
      {ω : Ω | (2 : ℝ) ≤
        (NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B)).toReal}) ≠ ⊤ :=
    measure_ne_top P _
  exact (ENNReal.toReal_mono hfinite hmon).trans hBound'

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ)
    (hB : MeasurableSet B) (hNeg : B ⊆ Iio (0 : ℝ)) (hν : X.ν B < ⊤)
    (L : ℝ)
    (hCollision : ∀ t : ℝ≥0,
      (P {ω | (2 : ℝ) ≤
        (((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u, X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
          (Ioc 0 t ×ˢ B)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2)
    (K : Ω → ℕ) (hK : Measurable K)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)).toReal) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
    let Z : ℕ → Ω → ℕ := fun n ω =>
      ((Finset.range n).filter (fun i : ℕ =>
        NX ω (Ioc ((i : ℝ≥0) * δ n)
          (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
    Tendsto (fun n : ℕ => (P {ω : Ω | K ω ≠ Z n ω}).toReal)
      atTop (𝓝 (0 : ℝ)) := by
  classical
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u,
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Ω → ℕ := fun n ω =>
    ((Finset.range n).filter (fun i : ℕ =>
      NX ω (Ioc ((i : ℝ≥0) * δ n)
        (((i + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B) ≠ 0)).card
  let a : ℝ := (T : ℝ) * L
  have hCell (n : ℕ) :
      ((δ n : ℝ)*L) = a / (n : ℝ) := by
    dsimp only [δ, a]
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    ring
  have hUpper : Tendsto (fun n : ℕ =>
      (n : ℝ) * ((((δ n : ℝ)*L)) ^ 2 / 2))
      atTop (𝓝 (0 : ℝ)) := by
    convert (avram_a26_quadratic_uniform_cell_collision_budget_vanishes_20261116 a) using 1
    funext n
    rw [hCell n]
  have hSource :=
    a07_coupling
      X T B hB hNeg hν L hCollision K hK hCount
  have hBound : ∀ᶠ n : ℕ in atTop,
      (P {ω : Ω | K ω ≠ Z n ω}).toReal ≤
        (n : ℝ) * ((((δ n : ℝ)*L)) ^ 2 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simpa only [NX, δ, Z] using hSource n hn
  have hNonneg : ∀ n : ℕ,
      0 ≤ (P {ω : Ω | K ω ≠ Z n ω}).toReal := by
    intro n
    exact ENNReal.toReal_nonneg
  change Tendsto (fun n : ℕ =>
    (P {ω : Ω | K ω ≠ Z n ω}).toReal) atTop (𝓝 (0 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hUpper (Filter.Eventually.of_forall hNonneg) hBound
