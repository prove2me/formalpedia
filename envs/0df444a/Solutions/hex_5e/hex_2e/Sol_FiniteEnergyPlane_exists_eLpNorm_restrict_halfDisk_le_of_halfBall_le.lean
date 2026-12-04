-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:56:12.024229+00:00
-- url     : https://prove2.me/submissions/e9ab18e5-e940-400d-ba03-6a63f2c220f6

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_23.hex_9a.Thm_FiniteEnergyPlane_eLpNorm_restrict_le_add_of_subset_union
import Theorems.hex_f7.hex_df.Thm_FiniteEnergyPlane_eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter
import Mathlib.Topology.MetricSpace.Bounded



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le_aux {F : Type*} [NormedAddCommGroup F] (g : ℕ → ℂ → F)
    (hg : ∀ ν, AEStronglyMeasurable (g ν) volume) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (r rr : ℝ) (hrr : 0 < rr) (N : ℕ) (Cl : ℝ≥0∞) (Ci : ℝ≥0)
    (hloc : ∀ ν, N ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (g ν) q (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ Cl)
    (hint : ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im}) ≤ Ci)
    (hCl : Cl ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C := by
  classical
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hHdef
  have hHm : MeasurableSet H := measurableSet_lt measurable_const Complex.measurable_im
  set T : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-r) r with hTdef
  have hT : IsCompact T := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨tc, htT, htf, hcov⟩ := finite_cover_balls_of_compact hT (by positivity : 0 < rr / 4)
  set Ss : Set ℂ := {z : ℂ | ‖z‖ < r ∧ 0 < z.im} ∩ {z : ℂ | z.im < rr / 4} with hSsdef
  have hSsm : MeasurableSet Ss :=
    ((measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_const Complex.measurable_im)).inter
      (measurableSet_lt Complex.measurable_im measurable_const)
  have hSscov : Ss ⊆ ⋃ x ∈ htf.toFinset, ball x (rr / 2) := by
    intro z hz
    have hzT : ((z.re : ℝ) : ℂ) ∈ T :=
      ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1.1.le), rfl⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hzT)
    refine mem_iUnion₂.2 ⟨x, htf.mem_toFinset.2 hx, ?_⟩
    rw [mem_ball] at hzx ⊢
    have h1 : dist z (z.re : ℂ) = dist z.im 0 := Complex.dist_of_re_eq (by simp)
    rw [Real.dist_eq, sub_zero, abs_of_pos hz.1.2] at h1
    calc dist z x ≤ dist z (z.re : ℂ) + dist (z.re : ℂ) x := dist_triangle _ _ _
      _ < rr / 4 + rr / 4 := by rw [h1]; exact add_lt_add hz.2 hzx
      _ = rr / 2 := by ring
  set Ki : Set ℂ := {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im} with hKidef
  have hKim : MeasurableSet Ki :=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le measurable_const Complex.measurable_im)
  set R : Set ℂ := {z : ℂ | ‖z‖ < r ∧ 0 < z.im} with hRdef
  have hRm : MeasurableSet R := (measurableSet_lt measurable_norm measurable_const).inter
    (measurableSet_lt measurable_const Complex.measurable_im)
  have hRsub : R ⊆ Ki ∪ Ss := by
    intro z hz
    by_cases hzi : rr / 4 ≤ z.im
    · exact Or.inl ⟨hz.1.le, hzi⟩
    · exact Or.inr ⟨hz, not_le.1 hzi⟩
  refine ⟨Ci + (htf.toFinset.card : ℝ≥0) * Cl.toNNReal, fun ν hν => ?_⟩
  have hstrip : eLpNorm (g ν) q (volume.restrict Ss) ≤ (htf.toFinset.card : ℝ≥0∞) * Cl := by
    refine eLpNorm_restrict_le_card_mul_of_subset_biUnion_inter (hg ν) hq H Ss hHm hSsm (fun z hz => hz.1.2) htf.toFinset (rr / 2)
      hSscov Cl (fun x hx => ?_)
    obtain ⟨x', hx', rfl⟩ := htT (htf.mem_toFinset.1 hx)
    exact hloc ν hν x' (abs_le.2 hx')
  calc eLpNorm (g ν) q (volume.restrict R)
      ≤ eLpNorm (g ν) q (volume.restrict Ki) + eLpNorm (g ν) q (volume.restrict Ss) :=
        eLpNorm_restrict_le_add_of_subset_union volume (hg ν) hq hRm hKim hSsm hRsub
    _ ≤ (Ci : ℝ≥0∞) + (htf.toFinset.card : ℝ≥0∞) * Cl := add_le_add (hint ν hν) hstrip
    _ = _ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_toNNReal hCl]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {F : Type*} [NormedAddCommGroup F] (g : ℕ → ℂ → F)
    (hg : ∀ ν, AEStronglyMeasurable (g ν) volume) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (r rr : ℝ) (hrr : 0 < rr) (N : ℕ) (Cl : ℝ≥0∞) (Ci : ℝ≥0)
    (hloc : ∀ ν, N ≤ ν → ∀ x₀ : ℝ, |x₀| ≤ r →
      eLpNorm (g ν) q (volume.restrict (ball (x₀ : ℂ) (rr / 2) ∩ {z : ℂ | 0 < z.im})) ≤ Cl)
    (hint : ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ ≤ r ∧ rr / 4 ≤ z.im}) ≤ Ci)
    (hCl : Cl ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ ν, N ≤ ν →
      eLpNorm (g ν) q (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) ≤ C :=
  exists_eLpNorm_restrict_halfDisk_le_of_halfBall_le_aux g hg hq r rr hrr N Cl Ci hloc hint hCl
