-- Prove2me | solution 1 for YangMills.SpectralAudit.PVM.MeasurableProposal.dense_diagonal_gap_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T10:32:12.132811+00:00
-- url     : https://prove2.me/submissions/10e9380c-595d-447a-a293-ec2aaf616d2d

import Definitions.hex_a6.hex_ff.Def_YangMillsBorelSpectral_Defs
import Theorems.hex_51.hex_4e.Thm_YangMills_SpectralAudit_PVM_diagonalLaplace_le_of_no_low_mass

open YangMills.SpectralAudit.PVM.MeasurableProposal

namespace YangMills.SpectralAudit.PVM.MeasurableProposal.BorelDense

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable section

theorem borel_forward_cor_bounds (D : MeasurableData H) {m : ℝ}
    (hm : 0 < m) (hgap : GapAt D m) (y : H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cor D (nonvacuum D y) t ∧
      cor D (nonvacuum D y) t ≤
        (D.μ (nonvacuum D y)).real univ * Real.exp (-t * m) := by
  let _ := D.μ_finite (nonvacuum D y)
  refine ⟨cor_nonneg D _ ht, ?_⟩
  rw [cor_eq_laplace D (nonvacuum D y) ht]
  exact YangMills.SpectralAudit.PVM.diagonalLaplace_le_of_no_low_mass ht hm.le
    (D.μ_support _) (gap_nonneg D m hgap _) (nonvacuum_zero_measure D y)

theorem borel_not_lower_envelope
    {c : ℝ → ℝ} {m b A C : ℝ} {s : ℕ → ℝ}
    (hbm : b < m) (hA : 0 < A) (hs : Tendsto s atTop atTop)
    (hlower : ∀ᶠ k in atTop, A * Real.exp (-b * s k) ≤ c (s k))
    (hupper : ∀ᶠ k in atTop, c (s k) ≤ C * Real.exp (-m * s k)) : False := by
  have hbound : ∀ᶠ k in atTop, A ≤ C * Real.exp ((b - m) * s k) := by
    filter_upwards [hlower, hupper] with k hklo hkhi
    refine le_of_mul_le_mul_right (a := Real.exp (-b * s k)) ?_ (Real.exp_pos _)
    calc
      A * Real.exp (-b * s k) ≤ c (s k) := hklo
      _ ≤ C * Real.exp (-m * s k) := hkhi
      _ = (C * Real.exp ((b - m) * s k)) * Real.exp (-b * s k) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have harg : Tendsto (fun k => (b - m) * s k) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hbm)).mpr hs
  have hlim : Tendsto (fun k => C * Real.exp ((b - m) * s k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  have : A ≤ 0 := ge_of_tendsto hlim hbound
  linarith

theorem borel_measure_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {m b C : ℝ} {s : ℕ → ℝ} (hν : ν (Iio 0) = 0)
    (hbm : b < m) (hs : Tendsto s atTop atTop)
    (hupper : ∀ᶠ k in atTop, diagonalLaplace ν (s k) ≤ C * Real.exp (-m * s k))
    (a : ℝ) : ν (Icc a b) = 0 := by
  by_contra hmass
  have hA : 0 < (ν (Icc a b)).toReal :=
    ENNReal.toReal_pos hmass (measure_ne_top _ _)
  have hst : ∀ᶠ k in atTop, 0 ≤ s k := hs.eventually_ge_atTop 0
  have hlower : ∀ᶠ k in atTop,
      (ν (Icc a b)).toReal * Real.exp (-b * s k) ≤ diagonalLaplace ν (s k) := by
    filter_upwards [hst] with k hk
    simpa only [neg_mul, mul_comm b (s k)] using
      (diagonalLaplace_Icc_lower (ν := ν) (t := s k) (b := b) hk hν a)
  exact borel_not_lower_envelope hbm hA hs hlower hupper

/-- The compact-interval exhaustion used by the eventual scalar tail argument. -/
theorem borel_iUnion_Icc_div_sub (m : ℝ) (hm : 0 < m) :
    (⋃ n : ℕ, Icc (m / ((n : ℝ) + 2)) (m - m / ((n : ℝ) + 2))) = Ioo 0 m := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hax, hxb⟩ := mem_iUnion.mp hx
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have ha : 0 < m / ((n : ℝ) + 2) := div_pos hm hden
    exact mem_Ioo.mpr ⟨ha.trans_le hax, hxb.trans_lt (sub_lt_self m ha)⟩
  · intro hx
    have hxm : 0 < x / m := div_pos hx.1 hm
    have hmxm : 0 < (m - x) / m := div_pos (sub_pos.mpr hx.2) hm
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hxm hmxm)
    have hrecip : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by norm_num)
    have hn' : 1 / ((n : ℝ) + 2) < min (x / m) ((m - x) / m) :=
      hrecip.trans_lt hn
    have hnx : 1 / ((n : ℝ) + 2) < x / m := (lt_min_iff.mp hn').1
    have hnm : 1 / ((n : ℝ) + 2) < (m - x) / m := (lt_min_iff.mp hn').2
    have hdivx : m / ((n : ℝ) + 2) < x := by
      calc
        m / ((n : ℝ) + 2) = m * (1 / ((n : ℝ) + 2)) := by ring
        _ < m * (x / m) := mul_lt_mul_of_pos_left hnx hm
        _ = x := by field_simp
    have hdivm : m / ((n : ℝ) + 2) < m - x := by
      calc
        m / ((n : ℝ) + 2) = m * (1 / ((n : ℝ) + 2)) := by ring
        _ < m * ((m - x) / m) := mul_lt_mul_of_pos_left hnm hm
        _ = m - x := by field_simp
    exact mem_iUnion.mpr ⟨n, hdivx.le, by linarith⟩

theorem borel_gap_of_dense_sequential_bounds (D : MeasurableData H)
    {m : ℝ} (hm : 0 < m) {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟)
    (hbound : ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, cor D (nonvacuum D d) (s k) ≤ C * Real.exp (-m * s k)) :
    GapAt D m := by
  apply gap_of_low_projection_null D hdense
  intro d hd
  obtain ⟨C, s, hs, hupper⟩ := hbound d hd
  let _ := D.μ_finite (nonvacuum D d)
  have hupper_eventually : ∀ᶠ k in atTop,
      diagonalLaplace (D.μ (nonvacuum D d)) (s k) ≤ C * Real.exp (-m * s k) := by
    filter_upwards [hs.eventually_ge_atTop 0] with k hk
    rw [← cor_eq_laplace D (nonvacuum D d) hk]
    exact hupper k
  rw [← borel_iUnion_Icc_div_sub m hm]
  apply measure_iUnion_null
  intro n
  exact borel_measure_Icc_eq_zero (D.μ_support _)
    (sub_lt_self m (div_pos hm (by positivity))) hs hupper_eventually _

end
end YangMills.SpectralAudit.PVM.MeasurableProposal.BorelDense

open Filter Topology Set MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution (D : MeasurableData H) {m : ℝ} (hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟) :
    GapAt D m ↔ ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, cor D (nonvacuum D d) (s k) ≤ C * Real.exp (-m * s k) := by
  constructor
  · intro hgap d hd
    refine ⟨(D.μ (nonvacuum D d)).real univ, fun k => (k : ℝ),
      tendsto_natCast_atTop_atTop, ?_⟩
    intro k
    simpa [mul_comm] using
      (BorelDense.borel_forward_cor_bounds D hm hgap d (Nat.cast_nonneg k)).2
  · exact BorelDense.borel_gap_of_dense_sequential_bounds D hm hdense

