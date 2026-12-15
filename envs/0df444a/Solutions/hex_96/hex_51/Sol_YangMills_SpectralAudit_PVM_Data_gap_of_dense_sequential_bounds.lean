-- Prove2me | solution 1 for YangMills.SpectralAudit.PVM.Data.gap_of_dense_sequential_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:56:38.142006+00:00
-- url     : https://prove2.me/submissions/d8e0e8e6-a1be-437e-aa6e-214aa66a1e07

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
import Theorems.hex_7a.hex_0f.Thm_YangMills_SpectralAudit_PVM_Data_gap_of_low_projection_null
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.cor_eq_laplace (D : Data H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    D.cor x t = diagonalLaplace (D.μ x) t := by
  rw [Data.cor, D.correlation x t ht, Complex.ofReal_re]
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

/-- Reverse direction when even the upper bound is known only eventually. -/
theorem not_lower_envelope_of_seq_bound_eventually_upper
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
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

/-- A closed spectral interval is null under one common rate and an eventual
sequential upper bound. The observation times are allowed to be negative on
finitely many initial indices. -/
theorem measure_Icc_eq_zero_of_seq_bound_eventually {ν : Measure ℝ} [IsFiniteMeasure ν]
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
  exact not_lower_envelope_of_seq_bound_eventually_upper hbm hA hs hlower hupper
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit

/-- The symmetric compact-interval exhaustion of `(0,m)` used below. -/
theorem iUnion_Icc_div_sub (m : ℝ) (hm : 0 < m) :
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
end YangMills.SpectralAudit

end YangMills.SpectralAudit.PVM

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution (D : Data H) {m : ℝ} (hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟)
    (hbound : ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, D.cor (D.nonvacuum d) (s k) ≤ C * Real.exp (-m * s k)) :
    GapAt D m := by
  apply D.gap_of_low_projection_null hm hdense
  intro d hd
  obtain ⟨C, s, hs, hupper⟩ := hbound d hd
  let _ := D.μ_finite (D.nonvacuum d)
  have hupper_eventually : ∀ᶠ k in atTop,
      diagonalLaplace (D.μ (D.nonvacuum d)) (s k) ≤ C * Real.exp (-m * s k) := by
    filter_upwards [hs.eventually_ge_atTop 0] with k hk
    rw [← D.cor_eq_laplace (D.nonvacuum d) hk]
    exact hupper k
  rw [← iUnion_Icc_div_sub m hm]
  apply measure_iUnion_null
  intro n
  exact measure_Icc_eq_zero_of_seq_bound_eventually (D.μ_support _) 
    (sub_lt_self m (div_pos hm (by positivity))) hs hupper_eventually _
