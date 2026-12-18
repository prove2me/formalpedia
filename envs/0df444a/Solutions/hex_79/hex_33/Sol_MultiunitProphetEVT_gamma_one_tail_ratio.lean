-- Prove2me | solution 1 for MultiunitProphetEVT.gamma_one_tail_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:01.904884+00:00
-- url     : https://prove2.me/submissions/933c2f53-74e6-4e44-80dc-168684112c29

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_99.hex_b6.Thm_MultiunitProphetEVT_tail_integrable_of_mean

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

/-- Dyadic lower bound for the integrated tail. -/
private lemma R_dyadic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {x : ℝ} (hx : 0 < x) :
    ∀ J : ℕ, ∑ j ∈ Finset.range J, (2 : ℝ) ^ j * x * tailF μ (2 ^ (j + 1) * x) +
      ∫ u in Ioi ((2 : ℝ) ^ J * x), tailF μ u ≤ ∫ u in Ioi x, tailF μ u := by
  have hanti : Antitone (tailF μ) := fun a b hab => by unfold tailF; linarith [(cdf μ).mono hab]
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hle : (2 : ℝ) ^ J * x ≤ 2 ^ (J + 1) * x := by
      have : (2 : ℝ) ^ J ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hsplit : ∫ u in Ioi ((2 : ℝ) ^ J * x), tailF μ u =
        (∫ u in Ioc ((2 : ℝ) ^ J * x) (2 ^ (J + 1) * x), tailF μ u) +
          ∫ u in Ioi ((2 : ℝ) ^ (J + 1) * x), tailF μ u := by
      rw [← Ioc_union_Ioi_eq_Ioi hle]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hint _).mono_set Ioc_subset_Ioi_self) (hint _)
    have hlow := setIntegral_ge_of_const_le_real (μ := volume)
      (s := Ioc ((2 : ℝ) ^ J * x) (2 ^ (J + 1) * x)) (c := tailF μ (2 ^ (J + 1) * x))
      (f := tailF μ) measurableSet_Ioc measure_Ioc_lt_top.ne
      (fun u hu => hanti hu.2) ((hint _).mono_set Ioc_subset_Ioi_self)
    rw [Real.volume_real_Ioc_of_le hle] at hlow
    have e : (2 : ℝ) ^ (J + 1) * x - 2 ^ J * x = 2 ^ J * x := by ring
    rw [e] at hlow
    linarith

/-- In the domain `D_1` with finite mean, `x F̄(x) = o(∫_x^∞ F̄)`. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1)) :
    (∀ x : ℝ, 0 < x → 0 < ∫ u in Ioi x, tailF μ u) ∧
      Tendsto (fun x : ℝ => x * tailF μ x / ∫ u in Ioi x, tailF μ u) atTop (nhds 0) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ 1 one_pos hD
  have hint := tail_integrable_of_mean μ hmean
  have hnn : ∀ y, 0 ≤ tailF μ y := fun y => (hpos y).le
  have hRnn : ∀ y, 0 ≤ ∫ u in Ioi y, tailF μ u :=
    fun y => setIntegral_nonneg measurableSet_Ioi (fun u _ => hnn u)
  have hRpos : ∀ x : ℝ, 0 < x → 0 < ∫ u in Ioi x, tailF μ u := by
    intro x hx
    have h := R_dyadic μ hint hx 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, zero_add, pow_one] at h
    have := hpos (2 * x)
    have := hRnn (2 * x)
    nlinarith
  refine ⟨hRpos, ?_⟩
  -- the sums `Σ_{j<J} 2^j F̄(2^{j+1} x)/F̄(x)` tend to `J/2`
  have hsum : ∀ J : ℕ, Tendsto (fun x : ℝ => ∑ j ∈ Finset.range J,
      (2 : ℝ) ^ j * (tailF μ (2 ^ (j + 1) * x) / tailF μ x)) atTop (nhds ((J : ℝ) / 2)) := by
    intro J
    have : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range J,
        (2 : ℝ) ^ j * (tailF μ (2 ^ (j + 1) * x) / tailF μ x)) atTop
        (nhds (∑ j ∈ Finset.range J, (2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ (-1 / (1 : ℝ)))) :=
      tendsto_finsetSum _ fun j _ => (hrv _ (by positivity)).const_mul _
    convert this using 2
    have : ∀ j ∈ Finset.range J, (2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ (-1 / (1 : ℝ)) = 1 / 2 := by
      intro j _
      rw [div_one, Real.rpow_neg_one, pow_succ]
      field_simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [tendsto_order]
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hRnn x
    have : 0 ≤ x * tailF μ x / ∫ u in Ioi x, tailF μ u := by
      have := hnn x
      positivity
    linarith
  · intro u hu
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 / u + 3)
    have hJ1 : (2 : ℝ) < J := by
      have : 0 < 2 / u := by positivity
      linarith
    filter_upwards [(hsum J).eventually (lt_mem_nhds (show ((J : ℝ) - 1) / 2 < (J : ℝ) / 2 by
      linarith)), eventually_gt_atTop 0] with x h1 hx
    have hR := R_dyadic μ hint hx J
    have hT := hpos x
    have hRx := hRpos x hx
    have hrest := hRnn ((2 : ℝ) ^ J * x)
    -- `R(x) ≥ x F̄(x) (J - 1)/2`
    have hsum_eq : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j * x * tailF μ (2 ^ (j + 1) * x) =
        x * tailF μ x * ∑ j ∈ Finset.range J, (2 : ℝ) ^ j * (tailF μ (2 ^ (j + 1) * x) / tailF μ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    have hge : x * tailF μ x * (((J : ℝ) - 1) / 2) ≤ ∫ u in Ioi x, tailF μ u := by
      have hxT : 0 < x * tailF μ x := mul_pos hx hT
      have := mul_le_mul_of_nonneg_left h1.le hxT.le
      linarith
    rw [div_lt_iff₀ hRx]
    have hxT : 0 < x * tailF μ x := mul_pos hx hT
    have hJu : 1 < u * (((J : ℝ) - 1) / 2) := by
      have h2 : 2 / u < (J : ℝ) - 1 := by linarith
      rw [div_lt_iff₀ hu] at h2
      linarith
    nlinarith
