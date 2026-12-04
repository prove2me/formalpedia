-- Prove2me | solution 1 for commonAscendingRenewalUnitTimeBandPositiveFiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:15:09.297534+00:00
-- url     : https://prove2.me/submissions/42143c1b-6474-44df-a167-cb4210adc822

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Mathlib.MeasureTheory.Measure.Restrict

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem boundedTimeBandsFiniteFromTimeDiscountLaplaceV1
    (U : Measure (NNReal × ℝ))
    (hMass : (∫⁻ z : NNReal × ℝ,
      ENNReal.ofReal (Real.exp (-(z.1:ℝ))) ∂U) < ⊤)
    (S : Set (NNReal × ℝ)) (hS : MeasurableSet S)
    (T : NNReal) (hT : ∀ z ∈ S, z.1 ≤ T) :
    U S < ⊤ := by
  let W (z : NNReal × ℝ) := ENNReal.ofReal (Real.exp (-(z.1:ℝ)))
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).neg))
  have he : ENNReal.ofReal (Real.exp (T:ℝ)) * (∫⁻ z : NNReal × ℝ, W z ∂U) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass
  apply lt_of_le_of_lt ?_ he
  rw [← lintegral_indicator_one hS,← lintegral_const_mul _ hW]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ S
  · change S.indicator (1 : NNReal × ℝ → ENNReal) z ≤ ENNReal.ofReal (Real.exp (T:ℝ)) * W z
    rw [indicator_of_mem hz]
    change (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp (T:ℝ)) * W z
    rw [show W z = ENNReal.ofReal (Real.exp (-(z.1:ℝ))) from rfl,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← ENNReal.ofReal_one,← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      have hle : (z.1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT z hz
      linarith))
  · simp [indicator_of_notMem hz]

private theorem sampleNearZeroInMonotoneClockBandMakesPositiveBandMassV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℝ → Set Ω)
    (hMon : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P (A b) ≤ P (A a))
    (hA : ∀ᵐ w ∂P, ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 ≤ r → r ≤ d → w ∈ A r) :
    0 < ∫⁻ r : ℝ in Ici 0, P (A r) ∂volume := by
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hCover : ∀ᵐ w ∂P, w ∈ ⋃ n, A (d n) := by
    filter_upwards [hA] with w hw
    obtain ⟨a,ha,hw⟩ := hw
    obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
    have hN : 1/a < (n:ℝ)+1 := hn.trans_le (by linarith)
    have hm := (div_lt_iff₀ ha).1 hN
    have hh : d n < a := (div_lt_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2 (by simpa only [mul_comm] using hm)
    exact mem_iUnion.mpr ⟨n,hw (d n) (hd n).le hh.le⟩
  have hP : ∃ n : ℕ, 0 < P (A (d n)) := by
    by_contra! no
    have hn : ∀ n : ℕ, P (A (d n)) = 0 := fun n => nonpos_iff_eq_zero.mp (no n)
    have hb : ∀ᵐ w ∂P, w ∉ ⋃ n, A (d n) := by
      rw [ae_iff]
      simp only [not_not]
      change P (⋃ n, A (d n)) = 0
      exact measure_iUnion_null hn
    obtain ⟨w,hw,hb⟩ := (hCover.and hb).exists
    exact hb hw
  obtain ⟨n,hn⟩ := hP
  let p := P (A (d n))
  let C : Set ℝ := Ioc 0 (d n)
  have hC : MeasurableSet C := measurableSet_Ioc
  have hZ : (volume : Measure ℝ).restrict (Ici 0) C = ENNReal.ofReal (d n) := by
    rw [Measure.restrict_apply hC,inter_eq_left.mpr (show C ⊆ Ici 0 from fun _ hr => hr.1.le),
      show (volume : Measure ℝ) C = ENNReal.ofReal (d n-0)
        from Real.volume_Ioc,sub_zero]
  have hp : 0 < p*((volume : Measure ℝ).restrict (Ici 0)) C := by
    rw [hZ]
    exact ENNReal.mul_pos hn.ne' (ENNReal.ofReal_pos.mpr (hd n)).ne'
  calc
    0 < p*((volume : Measure ℝ).restrict (Ici 0)) C := hp
    _ = ∫⁻ r : ℝ in Ici 0, C.indicator (fun _ => p) r ∂volume := by
      rw [lintegral_indicator hC,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ r : ℝ in Ici 0, P (A r) ∂volume := by
      apply lintegral_mono
      intro r
      by_cases hr : r ∈ C
      · rw [indicator_of_mem hr]
        exact hMon r (d n) hr.1.le hr.2
      · simp [indicator_of_notMem hr]

/-- Any genuine bivariate ladder process starting at zero has positive
renewal mass in a positive height band and a positive chronological
time band, despite independent killing. Only survival at label zero is
needed for this positivity. -/
private theorem genuineBivariateLadderPositiveNearOriginRenewalBandV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (E : Ω → WithTop NNReal)
    (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z)
    (hEm : Measurable E)
    (hE : P {w | (0:WithTop NNReal) < E w} = 1)
    (x : ℝ) (hx : 0 < x) :
    0 < ∫⁻ r : ℝ in Ici 0, P {w | (r.toNNReal:WithTop NNReal) < E w ∧
          (Z r.toNNReal w).1 ≤ 1 ∧ ((Z r.toNNReal w).2:ℝ) ≤ x} ∂volume := by
  let A (r : ℝ) : Set Ω := {w | (r.toNNReal:WithTop NNReal) < E w ∧
    (Z r.toNNReal w).1 ≤ 1 ∧ ((Z r.toNNReal w).2:ℝ) ≤ x}
  have h0 : ∀ᵐ w ∂P, (0:WithTop NNReal) < E w := by
    exact (mem_ae_iff_prob_eq_one (hEm measurableSet_Ioi)).2 hE
  have hNear : ∀ᵐ w ∂P, ∃ d : ℝ, 0 < d ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ d → w ∈ A r := by
    filter_upwards [h0,hZ.2.1,hZ.2.2.2.2.2] with w he hw hreg
    have hC : ContinuousAt (fun t : NNReal => Z t w) 0 := by
      have hI : Ici (0:NNReal) = univ := by ext t; simp
      simpa only [hI,continuousWithinAt_univ] using (hreg 0).1
    have hJ : ∀ᶠ r : NNReal in 𝓝 0,
        (r:WithTop NNReal) < E w ∧ (Z r w).1 < 1 ∧ ((Z r w).2:ℝ) < x := by
      have he' : (↑(0:NNReal):WithTop NNReal) < E w := by simpa using he
      have h1 := (WithTop.continuous_coe.continuousAt.tendsto :
        Tendsto (fun u : NNReal => (u:WithTop NNReal)) (𝓝 0) (𝓝 (↑(0:NNReal):WithTop NNReal)))
        (Iio_mem_nhds he')
      have h2 := (continuous_fst.continuousAt.tendsto.comp hC.tendsto)
        (Iio_mem_nhds (show (Z 0 w).1 < 1 by simp [hw]))
      have hp := (NNReal.continuous_coe.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hC.tendsto))
      have h3 := hp (Iio_mem_nhds (show ((Z 0 w).2:ℝ) < x by simpa [hw] using hx))
      filter_upwards [h1,h2,h3] with r a b c
      exact ⟨a,b,c⟩
    obtain ⟨b,hb,hI⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      (show {r : NNReal | (r:WithTop NNReal) < E w ∧ (Z r w).1 < 1 ∧ ((Z r w).2:ℝ) < x} ∈ 𝓝[≥] (0:NNReal)
        from nhdsWithin_le_nhds hJ)
    have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
    refine ⟨(b:ℝ)/2,by positivity,?_⟩
    intro r hr hrd
    have hrb : r.toNNReal < b := (Real.toNNReal_lt_iff_lt_coe hr).2 (by linarith)
    have hh := hI ⟨show (0:NNReal) ≤ r.toNNReal from zero_le,hrb⟩
    exact ⟨hh.1,hh.2.1.le,hh.2.2.le⟩
  apply sampleNearZeroInMonotoneClockBandMakesPositiveBandMassV1 P A ?_ hNear
  intro a b ha hab
  apply measure_mono_ae
  filter_upwards [hZ.2.2.1] with w hZMon hw
  have hi : a.toNNReal ≤ b.toNNReal := Real.toNNReal_le_toNNReal hab
  exact ⟨(WithTop.coe_le_coe.mpr hi).trans_lt hw.1,
    (hZMon.1 hi).trans hw.2.1,
    (show ((Z a.toNNReal w).2:ℝ) ≤ ((Z b.toNNReal w).2:ℝ) from by exact_mod_cast hZMon.2 hi).trans hw.2.2⟩

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (E : Ω → WithTop NNReal)
    (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z)
    (hEm : Measurable E) (hE : P {w | (0:WithTop NNReal) < E w} = 1)
    (U : Measure (NNReal × ℝ))
    (hModel : Kyprianou.Ch05.IsBivariateKilledPotential P
      (fun s w => ((Z s w).1:ℝ)) (fun s w => ((Z s w).2:ℝ)) E
        (U.map (fun u => ((u.1:ℝ),u.2))))
    (hTilt : (∫⁻ z : NNReal × ℝ,
      ENNReal.ofReal (Real.exp (-(z.1:ℝ))) ∂U) < ⊤) :
    let V := (U.restrict (Prod.fst ⁻¹' Icc (0:NNReal) 1)).map Prod.snd
    ∀ x : ℝ, 0 < x → V (Icc 0 x) ≠ 0 ∧ V (Icc 0 x) ≠ ⊤ := by
  dsimp only
  intro x hx
  let W : Set (ℝ × ℝ) := (Icc (0:ℝ) 1) ×ˢ Icc 0 x
  let c : NNReal × ℝ → ℝ × ℝ := fun u => ((u.1:ℝ),u.2)
  let S : Set (NNReal × ℝ) := c ⁻¹' W
  have hW : MeasurableSet W := measurableSet_Icc.prod measurableSet_Icc
  have hc : Measurable c := (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hCr : Prod.snd ⁻¹' Icc (0:ℝ) x ∩ Prod.fst ⁻¹' Icc (0:NNReal) 1 = S := by
    ext z
    simp [S, W, c, NNReal.zero_le_coe, and_assoc, and_comm, and_left_comm]
  rw [Measure.map_apply measurable_snd measurableSet_Icc,
    Measure.restrict_apply (measurableSet_Icc.preimage measurable_snd), hCr]
  refine ⟨?_, (boundedTimeBandsFiniteFromTimeDiscountLaplaceV1 U hTilt S
    (hW.preimage hc) 1 fun z hz => ?_).ne⟩
  · have hh := hModel W hW
    rw [Measure.map_apply hc hW] at hh
    change U S = _ at hh
    rw [hh]
    have hPos := genuineBivariateLadderPositiveNearOriginRenewalBandV1 P Z E hZ hEm hE x hx
    convert hPos.ne' using 2
    funext s
    congr 1
    ext w
    simp [W, NNReal.zero_le_coe, and_assoc, and_comm, and_left_comm]
  · have hh : ((z.1:ℝ) ≤ 1) := hz.1.2
    exact NNReal.coe_le_coe.mp (by simpa using hh)
