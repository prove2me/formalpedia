-- Prove2me | solution 1 for Kyprianou.Ch05.exercise52CorrectedYPassagePositivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:11:30.395386+00:00
-- url     : https://prove2.me/submissions/c331df3b-e0b9-41a4-aab5-1ef7896979a3

import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_32.hex_30.Thm_Kyprianou_Ch02_canonicalMarginalSmallTimeDataV2
import Theorems.hex_98.hex_74.Thm_Kyprianou_Ch02_boundedContinuousNegativeCutoffV1
import Theorems.hex_15.hex_46.Thm_Kyprianou_Ch02_levyBoundedContinuousVanishingNearZeroIntegrableV1
import Theorems.hex_42.hex_c0.Thm_Kyprianou_Ch02_levyEqualGridProductExpectationPowerV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

/-- Exercise 5.2 (corrected), part (a-i): the risk process crosses every positive level with positive probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y X Xleft : NNReal → Omega → Real)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hLevy : ProbabilityTheory.IsLevyProcess Y P)
    (hLK : ∀ (t : NNReal) (xi : Real),
      charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
       (∫⁻ z in Set.Ioo (-1 : Real) 1,
         ENNReal.ofReal |z| ∂triplet.levyMeasure) < ⊤)
    (hPositiveJumps : triplet.levyMeasure (Set.Iio 0) = 0)
    (hDownwardDrift : ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => Y t omega) atTop atBot)
    (m : Real)
    (hM : m =
       ∫ z in Set.Ioi (0 : Real),
         (triplet.levyMeasure (Set.Ioi z)).toReal ∂volume)
    (hMPositive : 0 < m)
    (F : Measure Real)
    (hJumpLaw : F = ascendingRecordJumpDistribution
      triplet.levyMeasure m)
    (deathX : Omega → WithTop NNReal)
    (hX : IsKilledSubordinator P X deathX 0)
    (hXCompoundPoisson : ∀ (t : NNReal) (theta : Real),
        0 ≤ theta →
          (∫ omega, Real.exp (-theta*X t omega) ∂P) =
            Real.exp (-(t : Real) *
              (∫ z in Set.Ioi 0,
                (1-Real.exp (-theta*z)) ∂F)))
    (hLeftX : IsLeftLimitVersion P X Xleft)
    :
  ∀ x : Real, 0 < x →
      0 < (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal := by
  classical
  let nu := triplet.levyMeasure
  have hc := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hLevy
  obtain ⟨a, ha, hna⟩ : ∃ a : ℝ, 0 < a ∧ 0 < nu (Set.Ioi a) := by
    by_contra! hn
    have hz : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
        (nu (Set.Ioi z)).toReal = 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        measurableSet_Ioi] with z hz
      have h : nu (Set.Ioi z) = 0 := by simpa using hn z hz
      simp [h]
    have hm0 : m = 0 := hM.trans ((integral_congr_ae hz).trans (by simp))
    exact (ne_of_gt hMPositive) hm0
  obtain ⟨t, ht, hta⟩ : ∃ t : NNReal, 0 < t ∧
      0 < P {w : Omega | a < Y t w} := by
    by_contra! hn
    let time (v : {v : ℝ // 0 < v}) : NNReal := ⟨v.val, v.property.le⟩
    let M (v : {v : ℝ // 0 < v}) : ProbabilityMeasure ℝ :=
      ⟨P.map (Y (time v)), Measure.isProbabilityMeasure_map (hc (time v))⟩
    have hT (v : {v : ℝ // 0 < v}) (xi : ℝ) :
        charFun (M v : Measure ℝ) xi = Complex.exp
          ((v.val : ℂ) * Kyprianou.Ch01.levyTripleExponent triplet xi) :=
      hLK (time v) xi
    obtain ⟨r, b, v, ts, hr, hnull, ht0, hb, hv, hd, hvar, hjump⟩ :=
      Kyprianou.Ch02.canonicalMarginalSmallTimeDataV2 M triplet hT
    obtain ⟨f, hf0, hfzero, hfpos⟩ :=
      Kyprianou.Ch02.boundedContinuousNegativeCutoffV1 a ha
    let g := f.compContinuous (⟨fun z : ℝ => -z, continuous_neg⟩ : C(ℝ, ℝ))
    have hg0 (z : ℝ) : 0 ≤ g z := hf0 (-z)
    have hgz (z : ℝ) (hz : z ≤ a) : g z = 0 := hfzero (-z) (by linarith)
    have hgp (z : ℝ) (hz : a < z) : 0 < g z := hfpos (-z) (by linarith)
    have hnear (z : ℝ) (hz : |z| < a) : g z = 0 := hgz z (abs_lt.mp hz).2.le
    have hfi := Kyprianou.Ch02.levyBoundedContinuousVanishingNearZeroIntegrableV1
      nu triplet.levyMeasure_isLevyMeasure g a ha hnear
    have hgi : 0 < ∫ z, g z ∂nu := by
      rw [integral_pos_iff_support_of_nonneg hg0 hfi]
      exact hna.trans_le (measure_mono (fun z hz => ne_of_gt (hgp z hz)))
    have hM0 (v : {v : ℝ // 0 < v}) : ∫ z, g z ∂(M v : Measure ℝ) = 0 := by
      have hm0 : (M v : Measure ℝ) (Set.Ioi a) = 0 := by
        change P.map (Y (time v)) (Set.Ioi a) = 0
        rw [Measure.map_apply_of_aemeasurable (hc (time v)) measurableSet_Ioi]
        exact le_antisymm (hn (time v) v.property) zero_le
      have hae : ∀ᵐ z ∂(M v : Measure ℝ), z ≤ a := by
        rw [ae_iff]
        simpa only [not_le, Set.Ioi] using hm0
      calc
        _ = ∫ z, (0 : ℝ) ∂(M v : Measure ℝ) :=
          integral_congr_ae (hae.mono hgz)
        _ = 0 := by simp
    have hl := hjump g ⟨a, ha, hnear⟩
    simp only [hM0, mul_zero] at hl
    exact (ne_of_gt hgi) (tendsto_nhds_unique hl tendsto_const_nhds)
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (x / a)
  have hnx : x < (n : ℝ) * a := (div_lt_iff₀ ha).mp hn
  have hnx' : x < ((n + 1 : ℕ) : ℝ) * a := by push_cast; linarith
  let T : NNReal := t * ((n + 1 : ℕ) : NNReal)
  let g (k : ℕ) : NNReal := T * (k : NNReal) / ((n + 1 : ℕ) : NNReal)
  let D (k : ℕ) (w : Omega) : ℝ := Y (g (k+1)) w - Y (g k) w
  have hN : ((n + 1 : ℕ) : NNReal) ≠ 0 := by positivity
  have hT : 0 < T := mul_pos ht (by positivity)
  have hTdiv : T / ((n + 1 : ℕ) : NNReal) = t := by
    exact mul_div_cancel_right₀ t hN
  have hg0 : g 0 = 0 := by simp [g]
  have hgN : g (n+1) = T := by simp [g]
  let f : ℝ → ℝ := (Set.Ioi a).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hfp : 0 < ∫ w, f (Y t w) ∂P := by
    have hfi : Integrable (fun w => f (Y t w)) P := by
      apply Integrable.of_bound (hf.comp_aemeasurable (hc t)).aestronglyMeasurable 1
      filter_upwards with w
      change ‖f (Y t w)‖ ≤ 1
      by_cases h : a < Y t w <;> simp [f, h]
    rw [integral_pos_iff_support_of_nonneg (fun w => by
      simp only [f, Set.indicator_apply]; split <;> simp) hfi]
    have heq : Function.support (fun w => f (Y t w)) = {w | a < Y t w} := by
      ext w
      simp [f, Function.mem_support]
    rwa [heq]
  have hp := Kyprianou.Ch02.levyEqualGridProductExpectationPowerV1 P Y hLevy T n f hf
  change (∫ w, ∏ i : Fin (n+1), f (D i.val w) ∂P) =
    (∫ w, f (Y (T / ((n+1 : ℕ) : NNReal)) w) ∂P) ^ (n+1) at hp
  rw [hTdiv] at hp
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have hno : ∀ᵐ w ∂P, ¬ PassageFinite Y (fun _ => ⊤) x w := by
    rw [ae_iff]
    simpa only [not_not] using hz
  have hzero : (∫ w, ∏ i : Fin (n+1), f (D i.val w) ∂P) = 0 := by
    calc
      _ = ∫ w, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hno] with w hw
        by_contra hne
        have hall (i : Fin (n+1)) : a < D i.val w := by
          by_contra! hi
          exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (by
            simp [f, not_lt_of_ge hi]))
        have htel (k : ℕ) : ∑ i ∈ Finset.range k, D i w =
            Y (g k) w - Y (g 0) w := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [D]
            ring
        have hs : (∑ i : Fin (n+1), D i.val w) = Y T w := by
          rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => D i w), htel, hgN, hg0,
            congrFun hLevy.start_zero w, sub_zero]
        have hsum : ((n+1 : ℕ) : ℝ) * a < ∑ i : Fin (n+1), D i.val w := by
          calc
            _ = ∑ _ : Fin (n+1), a := by simp [nsmul_eq_mul]
            _ < _ := Finset.sum_lt_sum (fun i _ => (hall i).le)
              ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _, hall _⟩
        have hval : x < Y T w := hnx'.trans (hsum.trans_le hs.le)
        apply hw
        unfold PassageFinite strictUpcrossing
        intro htop
        have hle : sInf ((fun s : NNReal => (s : WithTop NNReal)) ''
            {s : NNReal | 0 < s ∧ (s : WithTop NNReal) < (⊤ : WithTop NNReal) ∧
              x < Y s w}) ≤ (T : WithTop NNReal) :=
          sInf_le ⟨T, ⟨hT, WithTop.coe_lt_top T, hval⟩, rfl⟩
        rw [htop] at hle
        exact (not_le_of_gt (WithTop.coe_lt_top T)) hle)
      _ = 0 := by simp
  rw [hzero] at hp
  exact (ne_of_gt (pow_pos hfp (n+1))) hp.symm



