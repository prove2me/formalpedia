-- Prove2me | solution 1 for Kyprianou.Ch07.iidCompactTestFirstEntryForcesSymmetricDivergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:57:26.443158+00:00
-- url     : https://prove2.me/submissions/0f28da01-84d9-4f62-8720-6355165aea90

import Theorems.hex_d2.hex_d3.Thm_Kyprianou_Ch07_realIidFirstEntryDiscountedRewardResolutionV1
import Theorems.hex_2d.hex_6d.Thm_Kyprianou_Ch07_escapingStrictKillingTransfersDivergentRewardsV1
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (a L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f) (hF : ∀ z, 0 ≤ f z ∧ f z ≤ L)
    (hS : ∀ z ∉ Icc (-a) a, f z = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1)) :
    let G (n : ℕ) (z : ℝ) :=
      ∑' m : ℕ, r n ^ m * ∫ v : Fin m → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
    Tendsto (fun n => G n 0) atTop atTop →
      (∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n x h, |h| ≤ K → |G n (x+h)-G n x| ≤ C) →
      ∀ C : ℝ, ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, C < 2*G n 0-G n (j:ℝ)-G n (-(j:ℝ)) := by
  have stoppedTranslateControlsSymmetricPotentialV1
      (G : ℝ → ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ]
      (y V M : ℝ) (hM : 0 ≤ M) (hq : κ.real univ ≤ 1)
      (hfi : Integrable G κ) (hfi' : Integrable (fun z => G (z-y)) κ)
      (h₁ : G y = ∫ z, G z ∂κ)
      (h₂ : G 0 = V + ∫ z, G (z-y) ∂κ)
      (hb : ∀ᵐ z ∂κ, |G z-G 0| ≤ M ∧ |G (z-y)-G (-y)| ≤ M) :
      V - 2*M - (1-κ.real univ)*|G 0-G (-y)| ≤ 2*G 0-G y-G (-y) := by
    let f (z : ℝ) := (G (z-y)-G (-y))-(G z-G 0)
    have hfi0 : Integrable f κ := (hfi'.sub (integrable_const _)).sub (hfi.sub (integrable_const _))
    have hle : ∀ᵐ z ∂κ, -(2*M) ≤ f z := by
      filter_upwards [hb] with z hz
      dsimp [f]
      linarith [(abs_le.mp hz.1).1,(abs_le.mp hz.1).2,
        (abs_le.mp hz.2).1,(abs_le.mp hz.2).2]
    have hi : -(2*M) ≤ ∫ z, f z ∂κ := by
      have hh := integral_mono_ae (integrable_const (μ := κ) (-(2*M))) hfi0 hle
      simp only [integral_const, smul_eq_mul] at hh
      have hlow : -(2*M) ≤ κ.real univ * (-(2*M)) := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hq (show -(2*M) ≤ 0 by linarith)
      exact hlow.trans hh
    have he : 2*G 0-G y-G (-y) = V + (∫ z, f z ∂κ) +
        (1-κ.real univ)*(G 0-G (-y)) := by
      have hf : (∫ z, f z ∂κ) =
          (∫ z, G (z-y) ∂κ) - κ.real univ * G (-y) -
            ((∫ z, G z ∂κ) - κ.real univ * G 0) := by
        have hi := integral_sub (hfi'.sub (integrable_const (G (-y))))
            (hfi.sub (integrable_const (G 0)))
        have h1 := integral_sub hfi' (integrable_const (G (-y)))
        have h2 := integral_sub hfi (integrable_const (G 0))
        simp only [Pi.sub_apply,integral_const,smul_eq_mul] at hi h1 h2
        simp only [f]
        rw [hi,h1,h2]
      rw [hf]
      linarith [h₁,h₂]
    rw [he]
    have hz := mul_le_mul_of_nonneg_left (neg_abs_le (G 0-G (-y))) (sub_nonneg.mpr hq)
    linarith
  have escapingTabooRewardsForceSymmetricPotentialGrowthV1
      (G : ℕ → ℝ → ℝ) (y : ℕ → ℝ) (V q : ℕ → ℕ → ℝ) (M : ℝ)
      (hq : ∀ j, Tendsto (q j) atTop (𝓝 1))
      (hB : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |G n 0-G n (-y j)| ≤ B)
      (hV : ∀ A : ℝ, ∃ j : ℕ, ∀ᶠ n in atTop, A < V j n)
      (h : ∀ j n, q j n ≤ 1 ∧
        V j n - 2*M - (1-q j n)*|G n 0-G n (-y j)| ≤ 2*G n 0-G n (y j)-G n (-y j)) :
      ∀ C : ℝ, ∃ j : ℕ, ∀ᶠ n in atTop, C < 2*G n 0-G n (y j)-G n (-y j) := by
    intro C
    obtain ⟨j,hj⟩ := hV (C+2*M+1)
    obtain ⟨B,hB0,hBj⟩ := hB j
    refine ⟨j,?_⟩
    have hqB : Tendsto (fun n => (1-q j n)*B) atTop (𝓝 0) := by
      simpa only [sub_self,zero_mul] using ((tendsto_const_nhds (x := (1:ℝ))).sub (hq j)).mul_const B
    filter_upwards [hj,hqB.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
      with n hn hqn
    have hmul := mul_le_mul_of_nonneg_left (hBj n) (sub_nonneg.mpr (h j n).1)
    linarith [(h j n).2]
  have entryMassTendsToOneOfDivergentOriginPotentialV1
      (G : ℕ → ℝ → ℝ) (y M B : ℝ) (hM : 0 ≤ M)
      (q : ℕ → ℝ) (hq : ∀ n, q n ≤ 1)
      (hG : Tendsto (fun n => G n 0) atTop atTop)
      (hB : ∀ n, |G n 0-G n y| ≤ B)
      (hHit : ∀ n, G n y ≤ q n * (G n 0+M)) :
      Tendsto q atTop (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨?_, fun b hb => Eventually.of_forall fun n => (hq n).trans_lt hb⟩
    intro a ha
    have hdiv : 0 < 1-a := sub_pos.mpr ha
    filter_upwards [(tendsto_atTop.1 hG) ((B+a*M+1)/(1-a)),
      (tendsto_atTop.1 hG) 0] with n hgn hgn0
    have hg0 : B+a*M+1 ≤ G n 0*(1-a) := (div_le_iff₀ hdiv).mp hgn
    by_contra! h
    have he := mul_le_mul_of_nonneg_right h (add_nonneg hgn0 hM)
    linarith [(hHit n).trans he,(abs_le.mp (hB n)).2]

  classical
  intro G hDiv hCompact
  obtain ⟨C,hC,hCgap⟩ := hCompact a ha.le
  let P := Measure.infinitePi (fun _ : ℕ => M)
  let X (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Finset.range n,w i
  let T (j m : ℕ) := {w | ∀ i ≤ m, (j:ℝ)+X i w ∉ Icc (-a) a}
  let F (m : ℕ) (w : ℕ → ℝ) := f (X m w)
  let e (j m : ℕ) := ∫ w in T j m, F m w ∂P
  let V (j n : ℕ) := ∑' m : ℕ, r n ^ m * e j m
  have hX (n : ℕ) : Measurable (X n) := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hMarg (m : ℕ) : (∫ w, F m w ∂P) =
      ∫ v : Fin m → ℝ, f (0+∑ i,v i) ∂(Measure.pi fun _ => M) := by
    let I (w : ℕ → ℝ) (i : Fin m) := w i
    let U (z : Fin m → ℝ) := f (0+∑ i,z i)
    have hI : Measurable I := measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)
    have hU : Measurable U := hf.comp (measurable_const.add (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
    have him : P.map I = Measure.pi (fun _ : Fin m => M) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin m => (i:ℕ)) Fin.val_injective,
        Measure.infinitePi_eq_pi]
    have he (w : ℕ → ℝ) : F m w = U (I w) := by simp [F,X,U,I,Fin.sum_univ_eq_sum_range]
    simp only [he]
    rw [← integral_map hI.aemeasurable hU.aestronglyMeasurable,him]
  have hDprob : Tendsto (fun n => ∑' m, r n ^ m * ∫ w, F m w ∂P) atTop atTop := by
    simpa only [hMarg,G] using hDiv
  have hCut (j m : ℕ) : {w | ∀ i < m+1, a-(j:ℝ) < X i w} ⊆ T j m := by
    intro w hw i hi hContra
    have hh := hw i (Nat.lt_succ_of_le hi)
    linarith [hContra.2]
  have hVB : ∀ b : ℝ, ∃ j : ℕ, ∀ᶠ n in atTop, b < V j n :=
    Kyprianou.Ch07.escapingStrictKillingTransfersDivergentRewardsV1 P X hX F
      (fun m => hf.comp (hX m)) a L hL (fun m w => hF _) T hCut r
      (fun n => ⟨by linarith [(hr n).1],(hr n).2⟩) hrt hDprob
  have hStop (j n : ℕ) := Kyprianou.Ch07.realIidFirstEntryDiscountedRewardResolutionV1 M (Icc (-a) a) measurableSet_Icc
    f hf L hL hF hS j (r n) (by linarith [(hr n).1]) (hr n).2
  choose κ hκ hκa hInt₁ hInt₂ hE₁ hE₂ using hStop
  let Q (j n : ℕ) := (κ j n).real univ
  have hQ (j n : ℕ) : Q j n ≤ 1 := by
    dsimp [Q,Measure.real]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hκ j n)
  have hH (j n : ℕ) : ∀ᵐ z ∂κ j n, z ∈ Icc (-a) a := hκa j n
  have hBound (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n, |G n 0-G n (j:ℝ)| ≤ D := by
    obtain ⟨D,hD,hDD⟩ := hCompact (j:ℝ) (by positivity)
    refine ⟨D,hD,fun n => ?_⟩
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    simpa only [zero_add,abs_sub_comm] using hDD n 0 (j:ℝ) (abs_of_nonneg hj).le
  have hQlim (j : ℕ) : Tendsto (Q j) atTop (𝓝 1) := by
    obtain ⟨D,hD,hDD⟩ := hBound j
    apply entryMassTendsToOneOfDivergentOriginPotentialV1 G j C D hC (Q j) (hQ j) hDiv hDD
    intro n
    letI : IsFiniteMeasure (κ j n) := ⟨(hκ j n).trans_lt ENNReal.one_lt_top⟩
    have ha' : ∀ᵐ z ∂κ j n, G n z ≤ G n 0+C := by
      filter_upwards [hH j n] with z hz
      have h := hCgap n 0 z (abs_le.mpr hz)
      simp only [zero_add] at h
      linarith [(abs_le.mp h).2]
    change G n j ≤ _
    rw [show G n j = ∫ z, G n z ∂κ j n from hE₁ j n]
    have h := integral_mono_ae (hInt₁ j n) (integrable_const _) ha'
    simpa [Q,integral_const,smul_eq_mul] using h
  have hBneg (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n, |G n 0-G n (-(j:ℝ))| ≤ D := by
    obtain ⟨D,hD,hDD⟩ := hCompact (j:ℝ) (by positivity)
    refine ⟨D,hD,fun n => ?_⟩
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    simpa only [zero_add,abs_sub_comm] using hDD n 0 (-(j:ℝ))
      (by rw [abs_neg,abs_of_nonneg hj])
  apply escapingTabooRewardsForceSymmetricPotentialGrowthV1 G (fun j => (j:ℝ)) V Q C hQlim hBneg hVB
  intro j n
  refine ⟨hQ j n,?_⟩
  letI : IsFiniteMeasure (κ j n) := ⟨(hκ j n).trans_lt ENNReal.one_lt_top⟩
  apply stoppedTranslateControlsSymmetricPotentialV1 (G n) (κ j n) j (V j n) C hC (hQ j n)
    (hInt₁ j n) (hInt₂ j n) (hE₁ j n) (hE₂ j n)
  filter_upwards [hH j n] with z hz
  have hh := abs_le.mpr hz
  have h1 := hCgap n 0 z hh
  have h2 := hCgap n (-(j:ℝ)) z hh
  rw [zero_add] at h1
  have he : -(j:ℝ)+z = z-(j:ℝ) := by ring
  rw [he] at h2
  exact ⟨h1,h2⟩

