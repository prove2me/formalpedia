-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec6_head_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:15.372527+00:00
-- url     : https://prove2.me/submissions/93f0f657-5358-460d-8c03-0961c759d94c

import Theorems.hex_59.hex_f5.Thm_IdentityTesting39_ExactRadius_head_laws
import Theorems.hex_3e.hex_15.Thm_IdentityTesting39_ExactRadius_head_normalize
import Theorems.hex_13.hex_67.Thm_IdentityTesting39_ExactRadius_head_poisson_hellinger

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

lemma HEAD_scalarMoments_dirac (q v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ScalarMoments q v ((v-q)^2) (max (v-q) 0) (max (q-v) 0) := by
  refine ⟨Measure.dirac v, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ae_dirac_iff (measurableSet_Icc)).2 hv
  all_goals simp [integral_dirac]

lemma HEAD_feasible {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (hq : ProbabilityVector q) (hε : StrictRadius q ε) (hL : Largest q i₀) (h1 : q i₀ < 1) :
    (feasibleMoments q ε (.excess i₀)).Nonempty := by
  classical
  have hT : (Finset.univ.erase i₀).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs := hq.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hne, Finset.sum_empty] at hs
    linarith
  obtain ⟨m, hmT, hmin⟩ := Finset.exists_min_image _ q hT
  have hm0 : m ≠ i₀ := Finset.ne_of_mem_erase hmT
  have hqm : ∀ i, q m ≤ q i := by
    intro i
    by_cases hi : i = i₀
    · subst hi; exact hL m
    · exact hmin i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
  have hq0 : ∀ i, 0 ≤ q i := hq.1
  have hqm1 : q m ≤ 1 := by
    have := Finset.single_le_sum (fun i _ => hq0 i) (Finset.mem_univ m); rw [hq.2] at this; exact this
  -- ε ≤ 1 - q m
  obtain ⟨hε0, p', hp', hTV⟩ := hε
  have hp0 : ∀ i, 0 ≤ p' i := hp'.1
  have hp1 : ∀ i, p' i ≤ 1 := by
    intro i
    have := Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ i); rw [hp'.2] at this; exact this
  have hbound : ∀ i, |p' i - q i| ≤ p' i + q i - 2 * (p' i * q m) := by
    intro i
    have h1 := hqm i; have h2 := hp0 i; have h3 := hp1 i; have h4 := hq0 m
    rcases le_total (p' i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith
  have hTVle : FoundationsRL.GeneralDM.totalVariationDiscrete p' q ≤ 1 - q m := by
    unfold FoundationsRL.GeneralDM.totalVariationDiscrete
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp'.2, hq.2, ← Finset.mul_sum,
      ← Finset.sum_mul, hp'.2] at this
    linarith
  let p : ι → ℝ := fun i => if i = m then 1 else 0
  refine ⟨deterministicTuple q p (.excess i₀), ?_⟩
  have hpI : ∀ i, p i ∈ Set.Icc (0:ℝ) 1 := by
    intro i; by_cases h : i = m <;> simp [p, h]
  have hsum : ∑ i, p i = 1 := by simp [p]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa [deterministicTuple, hi] using HEAD_scalarMoments_dirac (q i) (p i) (hpI i)
  · intro i; simpa [deterministicTuple] using (hpI i).1
  · simpa [deterministicTuple] using hsum
  · intro i hi; simp [deterministicTuple, hi]
  · show ε ≤ ∑ i ∈ quadraticCoords (Branch.excess i₀), deterministicTuple q p (.excess i₀) i 2
    have hI : quadraticCoords (Branch.excess i₀) = Finset.univ.erase i₀ := rfl
    have : ∑ i ∈ quadraticCoords (Branch.excess i₀), deterministicTuple q p (.excess i₀) i 2
        = ∑ i ∈ Finset.univ.erase i₀, max (p i - q i) 0 := by
      apply Finset.sum_congr rfl; intro i hi; rw [hI] at hi; simp [deterministicTuple, hI, hi]
    rw [this, ← Finset.add_sum_erase _ _ hmT]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase m, max (p i - q i) 0 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have him : i ≠ m := Finset.ne_of_mem_erase hi
      simp [p, him, hq0 i]
    rw [hrest]; simp only [p, if_pos rfl]
    rw [max_eq_left (by linarith)]; linarith

set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ j₀ : ℝ, 0 < j₀ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      programValue q ε n (.excess i₀) ≤ j₀ →
      ∃ π : Measure (ι → ℝ), NormalizedPrior π ∧
        (∀ᵐ p ∂π, ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q) ∧
        MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n q) ≤ 1/4 := by
  obtain ⟨K, j₁, hK, hj₁, hlaws⟩ := head_laws
  set t : ℝ := 1 / (2000 * (K + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; nlinarith
  refine ⟨min (j₁/2) (t^4/2), by positivity, ?_⟩
  intro ι _ _ q ε n i₀ hq hε hL h8 h1 hn hnα hJ
  set j : ℝ := 2 * min (j₁/2) (t^4/2) with hj
  have hj0 : 0 < j := by positivity
  have hjj₁ : j ≤ j₁ := by have := min_le_left (j₁/2) (t^4/2); linarith
  have hjt : j ≤ t^4 := by have := min_le_right (j₁/2) (t^4/2); linarith
  -- a witness
  obtain ⟨y, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (b := j)
    ((HEAD_feasible q ε i₀ hq hε hL h1).image _)
    (lt_of_le_of_lt hJ (by
      have : 0 < min (j₁/2) (t^4/2) := by positivity
      linarith))
  obtain ⟨μ, hμ₀, hμ, hβ, hV, hmarg, htail, hmean⟩ :=
    hlaws ι q ε n j i₀ x hq hε hL h8 h1 hn hnα hx hlt.le hj0 hjj₁
  set β := ∑ i ∈ Finset.univ.erase i₀, scalarMean (μ i) with hβdef
  set V := ∑ i ∈ Finset.univ.erase i₀, scalarVariance (μ i) with hVdef
  set r : ι → ℝ := fun i => if i = i₀ then 1 - β else scalarMean (μ i) with hrdef
  -- s = j^(1/4)
  set s : ℝ := Real.sqrt (Real.sqrt j) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = Real.sqrt j := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hst : s ≤ t := by
    have h4 : s^4 = j := by
      rw [show s^4 = (s^2)^2 by ring, hss, Real.sq_sqrt hj0.le]
    by_contra hc; push_neg at hc
    have : t^4 < s^4 := by gcongr
    linarith
  have hs1 : s ≤ 1 := le_trans hst ht1
  have hn1 : 1 ≤ n := by nlinarith [hq.1 i₀]
  have hV0 : 0 ≤ V := by
    apply Finset.sum_nonneg; intro i _; unfold scalarVariance
    exact integral_nonneg (fun u => sq_nonneg _)
  have hVle : V ≤ K * s^2 := by
    rw [hss]; have : V ≤ n * V := le_mul_of_one_le_left hV0 hn1
    linarith
  have h1β : 1/16 ≤ 1 - β := by linarith
  have hβ1 : β < 1 := by linarith
  -- c from Hellinger
  have hc := head_poisson_hellinger (ι := ι) n hn.le r q
  have hc' : Real.sqrt (n * ∑ i, (Real.sqrt (r i) - Real.sqrt (q i))^2) ≤ Real.sqrt K * s := by
    rw [← Real.sqrt_sq hs0, ← Real.sqrt_mul hK.le, hss]
    exact Real.sqrt_le_sqrt hmean
  have hVβ : V/(1-β)^2 ≤ 256 * (K * s^2) := by
    rw [div_le_iff₀ (by positivity)]
    have h' : (1:ℝ)/256 ≤ (1-β)^2 := by nlinarith
    have hKs0 : 0 ≤ K*s^2 := by positivity
    calc V ≤ K*s^2 := hVle
      _ = 256*(K*s^2)*(1/256) := by ring
      _ ≤ 256*(K*s^2)*(1-β)^2 := by gcongr
  have hsK : (K + 1) * s ≤ 1/2000 := by
    calc (K+1) * s ≤ (K+1) * t := by gcongr
      _ = 1/2000 := by rw [ht]; field_simp
  have hsqK : Real.sqrt K ≤ K + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hKs : K * s^2 ≤ (K+1) * s := by nlinarith
  have hsmall : 1/100 + V/(1-β)^2 < 1 := by linarith
  obtain ⟨π, hπ, hstrict, hTV⟩ := head_normalize q ε n i₀ μ hq hn hμ₀ hμ (1/100)
    (K * Real.sqrt (Real.sqrt j)) (Real.sqrt (n * ∑ i, (Real.sqrt (r i) - Real.sqrt (q i))^2))
    hβ1 hmarg hsmall htail hc
  refine ⟨π, hπ, hstrict, le_trans hTV ?_⟩
  have hnV : Real.sqrt (n*V/(1-β)) ≤ 4 * Real.sqrt K * s := by
    have : n*V/(1-β) ≤ (4 * Real.sqrt K * s)^2 := by
      rw [div_le_iff₀ (by linarith)]
      have hK2 : (Real.sqrt K)^2 = K := Real.sq_sqrt hK.le
      have : (4 * Real.sqrt K * s)^2 = 16 * K * s^2 := by rw [mul_pow, mul_pow, hK2]; ring
      rw [this]
      have hKs0 : 0 ≤ K*s^2 := by positivity
      have hnV' : n * V ≤ K * s^2 := by rw [hss]; exact hV
      calc n * V ≤ K * s^2 := hnV'
        _ = 16 * K * s^2 * (1/16) := by ring
        _ ≤ 16 * K * s^2 * (1-β) := by gcongr
    calc Real.sqrt (n*V/(1-β)) ≤ Real.sqrt ((4 * Real.sqrt K * s)^2) := Real.sqrt_le_sqrt this
      _ = 4 * Real.sqrt K * s := Real.sqrt_sq (by positivity)
  have e1 : Real.sqrt (n*V/(1-β)) ≤ 4 * ((K+1) * s) := by
    calc _ ≤ 4 * Real.sqrt K * s := hnV
      _ ≤ 4 * (K+1) * s := by gcongr
      _ = _ := by ring
  have e2 : Real.sqrt (n * ∑ i, (Real.sqrt (r i) - Real.sqrt (q i))^2) ≤ (K+1) * s :=
    le_trans hc' (by gcongr)
  have e3 : K * s ≤ (K+1) * s := by nlinarith
  rw [← hs]
  linarith
