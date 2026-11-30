-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_laws
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:55:41.495716+00:00
-- url     : https://prove2.me/submissions/4edf78c0-52d8-4fa4-b526-8c26c27d97ce

import Theorems.hex_62.hex_c8.Thm_IdentityTesting39_ExactRadius_head_project
import Theorems.hex_50.hex_bf.Thm_IdentityTesting39_ExactRadius_head_margin_light
import Theorems.hex_8b.hex_24.Thm_IdentityTesting39_ExactRadius_head_margin_heavy
import Theorems.hex_24.hex_fd.Thm_IdentityTesting39_ExactRadius_head_chebyshev
import Theorems.hex_e5.hex_c4.Thm_IdentityTesting39_ExactRadius_head_closeness

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open IdentityTesting39.ExactRadius

namespace HEADLaws

lemma tp_prob (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointLaw lo hi p) := by
  constructor
  simp only [twoPointLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0]; simp

lemma tp_integral (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ u, f u ∂(twoPointLaw lo hi p) = (1-p) * f lo + p * f hi := by
  unfold twoPointLaw
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0]
  · simp [smul_eq_mul]
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma tp_nonneg (lo hi p : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    NonnegativeSecondMomentLaw (twoPointLaw lo hi p) := by
  refine ⟨tp_prob lo hi p hp0 hp1, ?_, ?_⟩
  · unfold twoPointLaw
    rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_le measurable_const measurable_id)).2 hlo) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_le measurable_const measurable_id)).2
        (le_trans hlo hlh)) _
  · unfold twoPointLaw
    exact ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

lemma tp_mean (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    scalarMean (twoPointLaw lo hi p) = tpMean lo hi p := by
  unfold scalarMean tpMean; rw [tp_integral lo hi p hp0 hp1 (fun u => u)]; ring

lemma tp_var (lo hi p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    scalarVariance (twoPointLaw lo hi p) = tpVar lo hi p := by
  unfold scalarVariance; rw [tp_mean lo hi p hp0 hp1, tp_integral lo hi p hp0 hp1]
  unfold tpMean tpVar; ring

lemma aug_mono {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n K K' j : ℝ) (i₀ : ι)
    (lo hi p : ι → ℝ) (A : Finset ι) (hj : 0 ≤ j) (hKK : K ≤ K')
    (h : HeadAugmentedFamily q ε n K j i₀ lo hi p A) :
    HeadAugmentedFamily q ε n K' j i₀ lo hi p A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hs : 0 ≤ Real.sqrt j := Real.sqrt_nonneg j
  refine ⟨h1, h2, h3, le_trans h4 (by gcongr), le_trans h5 (by gcongr), h6, h7, h8,
    le_trans h9 (by gcongr), le_trans h10 (by gcongr)⟩

end HEADLaws

set_option maxHeartbeats 1000000 in
open HEADLaws in
theorem solution :
    ∃ K j₁ : ℝ, 0 < K ∧ 0 < j₁ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι)
      (x : MomentFamily ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      x ∈ feasibleMoments q ε (.excess i₀) → objective q (.excess i₀) n x ≤ j →
      0 < j → j ≤ j₁ →
      ∃ μ : ι → Measure ℝ, μ i₀ = Measure.dirac 0 ∧
        (∀ i, i ≠ i₀ → NonnegativeSecondMomentLaw (μ i)) ∧
        let β := ∑ i ∈ Finset.univ.erase i₀, scalarMean (μ i)
        let V := ∑ i ∈ Finset.univ.erase i₀, scalarVariance (μ i)
        let r : ι → ℝ := fun i => if i = i₀ then 1 - β else scalarMean (μ i)
        β ≤ 15/16 ∧ n*V ≤ K*Real.sqrt j ∧
        (Measure.pi μ {U | ∑ i ∈ Finset.univ.erase i₀, max (U i - q i) 0 ≤ ε}).toReal ≤ 1/100 ∧
        MarkovChainCLT.tvDist
          (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
            else scalarPoissonMixture n (μ i))) (poissonExperiment n r) ≤
          K*Real.sqrt (Real.sqrt j) ∧
        n * ∑ i, (Real.sqrt (r i) - Real.sqrt (q i))^2 ≤ K*Real.sqrt j := by
  obtain ⟨K1, j1, hK1, hj1, hlight⟩ := head_margin_light
  obtain ⟨K2, j2, hK2, hj2, hheavy⟩ := head_margin_heavy
  obtain ⟨C, hC, hclose⟩ := head_closeness
  set Ka := K1 + K2 with hKa
  have hKa0 : 0 < Ka := by positivity
  refine ⟨Ka + Real.sqrt (2*C*Ka) + 1, min (min j1 j2) (min 1 (1/(C*Ka))), by positivity,
    by positivity, ?_⟩
  intro ι _ _ q ε n j i₀ x hq hε hL h8 h1 hn hnα hx hobj hj0 hjle
  have hjj1 : j ≤ j1 := le_trans hjle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hjj2 : j ≤ j2 := le_trans hjle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hj1' : j ≤ 1 := le_trans hjle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hjC : j ≤ 1/(C*Ka) := le_trans hjle (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨lo, hi, p, hprep⟩ := head_project q ε n j i₀ x hq hn hx hobj
  have hε0 : 0 < ε := hε.1
  have aug : ∃ (lo' hi' p' : ι → ℝ) (A : Finset ι),
      HeadAugmentedFamily q ε n Ka j i₀ lo' hi' p' A := by
    by_cases hlt : ∀ i, i ≠ i₀ → q i < (1 - q i₀)/40000
    · obtain ⟨lo', hi', p', A, h⟩ :=
        hlight ι q ε n j i₀ lo hi p hq hL h8 h1 hn hnα hε0 hprep hj0 hjj1 hlt
      exact ⟨lo', hi', p', A, aug_mono q ε n K1 Ka j i₀ lo' hi' p' A hj0.le (by linarith) h⟩
    · push_neg at hlt
      obtain ⟨lo', hi', p', A, h⟩ :=
        hheavy ι q ε n j i₀ lo hi p hq hL h8 h1 hn hnα hε0 hprep hj0 hjj2 hlt
      exact ⟨lo', hi', p', A, aug_mono q ε n K2 Ka j i₀ lo' hi' p' A hj0.le (by linarith) h⟩
  obtain ⟨lo', hi', p', A, hA⟩ := aug
  have hA' := hA
  obtain ⟨hAsub, hvalid, hloc, hchi, htv, hgap, hvar, hβ, hnV, hmean⟩ := hA'
  set μ : ι → Measure ℝ := fun i => if i = i₀ then Measure.dirac 0
    else twoPointLaw (lo' i) (hi' i) (p' i) with hμ
  have hμT : ∀ i, i ≠ i₀ → μ i = twoPointLaw (lo' i) (hi' i) (p' i) := by
    intro i hi; simp [hμ, hi]
  have hmeanT : ∀ i ∈ Finset.univ.erase i₀, scalarMean (μ i) = tpMean (lo' i) (hi' i) (p' i) := by
    intro i hi
    have hi' := Finset.ne_of_mem_erase hi
    rw [hμT i hi']; exact tp_mean _ _ _ (hvalid i hi').2.2.1 (hvalid i hi').2.2.2
  have hvarT : ∀ i ∈ Finset.univ.erase i₀,
      scalarVariance (μ i) = tpVar (lo' i) (hi' i) (p' i) := by
    intro i hi
    have hi' := Finset.ne_of_mem_erase hi
    rw [hμT i hi']; exact tp_var _ _ _ (hvalid i hi').2.2.1 (hvalid i hi').2.2.2
  refine ⟨μ, by simp [hμ], ?_, ?_⟩
  · intro i hi
    rw [hμT i hi]
    exact tp_nonneg _ _ _ (hvalid i hi).1 (hvalid i hi).2.1 (hvalid i hi).2.2.1 (hvalid i hi).2.2.2
  intro β V r
  have hβe : β = ∑ i ∈ Finset.univ.erase i₀, tpMean (lo' i) (hi' i) (p' i) :=
    Finset.sum_congr rfl hmeanT
  have hVe : V = ∑ i ∈ Finset.univ.erase i₀, tpVar (lo' i) (hi' i) (p' i) :=
    Finset.sum_congr rfl hvarT
  have hre : r = fun i => if i = i₀ then 1 - ∑ k ∈ Finset.univ.erase i₀, tpMean (lo' k) (hi' k) (p' k)
      else tpMean (lo' i) (hi' i) (p' i) := by
    funext i
    by_cases hi : i = i₀
    · simp only [r, if_pos hi, hβe]
    · simp only [r, if_neg hi]
      exact hmeanT i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
  have hs0 : 0 ≤ Real.sqrt j := Real.sqrt_nonneg j
  have hss : Real.sqrt j ≤ Real.sqrt (Real.sqrt j) := by
    have h1' : Real.sqrt j ≤ 1 := by rw [Real.sqrt_le_one]; exact hj1'
    have := Real.sq_sqrt hs0
    nlinarith [Real.sqrt_nonneg (Real.sqrt j), Real.sqrt_le_one.2 h1']
  have hKK : Ka ≤ Ka + Real.sqrt (2*C*Ka) + 1 := by
    have := Real.sqrt_nonneg (2*C*Ka); linarith
  refine ⟨by rw [hβe]; exact hβ, ?_, ?_, ?_, ?_⟩
  · rw [hVe]; exact le_trans hnV (by gcongr)
  · have hgap' : 0 < ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo' i) (hi' i) (p' i) - ε := by
      linarith
    have hch := head_chebyshev q ε i₀ lo' hi' p' (fun i hi => ⟨(hvalid i hi).2.2.1, (hvalid i hi).2.2.2⟩) hgap
    refine le_trans hch ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hcl := hclose ι n i₀ lo' hi' p' A hn hAsub hvalid hloc
    have hfun : (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
        else scalarPoissonMixture n (μ i)) = (fun i => if i = i₀ then poissonMeasure
          (Real.toNNReal (n*(1 - ∑ k ∈ Finset.univ.erase i₀, tpMean (lo' k) (hi' k) (p' k))))
        else scalarPoissonMixture n (twoPointLaw (lo' i) (hi' i) (p' i))) := by
      funext i
      by_cases hi : i = i₀
      · simp only [if_pos hi, hβe]
      · simp only [if_neg hi, hμT i hi]
    rw [hfun, hre]
    refine le_trans hcl ?_
    -- bound the χ² term
    set S := n^2 * ∑ i ∈ A, (tpVar (lo' i) (hi' i) (p' i))^2 / (tpMean (lo' i) (hi' i) (p' i))^2
      with hS
    have hS0 : 0 ≤ S := by
      apply mul_nonneg (by positivity); apply Finset.sum_nonneg; intro i _; positivity
    have hCS : C * S ≤ 1 := by
      calc C * S ≤ C * (Ka * j) := by gcongr
        _ = (C*Ka) * j := by ring
        _ ≤ (C*Ka) * (1/(C*Ka)) := by gcongr
        _ = 1 := by field_simp
    have hexp : Real.exp (C*S) - 1 ≤ 2 * (C * Ka * j) := by
      have := Real.exp_bound' (x := C*S) (by positivity) hCS (n := 1) one_pos
      simp at this
      have : C*S ≤ C*(Ka*j) := by gcongr
      nlinarith
    have hsq : Real.sqrt (Real.exp (C*S) - 1) ≤ Real.sqrt (2*C*Ka) * Real.sqrt j := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hss' : Real.sqrt (2*C*Ka) * Real.sqrt j ≤ Real.sqrt (2*C*Ka) * Real.sqrt (Real.sqrt j) :=
      by gcongr
    have h3 : Ka * Real.sqrt j ≤ Ka * Real.sqrt (Real.sqrt j) := by gcongr
    have h4 : (Ka + Real.sqrt (2*C*Ka) + 1) * Real.sqrt (Real.sqrt j) = Ka * Real.sqrt (Real.sqrt j)
      + Real.sqrt (2*C*Ka) * Real.sqrt (Real.sqrt j) + Real.sqrt (Real.sqrt j) := by ring
    have h5 := Real.sqrt_nonneg (Real.sqrt j)
    linarith
  · rw [hre]; exact le_trans hmean (by gcongr)
