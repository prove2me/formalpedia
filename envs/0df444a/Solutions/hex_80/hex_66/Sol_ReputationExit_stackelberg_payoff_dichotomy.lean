-- Prove2me | solution 1 for ReputationExit.stackelberg_payoff_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:25:27.781878+00:00
-- url     : https://prove2.me/submissions/6bf71313-ce5f-4622-b559-463de87e37d7

import Theorems.hex_5f.hex_c5.Thm_ReputationExit_footnote_22_limit_value_increasing
import Theorems.hex_3b.hex_d0.Thm_ReputationExit_nash_survival_upper
import Theorems.hex_c6.hex_62.Thm_ReputationExit_nash_survival_risk_dominant
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_fb.hex_32.Thm_ReputationExit_dominance_regions
import Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous
import Theorems.hex_7f.hex_37.Thm_ReputationExit_gain_cutoff_monotone
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_23.hex_ea.Thm_ReputationExit_cutoff_survival_threshold
import Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Theorems.hex_16.hex_0c.Thm_ReputationExit_proposition_5_normal_normal
import Theorems.hex_28.hex_33.Thm_ReputationExit_assumption_3_normal_normal
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
import Theorems.hex_fa.hex_c4.Thm_ReputationExit_cstarZero_nonempty

set_option autoImplicit false



namespace ReputationExit.FN22CAux

open ReputationExit MeasureTheory Set Filter Topology

theorem gainMixed_pure' (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- The Nash set at a pure cost depends only on the cost, not on the ambient action set. -/
theorem nash_transfer (G : RegimeGame) (ς : ℝ) {C C' : Set ℝ} (c : C) (c' : C')
    (h : (c : ℝ) = c') : G.nash ς (PMF.pure c) = G.nash ς (PMF.pure c') := by
  ext π
  simp only [RegimeGame.nash, Set.mem_ofPred_eq, gainMixed_pure', h]

theorem tail_lt_one (p : ℝ → ℝ) (hpc : Continuous p) (hppos : ∀ x, 0 < p x)
    (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) : ∫ θ in Ici t, p θ < 1 := by
  have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := t - 1) (b := t)
    hpi.integrableOn hpi.integrableOn
  have hpos : 0 < ∫ x in (t - 1)..t, p x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
      (fun x _ => hppos x) (by linarith)
  have hle : ∫ θ in Ici (t - 1), p θ ≤ ∫ θ, p θ :=
    setIntegral_le_integral hpi (Eventually.of_forall fun x => (hppos x).le)
  linarith

theorem tail_eq (p : ℝ → ℝ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) :
    1 - ∫ θ in Iic t, p θ = ∫ θ in Ici t, p θ := by
  have h := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := p) (b := t)
    hpi.integrableOn hpi.integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  linarith

theorem tail_cont (p : ℝ → ℝ) (hpc : Continuous p) (hpi : Integrable p) :
    Continuous (fun t => ∫ θ in Ici t, p θ) := by
  have e : (fun t => ∫ θ in Ici t, p θ) =
      fun t => (∫ θ in Ici (0 : ℝ), p θ) - ∫ x in (0 : ℝ)..t, p x := by
    funext t
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := (0 : ℝ))
      (b := t) hpi.integrableOn hpi.integrableOn
    linarith
  rw [e]
  refine continuous_const.sub ?_
  exact continuous_iff_continuousAt.2 fun t => (hpc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem gmono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : a / (1 - a) ≤ b / (1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    (∀ c ∈ G.cstarZero, c ≠ 0) ∧ ∃ r > 0, ∀ c ∈ G.cstarZero, r ≤ c := by
  obtain ⟨_, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hF
  have hFlt : ∀ t, F t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous F := tail_cont G.p hpc hpi
  obtain ⟨-, ε, hε, hW⟩ := ReputationExit.footnote_22_limit_value_increasing G.p G.kappa hpc hpi
    (hppos 1) (hFlt 1) hκ0 hκ'
  set W0 : ℝ := F 1 / (1 - F 1) with hW0
  have hW0nn : 0 ≤ W0 := div_nonneg (hF0 1) (by linarith [hFlt 1])
  set c0 : ℝ := min (ε / 2) (G.cmax / 2) with hc0
  have hc0pos : 0 < c0 := lt_min (by linarith) (by linarith [G.cmax_pos])
  have hc0ε : c0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc0cmax : c0 ≤ G.cmax := le_trans (min_le_right _ _) (by linarith [G.cmax_pos])
  set θ0 : ℝ := 1 / (1 + c0) with hθ0
  set k0 : ℝ := G.kappa c0 with hk0
  set W1 : ℝ := F θ0 * (1 - k0) / (1 - F θ0) with hW1
  have hW01 : W0 < W1 := by
    have h := hW c0 ⟨hc0pos, hc0ε⟩
    have e1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    simp only [e1, hκ0, sub_zero, mul_one] at h
    exact h
  have hk01 : k0 < 1 := by
    by_contra hcon
    push Not at hcon
    have : W1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hF0 θ0) (by linarith)) (by linarith [hFlt θ0])
    linarith
  set d : ℝ := W1 - W0 with hd
  have hdpos : 0 < d := by linarith
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => F (θ0 + η) * (1 - k0) / (1 - F (θ0 + η)) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => F (θ0 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact (h1.mul continuousAt_const).div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ0])
  have hφ0 : φ 0 = W1 := by simp only [hφ, add_zero, hW1]
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), W0 + d / 2 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), W0 + d / 2 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter r
  set ψ : ℝ → ℝ := fun r => F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun r : ℝ => 1 / (1 + r) - r) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sub
        continuousAt_id
    have h1 : ContinuousAt (fun r : ℝ => F (1 / (1 + r) - r)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
      simp only [e]; linarith [hFlt 1])
  have hψ0 : ψ 0 = W0 := by
    have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
    simp only [hψ, e, hW0]
  have hκcont : ContinuousAt G.kappa 0 := hκ'.continuousAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax) ∧ 0 < r := by
    have a1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r < W0 + d / 2 :=
      hψc.eventually (gt_mem_nhds (by rw [hψ0]; linarith))
    have a2 : ∀ᶠ r in 𝓝 (0 : ℝ), G.kappa r < 1 :=
      hκcont.eventually (gt_mem_nhds (by rw [hκ0]; norm_num))
    have a3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < G.cmax := gt_mem_nhds G.cmax_pos
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax :=
      nhdsWithin_le_nhds (a1.and (a2.and a3))
    exact b.and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrψ, hrκ, hrcmax⟩, hrpos⟩ := hevr.exists
  have hrpos' : (0 : ℝ) < r := hrpos
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos one_pos
  obtain ⟨ς4, hς4, HUr⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hrpos' hrpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- key claim: small-noise commitment actions stay above r
  have claim : ∀ ς ∈ Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, r < c := by
    intro ς hς c hc
    have hςpos : 0 < ς := hς.1
    have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 hς0_1⟩
    obtain ⟨cc, hcc, rfl⟩ := hc
    by_contra hcon
    push Not at hcon
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    let c0' : (G.fullEnv ς).C := ⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩
    have hstack := hcc c0'
    -- lower bound at c0
    have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
      obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
        (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
      refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
      rintro _ ⟨π', hπ', rfl⟩
      have hL := HL ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_2⟩ hA c0' rfl π' hπ'
      rw [tail_eq G.p hpi hp1] at hL
      have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c0, rfl⟩ : ({c0} : Set ℝ))) := by
        rw [← nash_transfer G ς c0' (⟨c0, rfl⟩ : ({c0} : Set ℝ)) rfl]; exact hπ'
      have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_3⟩ hA
        (singleton_subset_iff.2 ⟨hc0pos.le, le_rfl⟩) _ π' hπ'1
      have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
      show F (θ0 + η1) * (1 - k0) / (1 - F (θ0 + η1)) ≤
        G.survivalProb ς π'.1 * (1 - G.kappa c0) / (1 - 1 * G.survivalProb ς π'.1)
      rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ 1 - k0 := by linarith
      nlinarith [mul_nonneg this (sub_nonneg.2 hL)]
    -- upper bound at cc
    have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ ψ r := by
      have hcc0 : 0 ≤ (cc : ℝ) := hmem.1
      have hκcc0 : 0 ≤ G.kappa cc := by
        rw [← hκ0]
        exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hmem hcc0
      have hκcc1 : G.kappa cc < 1 :=
        lt_of_le_of_lt (hκm.monotoneOn hmem ⟨hrpos'.le, hrcmax.le⟩ hcon) hrκ
      have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
          0 ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧ (G.fullEnv ς).repeatedValue 1 π cc ≤ ψ r := by
        intro π hπ
        have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
          rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
        have hU := HUr ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_4⟩ hA
          (singleton_subset_iff.2 ⟨hcc0, hcon⟩) _ π hπ1
        have hS0 := hsurv0 ς π
        have hFr := hFlt (1 / (1 + r) - r)
        have hS1 : G.survivalProb ς π.1 < 1 := lt_of_le_of_lt hU hFr
        show 0 ≤ G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ∧
          G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ≤
            F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r))
        rw [one_mul]
        refine ⟨div_nonneg (mul_nonneg hS0 (by linarith)) (by linarith), ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hS0 (sub_nonneg.2 hU), mul_nonneg hS0 hκcc0,
          mul_nonneg (mul_nonneg hS0 hκcc0) (sub_nonneg.2 hFr.le)]
      obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
        (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
      have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) '' (G.fullEnv ς).resp (PMF.pure cc)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨π', hπ', rfl⟩
        exact (bound π' hπ').1
      exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
    linarith
  have hev : ∀ (ςn cn : ℕ → ℝ), Tendsto ςn atTop (𝓝[>] 0) →
      (∀ k, cn k ∈ G.commitmentSet (ςn k)) → ∀ᶠ k in atTop, r < cn k := by
    intro ςn cn hςn hcn
    have h1 : ∀ᶠ k in atTop, ςn k ∈ Ioo 0 ς0 := hςn.eventually (Ioo_mem_nhdsGT hς0pos)
    exact h1.mono fun k hk => claim _ hk _ (hcn k)
  have hge : ∀ c ∈ G.cstarZero, r ≤ c := by
    rintro c ⟨ςn, cn, hςn, hcn, hlim⟩
    exact ge_of_tendsto hlim ((hev ςn cn hςn hcn).mono fun k hk => hk.le)
  refine ⟨fun c hc h0 => ?_, r, hrpos', hge⟩
  have := hge c hc
  rw [h0] at this
  linarith

end ReputationExit.FN22CAux



namespace ReputationExit.CZMAux

open ReputationExit ReputationExit.FN22CAux MeasureTheory Set Filter Topology

/-- Tail probability `F(t) = P(θ ≥ t)`. -/
noncomputable def Fc (G : RegimeGame) (t : ℝ) : ℝ := ∫ θ in Ici t, G.p θ

/-- Limit value `W(c) = S(c)(1-κ(c))/(1-S(c))`, `S(c) = F(1/(1+c))`. -/
noncomputable def Wv (G : RegimeGame) (c : ℝ) : ℝ :=
  Fc G (1 / (1 + c)) * (1 - G.kappa c) / (1 - Fc G (1 / (1 + c)))

theorem val_bounds {S U k : ℝ} (hS0 : 0 ≤ S) (hSU : S ≤ U) (hU1 : U < 1) :
    min 0 (1 - k) * (U / (1 - U)) ≤ S * (1 - k) / (1 - 1 * S) ∧
      S * (1 - k) / (1 - 1 * S) ≤ max 0 (1 - k) * (U / (1 - U)) := by
  have e : S * (1 - k) / (1 - 1 * S) = (1 - k) * (S / (1 - S)) := by rw [one_mul]; ring
  have hs0 : 0 ≤ S / (1 - S) := div_nonneg hS0 (by linarith)
  have hsU : S / (1 - S) ≤ U / (1 - U) := gmono hSU hU1
  rw [e]
  rcases le_total 0 (1 - k) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rw [zero_mul]; exact mul_nonneg h hs0
    · exact mul_le_mul_of_nonneg_left hsU h
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · nlinarith
    · rw [zero_mul]; nlinarith

theorem max_lip (a b : ℝ) : max 0 a ≤ max 0 b + |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;>
    first
    | (have := le_abs_self (a - b); linarith)
    | (have := abs_nonneg (a - b); linarith)

theorem main_pos (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) (c : ℝ) (hc : c ∈ G.cstarZero)
    (c' : ℝ) (hc'0 : 0 < c') (hc'm : c' ≤ G.cmax) (hκc' : G.kappa c' < 1) :
    Wv G c' ≤ max 0 (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) := by
  obtain ⟨hκc, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  obtain ⟨ςn, cn, hςn, hcn, hlim⟩ := hc
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  have hcnI : ∀ k, cn k ∈ Icc 0 G.cmax := by
    intro k
    obtain ⟨cc, _, hcc⟩ := hcn k
    rw [← hcc]; exact cc.2
  have hcI : c ∈ Icc 0 G.cmax := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hcnI)
  set M := max 0 (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) with hM
  by_contra hcon
  push Not at hcon
  set d := Wv G c' - M with hd
  have hdpos : 0 < d := by linarith
  set θ1 : ℝ := 1 / (1 + c') with hθ1
  set k1 : ℝ := G.kappa c' with hk1
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => (1 - k1) * (Fc G (θ1 + η) / (1 - Fc G (θ1 + η))) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => Fc G (θ1 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact continuousAt_const.mul (h1.div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ1]))
  have hφ0 : φ 0 = Wv G c' := by
    simp only [hφ, add_zero, Wv, hθ1, hk1]
    ring
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), Wv G c' - d / 3 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), Wv G c' - d / 3 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter δ
  set ψ : ℝ → ℝ := fun δ => Fc G (1 / (1 + (c + δ)) - δ) / (1 - Fc G (1 / (1 + (c + δ)) - δ))
    with hψ
  have hψnn : ∀ δ, 0 ≤ ψ δ := fun δ => div_nonneg (hF0 _) (by linarith [hFlt (1 / (1 + (c + δ)) - δ)])
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun δ : ℝ => 1 / (1 + (c + δ)) - δ) 0 :=
      (continuousAt_const.div (continuousAt_const.add (continuousAt_const.add continuousAt_id))
        (by show (1 : ℝ) + (c + 0) ≠ 0; exact ne_of_gt (by linarith [hcI.1]))).sub continuousAt_id
    have h1 : ContinuousAt (fun δ : ℝ => Fc G (1 / (1 + (c + δ)) - δ)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have := hFlt (1 / (1 + (c + 0)) - 0); linarith)
  have hψ0 : ψ 0 = Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c))) := by
    show Fc G (1 / (1 + (c + 0)) - 0) / (1 - Fc G (1 / (1 + (c + 0)) - 0)) = _
    simp only [add_zero, sub_zero]
  set B : ℝ := ψ 0 + 1 with hB
  have hBpos : 0 < B := by linarith [hψnn 0]
  set ε' : ℝ := d / (3 * B) with hε'
  have hε'pos : 0 < ε' := div_pos hdpos (by linarith)
  have hε'B : ε' * B = d / 3 := by rw [hε']; field_simp
  have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (ψ δ < B ∧ max 0 (1 - G.kappa c) * ψ δ < M + d / 3) ∧
      0 < δ := by
    have a1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ψ δ < B := hψc.eventually (gt_mem_nhds (by rw [hB]; linarith))
    have a2 : ∀ᶠ δ in 𝓝 (0 : ℝ), max 0 (1 - G.kappa c) * ψ δ < M + d / 3 :=
      (continuousAt_const.mul hψc).eventually (gt_mem_nhds (by
        show max 0 (1 - G.kappa c) * ψ 0 < M + d / 3
        rw [hψ0]; linarith))
    have b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ψ δ < B ∧ max 0 (1 - G.kappa c) * ψ δ < M + d / 3 :=
      nhdsWithin_le_nhds (a1.and a2)
    exact b.and self_mem_nhdsWithin
  obtain ⟨δ, ⟨hδB, hδM⟩, hδpos⟩ := hevδ.exists
  have hδpos' : (0 : ℝ) < δ := hδpos
  have hcs : 0 < c + δ := by linarith [hcI.1]
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb
    hpb hqi hq1 hpi hc'0 hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc'0 one_pos
  obtain ⟨ς4, hς4, HUd⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hcs hδpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- eventually in n
  have hκt : Tendsto (fun k => G.kappa (cn k)) atTop (𝓝 (G.kappa c)) :=
    (hκc.continuousWithinAt hcI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hcnI⟩)
  have e1 : ∀ᶠ k in atTop, ςn k ∈ Ioo 0 ς0 := hςn.eventually (Ioo_mem_nhdsGT hς0pos)
  have e2 : ∀ᶠ k in atTop, cn k < c + δ := hlim.eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ k in atTop, |G.kappa (cn k) - G.kappa c| < ε' := by
    have := hκt.eventually (Metric.ball_mem_nhds _ hε'pos)
    exact this.mono fun k hk => by simpa [Real.dist_eq] using hk
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and e3).exists
  set ς := ςn n with hςdef
  have hςpos : 0 < ς := hn1.1
  have hA : G.Assumption3 ς := hA3 ς ⟨hn1.1, lt_of_lt_of_le hn1.2 hς0_1⟩
  obtain ⟨cc, hcc, hccv⟩ := hcn n
  have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
  let c0' : (G.fullEnv ς).C := ⟨c', ⟨hc'0.le, hc'm⟩⟩
  have hstack := hcc c0'
  -- lower bound at c'
  have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
    refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have hL := HL ς ⟨hςpos, lt_of_lt_of_le hn1.2 hς0_2⟩ hA c0' rfl π' hπ'
    rw [tail_eq G.p hpi hp1] at hL
    have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c', rfl⟩ : ({c'} : Set ℝ))) := by
      rw [← nash_transfer G ς c0' (⟨c', rfl⟩ : ({c'} : Set ℝ)) rfl]; exact hπ'
    have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hn1.2 hς0_3⟩ hA
      (singleton_subset_iff.2 ⟨hc'0.le, le_rfl⟩) _ π' hπ'1
    have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
    show (1 - k1) * (Fc G (θ1 + η1) / (1 - Fc G (θ1 + η1))) ≤
      G.survivalProb ς π'.1 * (1 - G.kappa c') / (1 - 1 * G.survivalProb ς π'.1)
    have hle : Fc G (θ1 + η1) ≤ G.survivalProb ς π'.1 := hL
    have hg := gmono hle hS1
    have e : G.survivalProb ς π'.1 * (1 - G.kappa c') / (1 - 1 * G.survivalProb ς π'.1) =
        (1 - k1) * (G.survivalProb ς π'.1 / (1 - G.survivalProb ς π'.1)) := by
      rw [one_mul, hk1]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg (by linarith)
  -- upper bound at cc
  set U : ℝ := Fc G (1 / (1 + (c + δ)) - δ) with hU
  have hU1 : U < 1 := hFlt _
  have hψU : ψ δ = U / (1 - U) := rfl
  have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ max 0 (1 - G.kappa cc) * ψ δ := by
    have hccle : (cc : ℝ) ≤ c + δ := by rw [hccv]; exact hn2.le
    have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
        min 0 (1 - G.kappa cc) * ψ δ ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧
          (G.fullEnv ς).repeatedValue 1 π cc ≤ max 0 (1 - G.kappa cc) * ψ δ := by
      intro π hπ
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      have hUb := HUd ς ⟨hςpos, lt_of_lt_of_le hn1.2 hς0_4⟩ hA
        (singleton_subset_iff.2 ⟨hmem.1, hccle⟩) _ π hπ1
      rw [hψU]
      exact val_bounds (hsurv0 ς π) hUb hU1
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) ''
        (G.fullEnv ς).resp (PMF.pure cc)) := by
      refine ⟨min 0 (1 - G.kappa cc) * ψ δ, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (bound π' hπ').1
    exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
  have hκn : |G.kappa cc - G.kappa c| < ε' := by rw [hccv]; exact hn3
  have hmx : max 0 (1 - G.kappa cc) ≤ max 0 (1 - G.kappa c) + ε' := by
    have := max_lip (1 - G.kappa cc) (1 - G.kappa c)
    have h2 : |(1 - G.kappa cc) - (1 - G.kappa c)| = |G.kappa cc - G.kappa c| := by
      rw [show (1 - G.kappa cc) - (1 - G.kappa c) = -(G.kappa cc - G.kappa c) by ring, abs_neg]
    linarith
  have hψd0 := hψnn δ
  have hfin : max 0 (1 - G.kappa cc) * ψ δ ≤ max 0 (1 - G.kappa c) * ψ δ + ε' * B := by
    have h1 : max 0 (1 - G.kappa cc) * ψ δ ≤ (max 0 (1 - G.kappa c) + ε') * ψ δ :=
      mul_le_mul_of_nonneg_right hmx hψd0
    have h2 : ε' * ψ δ ≤ ε' * B := mul_le_mul_of_nonneg_left hδB.le hε'pos.le
    nlinarith
  linarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∀ c ∈ G.cstarZero, ∀ c' ∈ Set.Icc 0 G.cmax, Wv G c' ≤ Wv G c := by
  intro c hc c' hc'
  have hκ' := hκ
  obtain ⟨hκc, hκm, hκ0, _⟩ := hκ'
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hFpos : ∀ t, 0 < Fc G t := by
    intro t
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := G.p) (a := t)
      (b := t + 1) hpi.integrableOn hpi.integrableOn
    have hpos : 0 < ∫ x in t..(t + 1), G.p x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
        (fun x _ => hppos x) (by linarith)
    have h0 : 0 ≤ ∫ θ in Ici (t + 1), G.p θ :=
      setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
    show 0 < ∫ θ in Ici t, G.p θ
    linarith
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  -- positive costs with κ < 1
  have hposc : ∀ c'', 0 < c'' → c'' ≤ G.cmax → G.kappa c'' < 1 → Wv G c'' ≤ Wv G c := by
    intro c'' h0 h1 h2
    have h := main_pos G hκ ς1 hς1 hA3 c hc c'' h0 h1 h2
    have hW : 0 < Wv G c'' := by
      unfold Wv
      exact div_pos (mul_pos (hFpos _) (by linarith)) (by linarith [hFlt (1 / (1 + c''))])
    have hg : 0 ≤ Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c))) :=
      div_nonneg (hFpos _).le (by linarith [hFlt (1 / (1 + c))])
    have hmpos : 0 < max 0 (1 - G.kappa c) := by
      by_contra hn
      push Not at hn
      have : max 0 (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hn hg
      linarith
    have h1k : 0 < 1 - G.kappa c := by
      rcases le_total 0 (1 - G.kappa c) with hk | hk
      · rw [max_eq_right hk] at hmpos; exact hmpos
      · rw [max_eq_left hk] at hmpos; exact absurd hmpos (lt_irrefl 0)
    rw [max_eq_right h1k.le] at h
    have e : Wv G c = (1 - G.kappa c) * (Fc G (1 / (1 + c)) / (1 - Fc G (1 / (1 + c)))) := by
      unfold Wv; ring
    rw [e]; exact h
  -- κ → 0 along 0⁺
  have hIcc : Icc 0 G.cmax ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT G.cmax_pos) Ioo_subset_Icc_self
  have hκt : Tendsto G.kappa (𝓝[>] (0 : ℝ)) (𝓝 (G.kappa 0)) :=
    (hκc.continuousWithinAt ⟨le_rfl, G.cmax_pos.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem hIcc)
  have hev : ∀ᶠ c'' in 𝓝[>] (0 : ℝ), c'' ∈ Ioo 0 G.cmax ∧ G.kappa c'' < 1 := by
    have a : ∀ᶠ c'' in 𝓝[>] (0 : ℝ), c'' ∈ Ioo 0 G.cmax := Ioo_mem_nhdsGT G.cmax_pos
    exact a.and (hκt.eventually (gt_mem_nhds (by rw [hκ0]; norm_num)))
  have hevW : ∀ᶠ c'' in 𝓝[>] (0 : ℝ), Wv G c'' ≤ Wv G c :=
    hev.mono fun c'' h => hposc c'' h.1.1 h.1.2.le h.2
  rcases eq_or_lt_of_le hc'.1 with h0 | h0
  · -- c' = 0: limit
    subst h0
    have hA : ContinuousAt (fun x : ℝ => Fc G (1 / (1 + x))) 0 :=
      hFc.continuousAt.comp (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by norm_num))
    have hAt : Tendsto (fun x : ℝ => Fc G (1 / (1 + x))) (𝓝[>] (0 : ℝ))
        (𝓝 (Fc G (1 / (1 + 0)))) := hA.tendsto.mono_left nhdsWithin_le_nhds
    have hWt : Tendsto (Wv G) (𝓝[>] (0 : ℝ)) (𝓝 (Wv G 0)) :=
      (hAt.mul (tendsto_const_nhds.sub hκt)).div (tendsto_const_nhds.sub hAt)
        (by linarith [hFlt (1 / (1 + 0))])
    exact le_of_tendsto hWt hevW
  · by_cases hk : G.kappa c' < 1
    · exact hposc c' h0 hc'.2 hk
    · push Not at hk
      obtain ⟨c'', h''⟩ := (hev.and hevW).exists
      have hW'' : 0 < Wv G c'' := by
        unfold Wv
        exact div_pos (mul_pos (hFpos _) (by linarith [h''.1.2])) (by linarith [hFlt (1 / (1 + c''))])
      have hW' : Wv G c' ≤ 0 := by
        unfold Wv
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hFpos _).le (by linarith))
          (by linarith [hFlt (1 / (1 + c'))])
      linarith [h''.2]

end ReputationExit.CZMAux



namespace ReputationExit.LVLAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux MeasureTheory Set Filter Topology

theorem main (G : RegimeGame) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (c : ℝ) (hc0 : 0 < c) (hcm : c ≤ G.cmax) :
    Tendsto (fun ς => (G.fullEnv ς).lowerResp 1 ⟨c, ⟨hc0.le, hcm⟩⟩) (𝓝[>] 0)
      (𝓝 ((∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ))) := by
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  set θc : ℝ := 1 / (1 + c) with hθc
  set k : ℝ := 1 - G.kappa c with hk
  set Wc : ℝ := Fc G θc * (1 - G.kappa c) / (1 - Fc G θc) with hWc
  have hWk : Wc = k * (Fc G θc / (1 - Fc G θc)) := by rw [hWc, hk]; ring
  change Tendsto _ _ (𝓝 Wc)
  -- the function η ↦ k * h(θc + s η)
  have hcont : ∀ s : ℝ, ContinuousAt (fun η : ℝ => k * (Fc G (θc + s * η) / (1 - Fc G (θc + s * η)))) 0 := by
    intro s
    have h1 : ContinuousAt (fun η : ℝ => Fc G (θc + s * η)) 0 :=
      (hFc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
    exact continuousAt_const.mul (h1.div (continuousAt_const.sub h1) (by
      have := hFlt (θc + s * 0); linarith))
  have hval0 : ∀ s : ℝ, (fun η : ℝ => k * (Fc G (θc + s * η) / (1 - Fc G (θc + s * η)))) 0 = Wc := by
    intro s; simp only [mul_zero, add_zero]; rw [hWk]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ev : ∀ s : ℝ, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      |k * (Fc G (θc + s * η) / (1 - Fc G (θc + s * η))) - Wc| < ε / 2 := by
    intro s
    have := (hcont s).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    rw [hval0 s] at this
    exact nhdsWithin_le_nhds (this.mono fun η hη => by simpa [Real.dist_eq] using hη)
  obtain ⟨η, ⟨hη1, hη2⟩, hηpos⟩ := ((ev 1).and (ev (-1)) |>.and self_mem_nhdsWithin).exists
  have hηpos' : (0 : ℝ) < η := hηpos
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hη1 hη2
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb
    hpb hqi hq1 hpi hc0 hηpos'
  obtain ⟨ς3, hς3, HU⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0 hηpos'
  have hmem : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς ∈ Set.Ioo 0 (min ς1 (min ς2 ς3)) :=
    Ioo_mem_nhdsGT (lt_min hς1 (lt_min hς2 hς3))
  refine hmem.mono fun ς hς => ?_
  have hςpos : 0 < ς := hς.1
  have hςa : ς < ς1 := lt_of_lt_of_le hς.2 (min_le_left _ _)
  have hςb : ς < ς2 := lt_of_lt_of_le hς.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hςc : ς < ς3 := lt_of_lt_of_le hς.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hA : G.Assumption3 ς := hA3 ς ⟨hςpos, hςa⟩
  let c0 : (G.fullEnv ς).C := ⟨c, ⟨hc0.le, hcm⟩⟩
  have bound : ∀ π ∈ G.nash ς (PMF.pure c0),
      |(G.fullEnv ς).repeatedValue 1 π c0 - Wc| < ε / 2 := by
    intro π hπ
    have hL := HL ς ⟨hςpos, hςb⟩ hA c0 rfl π hπ
    rw [tail_eq G.p hpi hp1] at hL
    have hπ1 : π ∈ G.nash ς (PMF.pure (⟨c, rfl⟩ : ({c} : Set ℝ))) := by
      rw [← nash_transfer G ς c0 (⟨c, rfl⟩ : ({c} : Set ℝ)) rfl]; exact hπ
    have hUb := HU ς ⟨hςpos, hςc⟩ hA (singleton_subset_iff.2 ⟨hc0.le, le_rfl⟩) _ π hπ1
    set s := G.survivalProb ς π.1 with hs
    have hs1 : s < 1 := lt_of_le_of_lt hUb (hFlt _)
    have hlo : Fc G (θc + η) ≤ s := hL
    have hhi : s ≤ Fc G (θc - η) := hUb
    have ga := gmono hlo hs1
    have gb := gmono hhi (hFlt _)
    have e : (G.fullEnv ς).repeatedValue 1 π c0 = k * (s / (1 - s)) := by
      show s * (1 - G.kappa c) / (1 - 1 * s) = k * (s / (1 - s))
      rw [one_mul, hk]; ring
    rw [e]
    set a := Fc G (θc + η) / (1 - Fc G (θc + η))
    set b := Fc G (θc - η) / (1 - Fc G (θc - η))
    set m := s / (1 - s)
    rcases le_total 0 k with hk0 | hk0
    · have h1 : k * a ≤ k * m := mul_le_mul_of_nonneg_left ga hk0
      have h2 : k * m ≤ k * b := mul_le_mul_of_nonneg_left gb hk0
      rw [abs_lt] at hη1 hη2 ⊢
      constructor <;> linarith [hη1.1, hη1.2, hη2.1, hη2.2]
    · have h1 : k * m ≤ k * a := mul_le_mul_of_nonpos_left ga hk0
      have h2 : k * b ≤ k * m := mul_le_mul_of_nonpos_left gb hk0
      rw [abs_lt] at hη1 hη2 ⊢
      constructor <;> linarith [hη1.1, hη1.2, hη2.1, hη2.2]
  obtain ⟨π0, hπ0⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
    (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0)
  have hlow : Wc - ε / 2 ≤ (G.fullEnv ς).lowerResp 1 c0 := by
    refine le_csInf ⟨_, π0, hπ0, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have := bound π' hπ'
    rw [abs_lt] at this; linarith
  have hupp : (G.fullEnv ς).lowerResp 1 c0 ≤ Wc + ε / 2 := by
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π c0) ''
        (G.fullEnv ς).resp (PMF.pure c0)) := by
      refine ⟨Wc - ε / 2, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      have := bound π' hπ'
      rw [abs_lt] at this; linarith
    have := bound π0 hπ0
    rw [abs_lt] at this
    exact le_trans (csInf_le hbdd ⟨π0, hπ0, rfl⟩) (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ReputationExit.LVLAux



namespace ReputationExit.SPLAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux MeasureTheory Set Filter Topology

/-- Upper bound on the lower response value from an upper bound on survival. -/
theorem resp_le (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA : G.Assumption3 ς)
    (cc : (G.fullEnv ς).C) (U : ℝ) (hU1 : U < 1)
    (hU : ∀ π ∈ G.nash ς (PMF.pure cc), G.survivalProb ς π.1 ≤ U) :
    (G.fullEnv ς).lowerResp 1 cc ≤ max 0 (1 - G.kappa cc) * (U / (1 - U)) := by
  have hppos : ∀ x, 0 < G.p x := hA.2.2.2.1
  have hsurv0 : ∀ (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun π =>
    integral_nonneg (fun θ => (hppos θ).le)
  have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
      min 0 (1 - G.kappa cc) * (U / (1 - U)) ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧
        (G.fullEnv ς).repeatedValue 1 π cc ≤ max 0 (1 - G.kappa cc) * (U / (1 - U)) := by
    intro π hπ
    exact val_bounds (hsurv0 π) (hU π hπ) hU1
  obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hς hA
    (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
  have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) ''
      (G.fullEnv ς).resp (PMF.pure cc)) := by
    refine ⟨min 0 (1 - G.kappa cc) * (U / (1 - U)), ?_⟩
    rintro _ ⟨π', hπ', rfl⟩
    exact (bound π' hπ').1
  exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2

theorem main (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∃ chat ∈ Set.Icc 0 G.cmax,
      (∀ c ∈ Set.Icc 0 G.cmax, Wv G c ≤ Wv G chat) ∧
      Tendsto (fun ς => (G.fullEnv ς).lowerStackelberg 1) (𝓝[>] 0) (𝓝 (Wv G chat)) := by
  have hκ' := hκ
  obtain ⟨hκc, hκm, hκ0, -⟩ := hκ'
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous (Fc G) := tail_cont G.p hpc hpi
  have hcmax := G.cmax_pos
  have hκnn : ∀ c ∈ Icc 0 G.cmax, 0 ≤ G.kappa c := by
    intro c hc
    have := hκm.monotoneOn ⟨le_rfl, hcmax.le⟩ hc hc.1
    rw [hκ0] at this; exact this
  have hθcont : ContinuousOn (fun c : ℝ => 1 / (1 + c)) (Icc 0 G.cmax) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun c hc => ne_of_gt (by linarith [hc.1]))
  have hWc : ContinuousOn (Wv G) (Icc 0 G.cmax) := by
    have h1 : ContinuousOn (fun c => Fc G (1 / (1 + c))) (Icc 0 G.cmax) :=
      hFc.comp_continuousOn hθcont
    show ContinuousOn (fun c => Fc G (1 / (1 + c)) * (1 - G.kappa c) / (1 - Fc G (1 / (1 + c))))
      (Icc 0 G.cmax)
    exact (h1.mul (continuousOn_const.sub hκc)).div (continuousOn_const.sub h1)
      (fun c _ => by have := hFlt (1 / (1 + c)); linarith)
  obtain ⟨chat, hchat, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hcmax.le) hWc
  have hmax' : ∀ c ∈ Icc 0 G.cmax, Wv G c ≤ Wv G chat := fun c hc => hmax hc
  refine ⟨chat, hchat, hmax', ?_⟩
  have hW0 : 0 ≤ Wv G 0 := by
    unfold Wv; rw [hκ0]
    exact div_nonneg (mul_nonneg (hF0 _) (by norm_num)) (by linarith [hFlt (1 / (1 + 0))])
  have hWmax0 : 0 ≤ Wv G chat := le_trans hW0 (hmax' 0 ⟨le_rfl, hcmax.le⟩)
  -- uniform upper bound, hence bounded ranges
  obtain ⟨ςB, hςB, HB⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hcmax one_pos
  set UB := Fc G (1 / (1 + G.cmax) - 1) with hUBdef
  have hbdd : ∀ ς ∈ Ioo 0 (min ς1 ςB), BddAbove (Set.range ((G.fullEnv ς).lowerResp 1)) := by
    intro ς hς
    have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
    refine ⟨UB / (1 - UB), ?_⟩
    rintro _ ⟨cc, rfl⟩
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    have h := resp_le G hς.1 hA cc UB (hFlt _) (fun π hπ => by
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      exact HB ς ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_right _ _)⟩ hA
        (singleton_subset_iff.2 hmem) _ π hπ1)
    have hm : max 0 (1 - G.kappa cc) ≤ 1 := max_le zero_le_one (by linarith [hκnn cc hmem])
    have hUBnn : 0 ≤ UB / (1 - UB) := div_nonneg (hF0 _) (by linarith [hFlt (1 / (1 + G.cmax) - 1)])
    calc _ ≤ _ := h
      _ ≤ 1 * (UB / (1 - UB)) := mul_le_mul_of_nonneg_right hm hUBnn
      _ = _ := one_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- lower bound
  obtain ⟨c', hc'0, hc'm, hc'W⟩ : ∃ c', 0 < c' ∧ c' ≤ G.cmax ∧ Wv G chat - ε / 2 < Wv G c' := by
    rcases eq_or_lt_of_le hchat.1 with h0 | h0
    · subst h0
      have hcw : ContinuousWithinAt (Wv G) (Ioi 0) 0 :=
        (hWc 0 ⟨le_rfl, hcmax.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hcmax) (fun x hx => ⟨hx.1.le, hx.2.le⟩))
      have e1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), Wv G 0 - ε / 2 < Wv G x :=
        hcw.eventually (lt_mem_nhds (by linarith))
      obtain ⟨x, hx1, hx2⟩ := (e1.and (Ioo_mem_nhdsGT hcmax)).exists
      exact ⟨x, hx2.1, hx2.2.le, hx1⟩
    · exact ⟨chat, h0, hchat.2, by linarith⟩
  have hL := ReputationExit.LVLAux.main G ς1 hς1 hA3 c' hc'0 hc'm
  have hlt : Wv G c' - ε / 2 < Wv G c' := by linarith
  have eL : ∀ᶠ ς in 𝓝[>] (0 : ℝ),
      Wv G c' - ε / 2 < (G.fullEnv ς).lowerResp 1 ⟨c', ⟨hc'0.le, hc'm⟩⟩ :=
    hL.eventually (lt_mem_nhds hlt)
  -- upper bound
  have hup : ∃ ς0 > 0, ∀ ς ∈ Ioo 0 ς0,
      (G.fullEnv ς).lowerStackelberg 1 ≤ Wv G chat + ε / 2 := by
    by_contra hcon
    push Not at hcon
    have hn : ∀ n : ℕ, ∃ ς ∈ Ioo (0 : ℝ) (min (min ς1 ςB) (1 / ((n : ℝ) + 1))),
        Wv G chat + ε / 2 < (G.fullEnv ς).lowerStackelberg 1 := fun n =>
      hcon _ (lt_min (lt_min hς1 hςB) (by positivity))
    choose ςn hςn hVn using hn
    have hcn : ∀ n, ∃ cc : (G.fullEnv (ςn n)).C,
        Wv G chat + ε / 2 < (G.fullEnv (ςn n)).lowerResp 1 cc := by
      intro n
      have hne : (Set.range ((G.fullEnv (ςn n)).lowerResp 1)).Nonempty :=
        ⟨_, (G.fullEnv (ςn n)).zero, rfl⟩
      obtain ⟨_, ⟨cc, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne (hVn n)
      exact ⟨cc, h⟩
    choose cn hcnV using hcn
    set cr : ℕ → ℝ := fun n => (cn n : ℝ) with hcr
    have hcnI : ∀ n, cr n ∈ Icc 0 G.cmax := fun n => (cn n).2
    obtain ⟨cb, hcb, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hcnI
    have hT : max 0 (1 - G.kappa cb) * (Fc G (1 / (1 + cb)) / (1 - Fc G (1 / (1 + cb))))
        ≤ Wv G chat := by
      rcases le_total 0 (1 - G.kappa cb) with h | h
      · rw [max_eq_right h]
        have : Wv G cb = (1 - G.kappa cb) * (Fc G (1 / (1 + cb)) / (1 - Fc G (1 / (1 + cb)))) := by
          unfold Wv; ring
        rw [← this]; exact hmax' cb hcb
      · rw [max_eq_left h, zero_mul]; exact hWmax0
    set ψ : ℝ → ℝ := fun δ => Fc G (1 / (1 + (cb + δ)) - δ) / (1 - Fc G (1 / (1 + (cb + δ)) - δ))
      with hψ
    have hψnn : ∀ δ, 0 ≤ ψ δ := fun δ =>
      div_nonneg (hF0 _) (by linarith [hFlt (1 / (1 + (cb + δ)) - δ)])
    have hψc : ContinuousAt ψ 0 := by
      have h0 : ContinuousAt (fun δ : ℝ => 1 / (1 + (cb + δ)) - δ) 0 :=
        (continuousAt_const.div (continuousAt_const.add (continuousAt_const.add continuousAt_id))
          (by show (1 : ℝ) + (cb + 0) ≠ 0; exact ne_of_gt (by linarith [hcb.1]))).sub
          continuousAt_id
      have h1 : ContinuousAt (fun δ : ℝ => Fc G (1 / (1 + (cb + δ)) - δ)) 0 :=
        hFc.continuousAt.comp h0
      exact h1.div (continuousAt_const.sub h1) (by
        have := hFlt (1 / (1 + (cb + 0)) - 0); linarith)
    have hψ0 : ψ 0 = Fc G (1 / (1 + cb)) / (1 - Fc G (1 / (1 + cb))) := by
      show Fc G (1 / (1 + (cb + 0)) - 0) / (1 - Fc G (1 / (1 + (cb + 0)) - 0)) = _
      simp only [add_zero, sub_zero]
    set B : ℝ := ψ 0 + 1 with hB
    have hBpos : 0 < B := by linarith [hψnn 0]
    set ε' : ℝ := ε / (6 * B) with hε'
    have hε'pos : 0 < ε' := div_pos hε (by linarith)
    have hε'B : ε' * B = ε / 6 := by rw [hε']; field_simp
    set M0 : ℝ := max 0 (1 - G.kappa cb) with hM0
    have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (ψ δ < B ∧ M0 * ψ δ < M0 * ψ 0 + ε / 6) ∧ 0 < δ := by
      have a1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ψ δ < B := hψc.eventually (gt_mem_nhds (by rw [hB]; linarith))
      have a2 : ∀ᶠ δ in 𝓝 (0 : ℝ), M0 * ψ δ < M0 * ψ 0 + ε / 6 :=
        (continuousAt_const.mul hψc).eventually (gt_mem_nhds (by show M0 * ψ 0 < M0 * ψ 0 + ε / 6; linarith))
      have b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ψ δ < B ∧ M0 * ψ δ < M0 * ψ 0 + ε / 6 :=
        nhdsWithin_le_nhds (a1.and a2)
      exact b.and self_mem_nhdsWithin
    obtain ⟨δ, ⟨hδB, hδM⟩, hδpos⟩ := hevδ.exists
    have hδpos' : (0 : ℝ) < δ := hδpos
    have hcs : 0 < cb + δ := by linarith [hcb.1]
    obtain ⟨ς4, hς4, HUd⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
      hqi hq1 hpi hcs hδpos'
    have hς0 : Tendsto ςn atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hςn n).1.le)
        (fun n => le_trans (hςn n).2.le (min_le_right _ _)) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hκt : Tendsto (fun k => G.kappa ((cr ∘ φ) k)) atTop (𝓝 (G.kappa cb)) :=
      (hκc.continuousWithinAt hcb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hcnI (φ k)⟩)
    have e1 : ∀ᶠ k in atTop, ςn (φ k) < ς4 :=
      (hς0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hς4)
    have e2 : ∀ᶠ k in atTop, (cr ∘ φ) k < cb + δ :=
      hlim.eventually (gt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop, |G.kappa ((cr ∘ φ) k) - G.kappa cb| < ε' := by
      have := hκt.eventually (Metric.ball_mem_nhds _ hε'pos)
      exact this.mono fun k hk => by simpa [Real.dist_eq] using hk
    obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((e1.and e2).and e3).exists
    set m := φ n with hm
    set ς := ςn m with hςdef
    have hςpos : 0 < ς := (hςn m).1
    have hςlt : ς < min ς1 ςB := lt_of_lt_of_le (hςn m).2 (min_le_left _ _)
    have hA : G.Assumption3 ς := hA3 ς ⟨hςpos, lt_of_lt_of_le hςlt (min_le_left _ _)⟩
    set cc := cn m with hccdef
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    have hccle : (cc : ℝ) ≤ cb + δ := hn2.le
    set U : ℝ := Fc G (1 / (1 + (cb + δ)) - δ) with hU
    have hψU : ψ δ = U / (1 - U) := rfl
    have hupp := resp_le G hςpos hA cc U (hFlt _) (fun π hπ => by
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      exact HUd ς ⟨hςpos, hn1⟩ hA (singleton_subset_iff.2 ⟨hmem.1, hccle⟩) _ π hπ1)
    rw [← hψU] at hupp
    have hmx : max 0 (1 - G.kappa cc) ≤ M0 + ε' := by
      have := max_lip (1 - G.kappa cc) (1 - G.kappa cb)
      have h2 : |(1 - G.kappa cc) - (1 - G.kappa cb)| = |G.kappa cc - G.kappa cb| := by
        rw [show (1 - G.kappa cc) - (1 - G.kappa cb) = -(G.kappa cc - G.kappa cb) by ring, abs_neg]
      have h3 : |G.kappa cc - G.kappa cb| < ε' := hn3
      linarith
    have hfin : max 0 (1 - G.kappa cc) * ψ δ ≤ M0 * ψ δ + ε' * B := by
      have h1 : max 0 (1 - G.kappa cc) * ψ δ ≤ (M0 + ε') * ψ δ :=
        mul_le_mul_of_nonneg_right hmx (hψnn δ)
      have h2 : ε' * ψ δ ≤ ε' * B := mul_le_mul_of_nonneg_left hδB.le hε'pos.le
      nlinarith
    have hV := hcnV m
    rw [hψ0] at hδM
    linarith
  obtain ⟨ς0, hς0, hU⟩ := hup
  have e2 : ∀ᶠ ς in 𝓝[>] (0 : ℝ), ς ∈ Ioo 0 (min ς0 (min ς1 ςB)) :=
    Ioo_mem_nhdsGT (lt_min hς0 (lt_min hς1 hςB))
  filter_upwards [eL, e2] with ς h1 h2
  have hb := hbdd ς ⟨h2.1, lt_of_lt_of_le h2.2 (min_le_right _ _)⟩
  have hle : (G.fullEnv ς).lowerResp 1 ⟨c', ⟨hc'0.le, hc'm⟩⟩ ≤ (G.fullEnv ς).lowerStackelberg 1 :=
    le_csSup hb ⟨_, rfl⟩
  have hu := hU ς ⟨h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ReputationExit.SPLAux



namespace ReputationExit.CSN0Aux

open ReputationExit ReputationExit.FN22CAux MeasureTheory Set Filter Topology

theorem low_cost_dominated (G : RegimeGame) (hκ : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∃ r > 0, ∃ c0 : ℝ, r < c0 ∧ c0 ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Ioo 0 ς0,
      ∀ cc c0' : (G.fullEnv ς).C, (cc : ℝ) ≤ r → (c0' : ℝ) = c0 →
        (G.fullEnv ς).lowerResp 1 cc < (G.fullEnv ς).lowerResp 1 c0' := by
  obtain ⟨_, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hF
  have hFlt : ∀ t, F t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous F := tail_cont G.p hpc hpi
  obtain ⟨-, ε, hε, hW⟩ := ReputationExit.footnote_22_limit_value_increasing G.p G.kappa hpc hpi
    (hppos 1) (hFlt 1) hκ0 hκ'
  set W0 : ℝ := F 1 / (1 - F 1) with hW0
  have hW0nn : 0 ≤ W0 := div_nonneg (hF0 1) (by linarith [hFlt 1])
  set c0 : ℝ := min (ε / 2) (G.cmax / 2) with hc0
  have hc0pos : 0 < c0 := lt_min (by linarith) (by linarith [G.cmax_pos])
  have hc0ε : c0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc0cmax : c0 ≤ G.cmax := le_trans (min_le_right _ _) (by linarith [G.cmax_pos])
  set θ0 : ℝ := 1 / (1 + c0) with hθ0
  set k0 : ℝ := G.kappa c0 with hk0
  set W1 : ℝ := F θ0 * (1 - k0) / (1 - F θ0) with hW1
  have hW01 : W0 < W1 := by
    have h := hW c0 ⟨hc0pos, hc0ε⟩
    have e1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    simp only [e1, hκ0, sub_zero, mul_one] at h
    exact h
  have hk01 : k0 < 1 := by
    by_contra hcon
    push Not at hcon
    have : W1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hF0 θ0) (by linarith)) (by linarith [hFlt θ0])
    linarith
  set d : ℝ := W1 - W0 with hd
  have hdpos : 0 < d := by linarith
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => F (θ0 + η) * (1 - k0) / (1 - F (θ0 + η)) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => F (θ0 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact (h1.mul continuousAt_const).div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ0])
  have hφ0 : φ 0 = W1 := by simp only [hφ, add_zero, hW1]
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), W0 + d / 2 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), W0 + d / 2 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter r
  set ψ : ℝ → ℝ := fun r => F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun r : ℝ => 1 / (1 + r) - r) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sub
        continuousAt_id
    have h1 : ContinuousAt (fun r : ℝ => F (1 / (1 + r) - r)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
      simp only [e]; linarith [hFlt 1])
  have hψ0 : ψ 0 = W0 := by
    have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
    simp only [hψ, e, hW0]
  have hκcont : ContinuousAt G.kappa 0 := hκ'.continuousAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax ∧ r < c0) ∧ 0 < r := by
    have a1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r < W0 + d / 2 :=
      hψc.eventually (gt_mem_nhds (by rw [hψ0]; linarith))
    have a2 : ∀ᶠ r in 𝓝 (0 : ℝ), G.kappa r < 1 :=
      hκcont.eventually (gt_mem_nhds (by rw [hκ0]; norm_num))
    have a3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < G.cmax := gt_mem_nhds G.cmax_pos
    have a4 : ∀ᶠ r in 𝓝 (0 : ℝ), r < c0 := gt_mem_nhds hc0pos
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax ∧ r < c0 :=
      nhdsWithin_le_nhds (a1.and (a2.and (a3.and a4)))
    exact b.and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrψ, hrκ, hrcmax, hrc0⟩, hrpos⟩ := hevr.exists
  have hrpos' : (0 : ℝ) < r := hrpos
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos one_pos
  obtain ⟨ς4, hς4, HUr⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hrpos' hrpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- key claim: small-noise commitment actions stay above r
  refine ⟨r, hrpos', c0, hrc0, hc0cmax, ς0, hς0pos, ?_⟩
  intro ς hς cc c0'' hcon hc0''
  have hςpos : 0 < ς := hς.1
  have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 hς0_1⟩
  have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
  have hc0eq : c0'' = (⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩ : (G.fullEnv ς).C) := Subtype.ext hc0''
  subst hc0eq
  set c0' : (G.fullEnv ς).C := ⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩ with hc0'def
  -- lower bound at c0
  have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
    refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have hL := HL ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_2⟩ hA c0' rfl π' hπ'
    rw [tail_eq G.p hpi hp1] at hL
    have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c0, rfl⟩ : ({c0} : Set ℝ))) := by
      rw [← nash_transfer G ς c0' (⟨c0, rfl⟩ : ({c0} : Set ℝ)) rfl]; exact hπ'
    have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_3⟩ hA
      (singleton_subset_iff.2 ⟨hc0pos.le, le_rfl⟩) _ π' hπ'1
    have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
    show F (θ0 + η1) * (1 - k0) / (1 - F (θ0 + η1)) ≤
      G.survivalProb ς π'.1 * (1 - G.kappa c0) / (1 - 1 * G.survivalProb ς π'.1)
    rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ 1 - k0 := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 hL)]
  -- upper bound at cc
  have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ ψ r := by
    have hcc0 : 0 ≤ (cc : ℝ) := hmem.1
    have hκcc0 : 0 ≤ G.kappa cc := by
      rw [← hκ0]
      exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hmem hcc0
    have hκcc1 : G.kappa cc < 1 :=
      lt_of_le_of_lt (hκm.monotoneOn hmem ⟨hrpos'.le, hrcmax.le⟩ hcon) hrκ
    have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
        0 ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧ (G.fullEnv ς).repeatedValue 1 π cc ≤ ψ r := by
      intro π hπ
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      have hU := HUr ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_4⟩ hA
        (singleton_subset_iff.2 ⟨hcc0, hcon⟩) _ π hπ1
      have hS0 := hsurv0 ς π
      have hFr := hFlt (1 / (1 + r) - r)
      have hS1 : G.survivalProb ς π.1 < 1 := lt_of_le_of_lt hU hFr
      show 0 ≤ G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ∧
        G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ≤
          F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r))
      rw [one_mul]
      refine ⟨div_nonneg (mul_nonneg hS0 (by linarith)) (by linarith), ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg hS0 (sub_nonneg.2 hU), mul_nonneg hS0 hκcc0,
        mul_nonneg (mul_nonneg hS0 hκcc0) (sub_nonneg.2 hFr.le)]
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) '' (G.fullEnv ς).resp (PMF.pure cc)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (bound π' hπ').1
    exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
  linarith

end ReputationExit.CSN0Aux



namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5



namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma pw_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postWeight ς x) := by
  obtain ⟨hqc, hpc, hqpos, hppos, ⟨Bq, hBq⟩, -, -, -, hpi, -⟩ := hA3
  unfold RegimeGame.postWeight
  refine hpi.mul_bdd (c := Bq) ?_ (Eventually.of_forall (fun θ => ?_))
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
  · have h1 := hBq ⟨(x - θ) / ς, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact h1

lemma pw_pos (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    0 < ∫ t, G.postWeight ς x t := by
  have hint := pw_int G hς hA3 x
  obtain ⟨hqc, hpc, hqpos, hppos, -⟩ := hA3
  rw [integral_pos_iff_support_of_nonneg (f := G.postWeight ς x)
    (fun t => (mul_pos (hppos t) (hqpos _)).le) hint]
  have : Function.support (G.postWeight ς x) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hppos t) (hqpos _)).ne'
  rw [this, Measure.measure_univ_pos]; exact NeZero.ne _

lemma pd_int (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    Integrable (G.postDensity ς x) := by
  unfold RegimeGame.postDensity
  exact (pw_int G hς hA3 x).div_const _

lemma pd_one (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    ∫ θ, G.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]
  exact div_self (pw_pos G hς hA3 x).ne'

/-- The gain from attacking is affine in the cost. -/
lemma gain_eq (hς : 0 < ς) (hA3 : G.Assumption3 ς) (c : ℝ) (π : ℝ → ℝ) (x : ℝ)
    (hS : MeasurableSet {θ' | θ' < G.attackMass ς π θ'}) :
    G.gain ς c π x = (1 + c) * (∫ θ, {θ' | θ' < G.attackMass ς π θ'}.indicator (fun _ => (1 : ℝ)) θ *
      G.postDensity ς x θ) - c := by
  unfold RegimeGame.gain
  have hpd := pd_int G hς hA3 x
  set S := {θ' | θ' < G.attackMass ς π θ'}
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have e : (fun θ => ((1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ) - c) * G.postDensity ς x θ) =
      fun θ => (1 + c) * (S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) -
        c * G.postDensity ς x θ := by
    funext θ; ring
  rw [e, integral_sub (hind.const_mul _) (hpd.const_mul _), integral_const_mul,
    integral_const_mul, pd_one G hς hA3 x, mul_one]

/-- **Raising the cost of a failed attack strictly lowers the gain from attacking** against any
cutoff profile (proof of Proposition 5, p. 35: `U(c',x,y) - U(c,x,y) = (c'-c)[F_θ(θ*(y)|x) - 1] < 0`). -/
theorem gain_cost_strict (hς : 0 < ς) (hA3 : G.Assumption3 ς) (y x : ℝ) {c c' : ℝ}
    (hcc : c < c') :
    G.gain ς c' (RegimeGame.cutoff y).1 x < G.gain ς c (RegimeGame.cutoff y).1 x := by
  have hA3' := hA3
  obtain ⟨hqc, hpc, hqpos, hppos, -, -, hqi, hq1, -, -, -, -, -, hpdpos, -⟩ := hA3'
  have hSe : {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} =
      {θ' | θ' < Qc G.q ((y - θ') / ς)} := by
    ext θ; simp only [mem_ofPred_eq, attack_cutoff G hς]
  have hS : MeasurableSet {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} := by
    rw [hSe]
    exact (isOpen_lt continuous_id ((Qc_cont hqi).comp
      ((continuous_const.sub continuous_id).div_const ς))).measurableSet
  rw [gain_eq G hς hA3 c' _ x hS, gain_eq G hς hA3 c _ x hS]
  set S := {θ' | θ' < G.attackMass ς (RegimeGame.cutoff y).1 θ'} with hSdef
  set J := ∫ θ, S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ with hJ
  have hpd := pd_int G hς hA3 x
  have hind : Integrable (fun θ => S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) :=
    hpd.bdd_mul (c := 1) ((measurable_const.indicator hS).aestronglyMeasurable)
      (Eventually.of_forall (fun θ => by
        by_cases h : θ ∈ S <;> simp [Set.indicator, h]))
  have hI : J < 1 := by
    have hpos : 0 < ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (fun θ => (hpdpos x θ).le)) hpd.integrableOn]
      have hsupp : Function.support (G.postDensity ς x) = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hpdpos x t).ne'
      rw [hsupp, univ_inter]
      simp
    have hmono : ∫ θ in Ici (1 : ℝ), G.postDensity ς x θ ≤
        ∫ θ, (G.postDensity ς x θ - S.indicator (fun _ => (1 : ℝ)) θ * G.postDensity ς x θ) := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_mono (hpd.indicator measurableSet_Ici) (hpd.sub hind) (fun θ => ?_)
      by_cases h1 : θ ∈ Ici (1 : ℝ)
      · have hnot : θ ∉ S := by
          rw [hSe]; simp only [mem_ofPred_eq, not_lt]
          exact (Qc_le_one hqi hqpos hq1 _).trans h1
        simp [Set.indicator, h1, hnot]
      · have := hpdpos x θ
        by_cases h2 : θ ∈ S
        · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1, h2]; linarith
    rw [integral_sub hpd hind, pd_one G hς hA3 x] at hmono
    linarith
  nlinarith

end

end ReputationExit.P5



namespace ReputationExit

open MeasureTheory Set

theorem gainMixed_pure (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

theorem nash_survives_IDSDS (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : AttackProfile)
    (hπ : π ∈ G.nash ς (PMF.pure c)) : G.SurvivesIDSDS ς c π := by
  intro k
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := (hπ x).2
      rw [gainMixed_pure] at this
      exact this (h π ih)
    · have := (hπ x).1
      rw [gainMixed_pure] at this
      exact this (h π ih)

end ReputationExit



namespace ReputationExit.T2

open MeasureTheory Set Filter Topology

noncomputable section

variable (G : RegimeGame) {ς : ℝ}

lemma signalDensity_eq (x : ℝ) :
    G.signalDensity ς x = (∫ t, G.postWeight ς x t) / ς := by
  unfold RegimeGame.signalDensity RegimeGame.postWeight
  rw [← integral_div]

lemma signalDensity_pos (hς : 0 < ς) (hA3 : G.Assumption3 ς) (x : ℝ) :
    0 < G.signalDensity ς x := by
  rw [signalDensity_eq]
  exact div_pos (P5.pw_pos G hς hA3 x) hς

lemma signalDensity_meas (hA3 : G.Assumption3 ς) : Measurable (G.signalDensity ς) := by
  obtain ⟨hqc, hpc, -⟩ := hA3
  have hc : Continuous (fun z : ℝ × ℝ => G.p z.2 * G.q ((z.1 - z.2) / ς) / ς) := by
    fun_prop
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) hc.stronglyMeasurable).measurable

lemma volume_ac_signalLaw (hς : 0 < ς) (hA3 : G.Assumption3 ς) :
    (volume : Measure ℝ) ≪ G.signalLaw ς := by
  unfold RegimeGame.signalLaw
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (signalDensity_meas G hA3).ennreal_ofReal.aemeasurable
  · exact Eventually.of_forall (fun x => by
      simpa using signalDensity_pos G hς hA3 x)

lemma attackMass_congr (hς : 0 < ς) {π π' : ℝ → ℝ} (h : π =ᵐ[volume] π') (θ : ℝ) :
    G.attackMass ς π θ = G.attackMass ς π' θ := by
  unfold RegimeGame.attackMass
  have hT : Measure.QuasiMeasurePreserving (fun e : ℝ => θ + ς * e) volume volume := by
    have h1 := (measurePreserving_add_left (volume : Measure ℝ) θ).quasiMeasurePreserving
    have h2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (r := ς) hς.ne'
    exact h1.comp h2
  have h3 : (π ∘ fun e : ℝ => θ + ς * e) =ᵐ[volume] (π' ∘ fun e : ℝ => θ + ς * e) :=
    hT.ae_eq_comp h
  refine integral_congr_ae ?_
  filter_upwards [h3] with e he
  simp only [Function.comp] at he
  rw [he]

end

end ReputationExit.T2

namespace ReputationExit

open MeasureTheory

theorem nash_survival_eq_cutoff_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {C : Set ℝ} (c : C) (xs : ℝ)
    (huniq : ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1)
    (π : AttackProfile) (hπ : π ∈ G.nash ς (PMF.pure c)) :
    (∀ θ, G.attackMass ς π.1 θ = G.attackMass ς (RegimeGame.cutoff xs).1 θ) ∧
      G.survivalProb ς π.1 = G.survivalProb ς (RegimeGame.cutoff xs).1 := by
  have hae : π.1 =ᵐ[volume] (RegimeGame.cutoff xs).1 :=
    T2.volume_ac_signalLaw G hς hA3 (huniq π (nash_survives_IDSDS G ς c π hπ))
  have hA : ∀ θ, G.attackMass ς π.1 θ = G.attackMass ς (RegimeGame.cutoff xs).1 θ :=
    T2.attackMass_congr G hς hae
  refine ⟨hA, ?_⟩
  unfold RegimeGame.survivalProb
  simp_rw [hA]

end ReputationExit



namespace ReputationExit.CSN1Aux

open ReputationExit ReputationExit.FN22CAux MeasureTheory Set Filter Topology

/-- Cutoffs that agree a.e. on the signal law are equal. -/
theorem cutoff_ae_inj (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA : G.Assumption3 ς) {k k' : ℝ}
    (h : (RegimeGame.cutoff k).1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff k').1) : k = k' := by
  have hv : (RegimeGame.cutoff k).1 =ᵐ[volume] (RegimeGame.cutoff k').1 :=
    (T2.volume_ac_signalLaw G hς hA).ae_le h
  have key : ∀ a b : ℝ, a < b →
      (RegimeGame.cutoff a).1 =ᵐ[volume] (RegimeGame.cutoff b).1 → False := by
    intro a b hab hae
    rw [Filter.EventuallyEq, ae_iff] at hae
    have hsub : Ioo a b ⊆ {x | ¬ (RegimeGame.cutoff a).1 x = (RegimeGame.cutoff b).1 x} := by
      intro x hx
      have h1 : (RegimeGame.cutoff a).1 x = 0 := by
        show (Set.Iio a).indicator (fun _ => (1 : ℝ)) x = 0
        simp [Set.indicator, not_lt.2 hx.1.le]
      have h2 : (RegimeGame.cutoff b).1 x = 1 := by
        show (Set.Iio b).indicator (fun _ => (1 : ℝ)) x = 1
        simp [Set.indicator, hx.2]
      simp only [Set.mem_ofPred_eq, h1, h2]
      norm_num
    have := measure_mono_null hsub hae
    rw [Real.volume_Ioo] at this
    simp at this
    linarith
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact (key k k' hlt hv).elim
  · exact heq
  · exact (key k' k hgt hv.symm).elim

/-- A cutoff at a root of the cutoff gain is a Nash profile (gain is antitone in the signal). -/
theorem root_nash (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA : G.Assumption3 ς)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    {C : Set ℝ} (c : C) (hc : 0 ≤ (c : ℝ)) (k : ℝ)
    (hk : G.gain ς c (RegimeGame.cutoff k).1 k = 0) :
    RegimeGame.cutoff k ∈ G.nash ς (PMF.pure c) := by
  have hanti := (ReputationExit.gain_cutoff_monotone G hς hA θh hθh).2.2.2 c (by linarith) k
  intro x
  rw [gainMixed_pure']
  rcases lt_or_ge x k with hx | hx
  · have hv : (RegimeGame.cutoff k).1 x = 1 := by
      show (Set.Iio k).indicator (fun _ => (1 : ℝ)) x = 1
      simp [Set.indicator, hx]
    have hg : 0 ≤ G.gain ς c (RegimeGame.cutoff k).1 x := by
      have h : G.gain ς c (RegimeGame.cutoff k).1 k ≤ G.gain ς c (RegimeGame.cutoff k).1 x :=
        hanti hx.le
      linarith
    exact ⟨fun _ => hv, fun h => absurd h (not_lt.2 hg)⟩
  · have hv : (RegimeGame.cutoff k).1 x = 0 := by
      show (Set.Iio k).indicator (fun _ => (1 : ℝ)) x = 0
      simp [Set.indicator, not_lt.2 hx]
    have hg : G.gain ς c (RegimeGame.cutoff k).1 x ≤ 0 := by
      have h : G.gain ς c (RegimeGame.cutoff k).1 x ≤ G.gain ς c (RegimeGame.cutoff k).1 k :=
        hanti hx
      linarith
    exact ⟨fun h => absurd h (not_lt.2 hg), fun _ => hv⟩

theorem band_max (G : RegimeGame) (hκ : G.CostStanding) {ς : ℝ} (hς : 0 < ς)
    (hA : G.Assumption3 ς) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {clo chi : ℝ} (hclo : 0 < clo) (hchi : clo ≤ chi) (hchim : chi ≤ G.cmax)
    (hdom : ∀ c ∈ Icc clo chi, (∀ x < -1, c / (1 + c) < G.condCdfTheta ς x 0) ∧
      (∀ x, 2 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)))
    (huniq : ∀ c ∈ Icc clo chi, ∃ xs : ℝ, ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1) :
    ∃ cbar ∈ Icc clo chi, ∀ c ∈ Icc clo chi, ∀ d e : (G.fullEnv ς).C, (d : ℝ) = c →
      (e : ℝ) = cbar → (G.fullEnv ς).lowerResp 1 d ≤ (G.fullEnv ς).lowerResp 1 e := by
  obtain ⟨hκc, -, -, -⟩ := hκ
  have hA' := hA
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ := hA'
  obtain ⟨θh, -, hθh⟩ := ReputationExit.cutoff_threshold G hς hqpos hqi hq1
  obtain ⟨hcdfc, hθhc, -, -⟩ := ReputationExit.cutoff_gain_continuous G hς hA θh hθh
  obtain ⟨hgform, -, -, -⟩ := ReputationExit.gain_cutoff_monotone G hς hA θh hθh
  set H : ℝ → ℝ := fun k => G.condCdfTheta ς k (θh k) with hH
  have hHc : Continuous H := hcdfc.comp (hθhc.prodMk continuous_id)
  set Φ : ℝ → ℝ → ℝ := fun c k => (1 + c) * H k - c with hΦ
  have hΦg : ∀ c k, G.gain ς c (RegimeGame.cutoff k).1 k = Φ c k := fun c k => hgform c k k
  have hΦc : ∀ c, Continuous (Φ c) := fun c => (continuous_const.mul hHc).sub continuous_const
  -- endpoint signs
  have hleft : ∀ c ∈ Icc clo chi, ∀ k < -1, 0 < Φ c k := by
    intro c hc k hk
    have h1 := ((ReputationExit.dominance_regions G hς hA (RegimeGame.cutoff k)).2.2 c
      (by linarith [hc.1]) k).1
    have h2 := (hdom c hc).1 k hk
    have h3 : 0 < (1 + c) * G.condCdfTheta ς k 0 - c := by
      rw [div_lt_iff₀ (by linarith [hc.1])] at h2; linarith
    rw [← hΦg]; linarith
  have hright : ∀ c ∈ Icc clo chi, ∀ k, 2 ≤ k → Φ c k < 0 := by
    intro c hc k hk
    have h1 := ((ReputationExit.dominance_regions G hς hA (RegimeGame.cutoff k)).2.2 c
      (by linarith [hc.1]) k).2
    have h2 := (hdom c hc).2 k hk
    have h3 : (1 + c) * G.condCdfTheta ς k 1 - c < 0 := by
      rw [lt_div_iff₀ (by linarith [hc.1])] at h2; linarith
    rw [← hΦg]; linarith
  -- roots are unique
  have hroot : ∀ c ∈ Icc clo chi, ∀ k k', Φ c k = 0 → Φ c k' = 0 → k = k' := by
    intro c hc k k' hk hk'
    obtain ⟨xs, hxs⟩ := huniq c hc
    have aux : ∀ j, Φ c j = 0 → j = xs := by
      intro j hj
      have hn := root_nash G hς hA θh hθh (⟨c, rfl⟩ : ({c} : Set ℝ)) (by linarith [hc.1]) j
        (by rw [hΦg]; exact hj)
      have hs := ReputationExit.nash_survives_IDSDS G ς (⟨c, rfl⟩ : ({c} : Set ℝ)) _ hn
      exact cutoff_ae_inj G hς hA (hxs _ hs)
    rw [aux k hk, aux k' hk']
  -- existence of a root and single crossing
  have hex : ∀ c ∈ Icc clo chi, ∃ k, Φ c k = 0 := by
    intro c hc
    have h := intermediate_value_Icc' (show (-2 : ℝ) ≤ 2 by norm_num) (hΦc c).continuousOn
    obtain ⟨k, -, hk⟩ := h ⟨(hright c hc 2 le_rfl).le, (hleft c hc (-2) (by norm_num)).le⟩
    exact ⟨k, hk⟩
  choose! xr hxr using hex
  have hpos : ∀ c ∈ Icc clo chi, ∀ k < xr c, 0 < Φ c k := by
    intro c hc k hk
    by_contra hn
    push Not at hn
    by_cases hk2 : k < -1
    · exact absurd (hleft c hc k hk2) (not_lt.2 hn)
    · push Not at hk2
      have h := intermediate_value_Icc' (show (-2 : ℝ) ≤ k by linarith) (hΦc c).continuousOn
      obtain ⟨j, hj, hjr⟩ := h ⟨hn, (hleft c hc (-2) (by norm_num)).le⟩
      have := hroot c hc j (xr c) hjr (hxr c hc)
      linarith [hj.2]
  have hneg : ∀ c ∈ Icc clo chi, ∀ k, xr c < k → Φ c k < 0 := by
    intro c hc k hk
    by_contra hn
    push Not at hn
    by_cases hk2 : 2 ≤ k
    · exact absurd (hright c hc k hk2) (not_lt.2 hn)
    · push Not at hk2
      have h := intermediate_value_Icc' (show k ≤ 2 by linarith) (hΦc c).continuousOn
      obtain ⟨j, hj, hjr⟩ := h ⟨(hright c hc 2 le_rfl).le, hn⟩
      have := hroot c hc j (xr c) hjr (hxr c hc)
      linarith [hj.1]
  -- continuity of the cutoff in the cost
  have hxrc : ContinuousOn xr (Icc clo chi) := by
    intro c hc
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set a := xr c - ε
    set b := xr c + ε
    have ha := hpos c hc a (by linarith)
    have hb := hneg c hc b (by linarith)
    set K := |H a - 1| + |H b - 1| + 1 with hK
    have hKpos : 0 < K := by positivity
    refine ⟨min (Φ c a) (-Φ c b) / K, div_pos (lt_min ha (by linarith)) hKpos, ?_⟩
    intro c' hc' hdist
    rw [Real.dist_eq] at hdist ⊢
    have hd1 : |c' - c| * K < min (Φ c a) (-Φ c b) := by
      rwa [lt_div_iff₀ hKpos] at hdist
    have hmin1 := min_le_left (Φ c a) (-Φ c b)
    have hmin2 := min_le_right (Φ c a) (-Φ c b)
    have eA : Φ c' a - Φ c a = (c' - c) * (H a - 1) := by simp only [hΦ]; ring
    have eB : Φ c' b - Φ c b = (c' - c) * (H b - 1) := by simp only [hΦ]; ring
    have bA : |(c' - c) * (H a - 1)| ≤ |c' - c| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by rw [hK]; linarith [abs_nonneg (H b - 1)])
        (abs_nonneg _)
    have bB : |(c' - c) * (H b - 1)| ≤ |c' - c| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by rw [hK]; linarith [abs_nonneg (H a - 1)])
        (abs_nonneg _)
    have ha' : 0 < Φ c' a := by
      have := neg_abs_le ((c' - c) * (H a - 1)); linarith
    have hb' : Φ c' b < 0 := by
      have := le_abs_self ((c' - c) * (H b - 1)); linarith
    have l1 : a < xr c' := by
      by_contra hn
      push Not at hn
      rcases eq_or_lt_of_le hn with he | hlt
      · have := hxr c' hc'; rw [he] at this; linarith
      · linarith [hneg c' hc' a hlt]
    have l2 : xr c' < b := by
      by_contra hn
      push Not at hn
      rcases eq_or_lt_of_le hn with he | hlt
      · have := hxr c' hc'; rw [← he] at this; linarith
      · linarith [hpos c' hc' b hlt]
    rw [abs_lt]; constructor <;> linarith
  -- the value at each cost of the band
  set Fp : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hFp
  have hFlt : ∀ t, Fp t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hFc : Continuous Fp := tail_cont G.p hpc hpi
  set val : ℝ → ℝ := fun c => Fp (θh (xr c)) * (1 - G.kappa c) / (1 - Fp (θh (xr c))) with hval
  have hvalc : ContinuousOn val (Icc clo chi) := by
    have h1 : ContinuousOn (fun c => Fp (θh (xr c))) (Icc clo chi) :=
      (hFc.comp hθhc).comp_continuousOn hxrc
    have h2 : ContinuousOn G.kappa (Icc clo chi) :=
      hκc.mono (Icc_subset_Icc hclo.le hchim)
    exact (h1.mul (continuousOn_const.sub h2)).div (continuousOn_const.sub h1)
      (fun c _ => by linarith [hFlt (θh (xr c))])
  have hlr : ∀ c ∈ Icc clo chi, ∀ d : (G.fullEnv ς).C, (d : ℝ) = c →
      (G.fullEnv ς).lowerResp 1 d = val c := by
    intro c hc d hd
    obtain ⟨xs, hxs⟩ := huniq c hc
    have hxs' : xr c = xs := by
      have hn := root_nash G hς hA θh hθh (⟨c, rfl⟩ : ({c} : Set ℝ)) (by linarith [hc.1])
        (xr c) (by rw [hΦg]; exact hxr c hc)
      have hs := ReputationExit.nash_survives_IDSDS G ς (⟨c, rfl⟩ : ({c} : Set ℝ)) _ hn
      exact cutoff_ae_inj G hς hA (hxs _ hs)
    have hS := (ReputationExit.cutoff_survival_threshold G hς hA hvar (xr c) (θh (xr c))
      (hθh (xr c)) one_pos).1
    rw [tail_eq G.p hpi hp1] at hS
    have hall : ∀ π ∈ (G.fullEnv ς).resp (PMF.pure d),
        (G.fullEnv ς).repeatedValue 1 π d = val c := by
      intro π hπ
      have hu : ∀ π' : AttackProfile, G.SurvivesIDSDS ς d π' →
          π'.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xr c)).1 := by
        intro π' hπ'; rw [hxs']; rw [hd] at hπ'; exact hxs π' hπ'
      have hsv := (ReputationExit.nash_survival_eq_cutoff G hς hA d (xr c) hu π hπ).2
      show G.survivalProb ς π.1 * (1 - G.kappa d) / (1 - 1 * G.survivalProb ς π.1) = val c
      rw [hsv, hS, one_mul, hd]
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hς hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure d)
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π d) ''
        (G.fullEnv ς).resp (PMF.pure d)) := by
      refine ⟨val c, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (hall π' hπ').ge
    apply le_antisymm
    · exact (csInf_le hbdd ⟨π, hπ, rfl⟩).trans (hall π hπ).le
    · exact le_csInf ⟨_, π, hπ, rfl⟩ (by rintro _ ⟨π', hπ', rfl⟩; exact (hall π' hπ').ge)
  obtain ⟨cbar, hcbar, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hchi) hvalc
  refine ⟨cbar, hcbar, fun c hc d e hd he => ?_⟩
  rw [hlr c hc d hd, hlr cbar hcbar e he]
  exact hmax hc

end ReputationExit.CSN1Aux



namespace ReputationExit.GVAux

open MeasureTheory ProbabilityTheory NNReal Real

lemma gauss_sq_integrable (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable (fun θ => (θ - mu) ^ 2 * gaussianPDFReal mu v θ) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)
    (s := 2) (by norm_num)).comp_sub_right mu
  have h2 := h.const_mul (√(2 * π * v))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [gaussianPDFReal]
  rw [show ((θ - mu) ^ (2 : ℝ)) = (θ - mu) ^ 2 by norm_cast]
  have : -(1 / (2 * (v : ℝ))) * (θ - mu) ^ 2 = -(θ - mu) ^ 2 / (2 * v) := by field_simp
  rw [this]; ring

lemma gauss_var (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu v θ = v := by
  have h1 := integral_gaussianReal_eq_integral_smul (μ := mu) hv (f := fun θ => (θ - mu) ^ 2)
  have h2 : Var[id; gaussianReal mu v] = ∫ θ, (θ - mu) ^ 2 ∂gaussianReal mu v := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [variance_id_gaussianReal] at h2
  rw [h2, h1]
  congr 1; funext θ; rw [smul_eq_mul, mul_comm]

end ReputationExit.GVAux



namespace ReputationExit.CSN2Aux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    (∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.commitmentSet ς).Nonempty) ∧
      G.cstarZero.Nonempty := by
  intro G
  have hA3all : ∀ ς : ℝ, 0 < ς → G.Assumption3 ς := fun ς hς =>
    ReputationExit.assumption_3_normal_normal cmax hcmax kappa mu hmu v w hv hw ς hς
  have hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ) :=
    ReputationExit.GVAux.gauss_sq_integrable mu v hv
  have hκG : G.CostStanding := hκ
  obtain ⟨r, hr, c0, hrc0, hc0m, ςa, hςa, Hlow⟩ :=
    ReputationExit.CSN0Aux.low_cost_dominated G hκG hκ' 1 one_pos (fun ς hς => hA3all ς hς.1)
  have hrm : r ≤ cmax := hrc0.le.trans hc0m
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, -⟩ := hA3all 1 one_pos
  obtain ⟨ςb, hςb, Hdom⟩ := ReputationExit.signal_dominance_small_noise G hqc hpc hqpos hppos
    hqb hpb hqi hq1 hpi hr hrm
  have h5 := ReputationExit.proposition_5_normal_normal cmax hcmax kappa mu hmu v w hv hw r cmax
    hr hrm
  obtain ⟨ςt, hςt, H5⟩ := h5
  set ς0 : ℝ := min (min ςa ςb) ςt with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hςa hςb) hςt
  have hne : ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.commitmentSet ς).Nonempty := by
    intro ς hς
    have hςpos : 0 < ς := hς.1
    have hςa' : ς < ςa := lt_of_lt_of_le hς.2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hςb' : ς < ςb := lt_of_lt_of_le hς.2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have hςt' : ς < ςt := lt_of_lt_of_le hς.2 (min_le_right _ _)
    have hA := hA3all ς hςpos
    obtain ⟨xstar, θstar, hP, -, -⟩ := H5 ς ⟨hςpos, hςt'⟩
    obtain ⟨cbar, hcbar, hmax⟩ := ReputationExit.CSN1Aux.band_max G hκG hςpos hA hvar hr hrm
      le_rfl (fun c hc => Hdom ς ⟨hςpos, hςb'⟩ hA c hc)
      (fun c hc => ⟨xstar c, (hP c hc).2⟩)
    let e : (G.fullEnv ς).C := ⟨cbar, ⟨hr.le.trans hcbar.1, hcbar.2⟩⟩
    refine ⟨cbar, e, ?_, rfl⟩
    intro d
    have hdmem : (d : ℝ) ∈ Icc 0 G.cmax := d.2
    by_cases hd : (d : ℝ) ≤ r
    · let c0' : (G.fullEnv ς).C := ⟨c0, ⟨(hr.trans hrc0).le, hc0m⟩⟩
      have h1 := Hlow ς ⟨hςpos, hςa'⟩ d c0' hd rfl
      have h2 := hmax c0 ⟨hrc0.le, hc0m⟩ c0' e rfl rfl
      exact (h1.trans_le h2).le
    · push Not at hd
      exact hmax d ⟨hd.le, hdmem.2⟩ d e rfl rfl
  exact ⟨⟨ς0, hς0pos, hne⟩, (ReputationExit.cstarZero_nonempty G ς0 hς0pos hne).1⟩

end ReputationExit.CSN2Aux



namespace ReputationExit.T2

open MeasureTheory Set Filter

noncomputable section

variable (G : RegimeGame)

lemma tail_le (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η) (T : Set ℝ)
    (hT : MeasurableSet T) (hTη : ∀ θ ∈ T, η ≤ |θ - G.mu|) :
    ∫ θ in T, G.p θ ≤ G.variance / η ^ 2 := by
  have hη2 : 0 < η ^ 2 := by positivity
  have hg : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ / η ^ 2) := hvar.div_const _
  calc ∫ θ in T, G.p θ ≤ ∫ θ in T, (θ - G.mu) ^ 2 * G.p θ / η ^ 2 := by
        refine setIntegral_mono_on hpi.integrableOn hg.integrableOn hT (fun θ hθ => ?_)
        have h1 := hTη θ hθ
        have h2 : η ^ 2 ≤ (θ - G.mu) ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg (θ - G.mu), neg_abs_le (θ - G.mu)]) h1
          rwa [sq_abs] at this
        rw [le_div_iff₀ hη2]
        have := hp0 θ
        nlinarith
    _ ≤ ∫ θ, (θ - G.mu) ^ 2 * G.p θ / η ^ 2 :=
        setIntegral_le_integral hg (Eventually.of_forall (fun θ =>
          div_nonneg (mul_nonneg (sq_nonneg _) (hp0 θ)) hη2.le))
    _ = G.variance / η ^ 2 := by unfold RegimeGame.variance; rw [integral_div]

/-- **Chebyshev bounds on the survival probability** (proof of Theorem 2, pp. 36–37). If the
regime survives every strength `θ ≥ μ - η`, its survival probability is at least
`1 - var(θ)/η²`; if it falls at every strength `θ ≤ μ + η`, the survival probability is at most
`var(θ)/η²`. -/
theorem survival_chebyshev (hpi : Integrable G.p) (hp0 : ∀ θ, 0 ≤ G.p θ)
    (hp1 : ∫ θ, G.p θ = 1) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {η : ℝ} (hη : 0 < η) (ς : ℝ) (π : ℝ → ℝ) :
    ((∀ θ, G.mu - η ≤ θ → G.attackMass ς π θ ≤ θ) →
        1 - G.variance / η ^ 2 ≤ G.survivalProb ς π) ∧
    ((∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π θ) →
        G.survivalProb ς π ≤ G.variance / η ^ 2) := by
  constructor
  · intro hsurv
    have h1 : ∫ θ in Ici (G.mu - η), G.p θ ≤ G.survivalProb ς π := by
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall (fun θ => hp0 θ)) (Eventually.of_forall (fun θ hθ => ?_))
      exact hsurv θ hθ
    have h2 := integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (G.mu - η))) hpi
    rw [compl_Iio, hp1] at h2
    have h3 := tail_le G hpi hp0 hvar hη (Iio (G.mu - η)) measurableSet_Iio (fun θ hθ => by
      have : θ < G.mu - η := hθ
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    linarith
  · intro hfall
    have h1 : G.survivalProb ς π ≤ ∫ θ in Ioi (G.mu + η), G.p θ := by
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall (fun θ => hp0 θ)) (Eventually.of_forall (fun θ hθ => ?_))
      by_contra hc
      have : θ ≤ G.mu + η := not_lt.1 hc
      have := hfall θ this
      have h' : G.attackMass ς π θ ≤ θ := hθ
      linarith
    have h3 := tail_le G hpi hp0 hvar hη (Ioi (G.mu + η)) measurableSet_Ioi (fun θ hθ => by
      have : G.mu + η < θ := hθ
      rw [abs_of_pos (by linarith)]; linarith)
    linarith

end

end ReputationExit.T2



namespace ReputationExit.DETAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux MeasureTheory Set Filter Topology

/-- A density symmetric about `μ` puts mass `1/2` on `[μ, ∞)`. -/
theorem half_mass (p : ℝ → ℝ) (μ : ℝ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1)
    (hsym : ∀ x, p (μ + x) = p (μ - x)) : ∫ θ in Ici μ, p θ = 1 / 2 := by
  have e1 : ∫ θ in Iic μ, p θ = ∫ θ in Ici μ, p θ := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
    rw [← integral_sub_left_eq_self (fun θ => (Ici μ).indicator p θ) volume (2 * μ)]
    congr 1
    funext θ
    have hp : p θ = p (2 * μ - θ) := by
      have := hsym (μ - θ)
      rw [show μ + (μ - θ) = 2 * μ - θ by ring, show μ - (μ - θ) = θ by ring] at this
      exact this.symm
    by_cases h : θ ≤ μ
    · have h' : μ ≤ 2 * μ - θ := by linarith
      simp only [Set.indicator, Set.mem_Iic, Set.mem_Ici, h, h', if_true]
      exact hp
    · have h' : ¬ μ ≤ 2 * μ - θ := by push Not at h ⊢; linarith
      simp only [Set.indicator, Set.mem_Iic, Set.mem_Ici, h, h', if_false]
  have e2 := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := p) (b := μ)
    hpi.integrableOn hpi.integrableOn
  rw [← integral_Ici_eq_integral_Ioi, e1, hp1] at e2
  linarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (c1 : ℝ) (hc1 : c1 ∈ Set.Icc 0 G.cmax) (hc1μ : 1 / (1 + c1) < G.mu)
    (hκ1 : G.kappa c1 < 1)
    (hsmall : G.variance < (G.mu - 1 / (1 + c1)) ^ 2 * (1 - G.kappa c1) / (2 - G.kappa c1)) :
    ∀ c ∈ G.cstarZero, 1 / (1 + c) < G.mu := by
  intro c hc
  have hκ' := hκ
  obtain ⟨-, hκm, hκ0, -⟩ := hκ'
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -, hsym, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  -- c ∈ [0, cmax]
  have hcI : c ∈ Icc 0 G.cmax := by
    obtain ⟨ςn, cn, -, hcn, hlim⟩ := hc
    refine isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    obtain ⟨cc, _, hcc⟩ := hcn k
    rw [← hcc]; exact cc.2
  have hW := CZMAux.main G hκ ς1 hς1 hA3 c hc c1 hc1
  by_contra hcon
  push Not at hcon
  -- upper bound W(c) ≤ 1
  have hhalf : Fc G G.mu = 1 / 2 := half_mass G.p G.mu hpi hp1 hsym
  have hSc : Fc G (1 / (1 + c)) ≤ 1 / 2 := by
    rw [← hhalf]
    exact setIntegral_mono_set hpi.integrableOn
      (Eventually.of_forall fun x => (hppos x).le)
      (Eventually.of_forall (Ici_subset_Ici.2 hcon))
  have hκc0 : 0 ≤ G.kappa c := by
    rw [← hκ0]; exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hcI hcI.1
  have hWc : Wv G c ≤ 1 := by
    unfold Wv
    set S := Fc G (1 / (1 + c))
    have hS0 := hF0 (1 / (1 + c))
    rw [div_le_one (by linarith)]
    nlinarith
  -- lower bound W(c1) > 1
  set η : ℝ := G.mu - 1 / (1 + c1) with hη
  have hηpos : 0 < η := by linarith
  set k1 := G.kappa c1 with hk1
  have hcheb : ∫ θ in Iio (1 / (1 + c1)), G.p θ ≤ G.variance / η ^ 2 :=
    T2.tail_le G hpi (fun x => (hppos x).le) hvar hηpos _ measurableSet_Iio (fun θ hθ => by
      have : θ < 1 / (1 + c1) := hθ
      rw [abs_of_neg (by linarith)]; linarith)
  have hsplit := intervalIntegral.integral_Iio_add_Ici (μ := volume) (f := G.p)
    (b := 1 / (1 + c1)) hpi.integrableOn hpi.integrableOn
  rw [hp1] at hsplit
  have hS1 : 1 - G.variance / η ^ 2 ≤ Fc G (1 / (1 + c1)) := by
    show 1 - G.variance / η ^ 2 ≤ ∫ θ in Ici (1 / (1 + c1)), G.p θ
    linarith
  have hη2 : 0 < η ^ 2 := by positivity
  have hsm : G.variance / η ^ 2 < (1 - k1) / (2 - k1) := by
    rw [div_lt_div_iff₀ hη2 (by linarith)]
    rw [lt_div_iff₀ (by linarith)] at hsmall
    nlinarith
  have hF1 : 1 / (2 - k1) < Fc G (1 / (1 + c1)) := by
    have h2 : (2 - k1) ≠ 0 := by linarith
    have : 1 / (2 - k1) = 1 - (1 - k1) / (2 - k1) := by field_simp; ring
    linarith
  have hWc1 : 1 < Wv G c1 := by
    unfold Wv
    set S := Fc G (1 / (1 + c1))
    have hSl := hFlt (1 / (1 + c1))
    rw [one_lt_div (by linarith)]
    rw [div_lt_iff₀ (by linarith)] at hF1
    nlinarith
  linarith

end ReputationExit.DETAux



namespace ReputationExit.RDNAux

open ReputationExit MeasureTheory Set Filter Topology ProbabilityTheory NNReal

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0)
    (c1 : ℝ) (hc1 : c1 ∈ Set.Icc 0 cmax) (hc1μ : 1 / (1 + c1) < mu) (hκ1 : kappa c1 < 1) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      G.cstarZero.Nonempty ∧ ∀ c ∈ G.cstarZero, 1 / (1 + c) < mu ∧ 0 < c := by
  refine ⟨(mu - 1 / (1 + c1)) ^ 2 * (1 - kappa c1) / (2 - kappa c1),
    div_pos (mul_pos (by nlinarith) (by linarith)) (by linarith), ?_⟩
  intro τ hτ G
  have hv : τ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hτ.1
  have hne := (ReputationExit.CSN2Aux.main cmax hcmax kappa mu hκ hκ' hmu τ.toNNReal w hv hw).2
  have hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) 1, G.Assumption3 ς := fun ς hς =>
    ReputationExit.assumption_3_normal_normal cmax hcmax kappa mu hmu τ.toNNReal w hv hw ς hς.1
  have hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ) :=
    ReputationExit.GVAux.gauss_sq_integrable mu τ.toNNReal hv
  have hvareq : G.variance = τ := by
    show ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu τ.toNNReal θ = τ
    rw [ReputationExit.GVAux.gauss_var mu τ.toNNReal hv, Real.coe_toNNReal _ hτ.1.le]
  have hsmall : G.variance < (G.mu - 1 / (1 + c1)) ^ 2 * (1 - G.kappa c1) / (2 - G.kappa c1) := by
    rw [hvareq]; exact hτ.2
  have hdet := ReputationExit.DETAux.main G hκ 1 one_pos hA3 hvar c1 hc1 hc1μ hκ1 hsmall
  refine ⟨hne, fun c hc => ⟨hdet c hc, ?_⟩⟩
  have h1 := hdet c hc
  have hcI : c ∈ Icc 0 G.cmax := by
    obtain ⟨ςn, cn, -, hcn, hlim⟩ := hc
    refine isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    obtain ⟨cc, _, hcc⟩ := hcn k
    rw [← hcc]; exact cc.2
  rcases eq_or_lt_of_le hcI.1 with h0 | h0
  · rw [← h0] at h1; norm_num at h1; linarith [hmu.2]
  · exact h0

end ReputationExit.RDNAux



namespace ReputationExit.SPDAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux MeasureTheory Set Filter Topology
  ProbabilityTheory NNReal

theorem kgap (cmax : ℝ) (kappa : ℝ → ℝ) (mu : ℝ) (hκc : ContinuousOn kappa (Icc 0 cmax))
    (hnodet : ∀ c ∈ Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ c ∈ Icc 0 cmax, kappa c ≤ 1 - ε / 2 → mu + d ≤ 1 / (1 + c) := by
  set K := Icc 0 cmax ∩ kappa ⁻¹' Iic (1 - ε / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hκc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun c hc hk => ?_⟩
    have h : c ∈ K := ⟨hc, hk⟩
    rw [he] at h; simp at h
  · have hfc : ContinuousOn (fun c : ℝ => 1 / (1 + c)) K :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun c hc => ne_of_gt (by linarith [hc.1.1]))
    obtain ⟨c0, hc0K, hmin⟩ := hKc.exists_isMinOn hne hfc
    have hgt : mu < 1 / (1 + c0) := by
      by_contra h
      push Not at h
      have h1 := hnodet c0 hc0K.1 h
      have h2 : kappa c0 ≤ 1 - ε / 2 := hc0K.2
      linarith
    refine ⟨1 / (1 + c0) - mu, by linarith, fun c hc hk => ?_⟩
    have h3 : 1 / (1 + c0) ≤ 1 / (1 + c) := hmin (⟨hc, hk⟩ : c ∈ K)
    linarith

theorem w_small (G : RegimeGame) (hκ : G.CostStanding) {ς : ℝ} (hA : G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (hnodet : ∀ c ∈ Icc 0 G.cmax, 1 / (1 + c) ≤ G.mu → 1 ≤ G.kappa c)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hgap : ∀ c ∈ Icc 0 G.cmax, G.kappa c ≤ 1 - ε / 2 → G.mu + d ≤ 1 / (1 + c))
    (hV : G.variance / d ^ 2 < ε / (1 + ε)) :
    ∀ c ∈ Icc 0 G.cmax, Wv G c < ε := by
  obtain ⟨hκc, hκm, hκ0, -⟩ := hκ
  obtain ⟨-, hpc, -, hppos, -, -, -, -, hpi, hp1, -, hsym, -⟩ := hA
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ Fc G t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hhalf : Fc G G.mu = 1 / 2 := ReputationExit.DETAux.half_mass G.p G.mu hpi hp1 hsym
  intro c hc
  have hκc0 : 0 ≤ G.kappa c := by
    rw [← hκ0]; exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hc hc.1
  set S := Fc G (1 / (1 + c)) with hSdef
  have hS1 : S < 1 := hFlt _
  have hS0 : 0 ≤ S := hF0 _
  have hW : Wv G c = S * (1 - G.kappa c) / (1 - S) := rfl
  rcases le_or_gt (G.kappa c) (1 - ε / 2) with hk | hk
  · have hg := hgap c hc hk
    have hS : S ≤ G.variance / d ^ 2 :=
      T2.tail_le G hpi (fun x => (hppos x).le) hvar hd (Ici (1 / (1 + c))) measurableSet_Ici
        (fun θ hθ => by
          have h1 : 1 / (1 + c) ≤ θ := hθ
          rw [abs_of_nonneg (by linarith)]; linarith)
    have h1 : S < ε / (1 + ε) := lt_of_le_of_lt hS hV
    have h2 : S * (1 + ε) < ε := by rwa [lt_div_iff₀ (by linarith)] at h1
    rw [hW, div_lt_iff₀ (by linarith)]
    nlinarith
  · rcases le_or_gt 1 (G.kappa c) with hk1 | hk1
    · have h0 : S * (1 - G.kappa c) / (1 - S) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hS0 (by linarith))
          (by linarith)
      rw [hW]; linarith
    · have hθ : G.mu < 1 / (1 + c) := by
        by_contra h
        push Not at h
        have := hnodet c hc h
        linarith
      have hSh : S ≤ 1 / 2 := by
        rw [← hhalf]
        exact setIntegral_mono_set hpi.integrableOn
          (Eventually.of_forall fun x => (hppos x).le)
          (Eventually.of_forall (Ici_subset_Ici.2 hθ.le))
      rw [hW, div_lt_iff₀ (by linarith)]
      nlinarith

theorem w_large (G : RegimeGame) {ς : ℝ} (hA : G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (c1 : ℝ) (hc1μ : 1 / (1 + c1) < G.mu) (hκ1 : G.kappa c1 < 1) (M : ℝ) (hM : 0 ≤ M)
    (hsmall : G.variance / (G.mu - 1 / (1 + c1)) ^ 2 < (1 - G.kappa c1) / (M + 1 - G.kappa c1)) :
    M < Wv G c1 := by
  obtain ⟨-, hpc, -, hppos, -, -, -, -, hpi, hp1, -⟩ := hA
  have hFlt : ∀ t, Fc G t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  set η : ℝ := G.mu - 1 / (1 + c1) with hη
  have hηpos : 0 < η := by linarith
  set k1 := G.kappa c1 with hk1
  have hcheb : ∫ θ in Iio (1 / (1 + c1)), G.p θ ≤ G.variance / η ^ 2 :=
    T2.tail_le G hpi (fun x => (hppos x).le) hvar hηpos _ measurableSet_Iio (fun θ hθ => by
      have : θ < 1 / (1 + c1) := hθ
      rw [abs_of_neg (by linarith)]; linarith)
  have hsplit := intervalIntegral.integral_Iio_add_Ici (μ := volume) (f := G.p)
    (b := 1 / (1 + c1)) hpi.integrableOn hpi.integrableOn
  rw [hp1] at hsplit
  have hS1 : 1 - G.variance / η ^ 2 ≤ Fc G (1 / (1 + c1)) := by
    show 1 - G.variance / η ^ 2 ≤ ∫ θ in Ici (1 / (1 + c1)), G.p θ
    linarith
  set S := Fc G (1 / (1 + c1)) with hSdef
  have hSl : S < 1 := hFlt _
  have hpos : 0 < M + 1 - k1 := by linarith
  have hS2 : M / (M + 1 - k1) < S := by
    have e : M / (M + 1 - k1) = 1 - (1 - k1) / (M + 1 - k1) := by
      field_simp; ring
    linarith
  show M < S * (1 - k1) / (1 - S)
  rw [lt_div_iff₀ (by linarith)]
  rw [div_lt_iff₀ hpos] at hS2
  nlinarith

theorem eventually_to_Ioo {P : ℝ → Prop} (h : ∀ᶠ ς in 𝓝[>] (0 : ℝ), P ς) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, P ς := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun ς hς => hsub hς⟩

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by
  constructor
  · rintro ⟨c1, hc1, hc1μ, hκ1⟩ M
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hη : 0 < mu - 1 / (1 + c1) := by linarith
    have hX : 0 < (1 - kappa c1) / (M' + 1 - kappa c1) := div_pos (by linarith) (by linarith)
    refine ⟨(mu - 1 / (1 + c1)) ^ 2 * ((1 - kappa c1) / (M' + 1 - kappa c1)),
      mul_pos (pow_pos hη 2) hX, fun τ hτ => ?_⟩
    intro G
    have hv : τ.toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hτ.1
    have hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) 1, G.Assumption3 ς := fun ς hς =>
      ReputationExit.assumption_3_normal_normal cmax hcmax kappa mu hmu τ.toNNReal w hv hw ς hς.1
    have hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ) :=
      ReputationExit.GVAux.gauss_sq_integrable mu τ.toNNReal hv
    have hvareq : G.variance = τ := by
      show ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu τ.toNNReal θ = τ
      rw [ReputationExit.GVAux.gauss_var mu τ.toNNReal hv, Real.coe_toNNReal _ hτ.1.le]
    have hsm : G.variance / (G.mu - 1 / (1 + c1)) ^ 2 <
        (1 - G.kappa c1) / (M' + 1 - G.kappa c1) := by
      rw [hvareq, div_lt_iff₀ (pow_pos hη 2)]
      have := hτ.2
      show τ < (1 - kappa c1) / (M' + 1 - kappa c1) * (mu - 1 / (1 + c1)) ^ 2
      linarith
    have hWl := w_large G (hA3 (1 / 2) ⟨by norm_num, by norm_num⟩) hvar c1 hc1μ hκ1 M' hM'0 hsm
    obtain ⟨chat, -, hmaxW, hT⟩ := ReputationExit.SPLAux.main G hκ 1 one_pos hA3
    have hlt : M < Wv G chat := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hWl (hmaxW c1 hc1))
    exact eventually_to_Ioo (hT.eventually (lt_mem_nhds hlt))
  · intro hnodet ε hε
    obtain ⟨d, hd, hgap⟩ := kgap cmax kappa mu hκ.1 hnodet hε
    have hX : 0 < ε / (1 + ε) := div_pos hε (by linarith)
    refine ⟨d ^ 2 * (ε / (1 + ε)), mul_pos (pow_pos hd 2) hX, fun τ hτ => ?_⟩
    intro G
    have hv : τ.toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hτ.1
    have hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) 1, G.Assumption3 ς := fun ς hς =>
      ReputationExit.assumption_3_normal_normal cmax hcmax kappa mu hmu τ.toNNReal w hv hw ς hς.1
    have hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ) :=
      ReputationExit.GVAux.gauss_sq_integrable mu τ.toNNReal hv
    have hvareq : G.variance = τ := by
      show ∫ θ, (θ - mu) ^ 2 * gaussianPDFReal mu τ.toNNReal θ = τ
      rw [ReputationExit.GVAux.gauss_var mu τ.toNNReal hv, Real.coe_toNNReal _ hτ.1.le]
    have hV : G.variance / d ^ 2 < ε / (1 + ε) := by
      rw [hvareq, div_lt_iff₀ (pow_pos hd 2)]
      have := hτ.2
      linarith
    have hWs := w_small G hκ (hA3 (1 / 2) ⟨by norm_num, by norm_num⟩) hvar hnodet hε hd hgap hV
    obtain ⟨chat, hchat, -, hT⟩ := ReputationExit.SPLAux.main G hκ 1 one_pos hA3
    exact eventually_to_Ioo (hT.eventually (gt_mem_nhds (hWs chat hchat)))

end ReputationExit.SPDAux



namespace ReputationExit.SPGAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CZMAux ReputationExit.SPDAux MeasureTheory
  Set Filter Topology

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0,
      (∃ ς1 > 0, ∀ ς ∈ Set.Ioo 0 ς1,
        (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).Assumption3 ς) ∧
      Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) ∧
      (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).variance = τ) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by
  constructor
  · rintro ⟨c1, hc1, hc1μ, hκ1⟩ M
    set M' := max M 0 with hM'
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hη : 0 < mu - 1 / (1 + c1) := by linarith
    have hX : 0 < (1 - kappa c1) / (M' + 1 - kappa c1) := div_pos (by linarith) (by linarith)
    refine ⟨(mu - 1 / (1 + c1)) ^ 2 * ((1 - kappa c1) / (M' + 1 - kappa c1)),
      mul_pos (pow_pos hη 2) hX, fun τ hτ => ?_⟩
    intro G
    obtain ⟨⟨ς1, hς1, hA3⟩, hvar, hvareq⟩ := hreg τ hτ.1
    have hsm : G.variance / (G.mu - 1 / (1 + c1)) ^ 2 <
        (1 - G.kappa c1) / (M' + 1 - G.kappa c1) := by
      rw [hvareq, div_lt_iff₀ (pow_pos hη 2)]
      have := hτ.2
      show τ < (1 - kappa c1) / (M' + 1 - kappa c1) * (mu - 1 / (1 + c1)) ^ 2
      linarith
    have hWl := w_large G (hA3 (ς1 / 2) ⟨by linarith, by linarith⟩) hvar c1 hc1μ hκ1 M' hM'0 hsm
    obtain ⟨chat, -, hmaxW, hT⟩ := ReputationExit.SPLAux.main G hκ ς1 hς1 hA3
    have hlt : M < Wv G chat :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hWl (hmaxW c1 hc1))
    exact eventually_to_Ioo (hT.eventually (lt_mem_nhds hlt))
  · intro hnodet ε hε
    obtain ⟨d, hd, hgap⟩ := kgap cmax kappa mu hκ.1 hnodet hε
    have hX : 0 < ε / (1 + ε) := div_pos hε (by linarith)
    refine ⟨d ^ 2 * (ε / (1 + ε)), mul_pos (pow_pos hd 2) hX, fun τ hτ => ?_⟩
    intro G
    obtain ⟨⟨ς1, hς1, hA3⟩, hvar, hvareq⟩ := hreg τ hτ.1
    have hV : G.variance / d ^ 2 < ε / (1 + ε) := by
      rw [hvareq, div_lt_iff₀ (pow_pos hd 2)]
      have := hτ.2
      linarith
    have hWs := w_small G hκ (hA3 (ς1 / 2) ⟨by linarith, by linarith⟩) hvar hnodet hε hd hgap hV
    obtain ⟨chat, hchat, -, hT⟩ := ReputationExit.SPLAux.main G hκ ς1 hς1 hA3
    exact eventually_to_Ioo (hT.eventually (gt_mem_nhds (hWs chat hchat)))

end ReputationExit.SPGAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (P : ℝ → ℝ → ℝ)
    (hreg : ∀ τ > 0,
      (∃ ς1 > 0, ∀ ς ∈ Set.Ioo 0 ς1,
        (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).Assumption3 ς) ∧
      Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) ∧
      (⟨cmax, hcmax, kappa, mu, P τ, q⟩ : RegimeGame).variance = τ) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) :=
  ReputationExit.SPGAux.main cmax hcmax kappa q mu hκ P hreg
