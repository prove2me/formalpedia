-- Prove2me | solution 1 for ReputationExit.regime_patience_extremal_actions_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:54:42.749584+00:00
-- url     : https://prove2.me/submissions/47aeed4e-98b5-44fe-b35b-c8f6c0880718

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
import Theorems.hex_99.hex_23.Thm_ReputationExit_regime_patience_effect
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
import Theorems.hex_54.hex_c4.Thm_ReputationExit_proposition_5_v2_regular
import Theorems.hex_e3.hex_43.Thm_ReputationExit_static_zero_cost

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



namespace ReputationExit.RPMAux

open ReputationExit ReputationExit.FN22CAux ReputationExit.CSN1Aux MeasureTheory Set Filter Topology

theorem greatest_le {S T : Set ℝ} (h : StrongSetLE S T) {s t : ℝ} (hs : IsGreatest S s)
    (ht : IsGreatest T t) : s ≤ t := by
  have := ht.2 (h s hs.1 t ht.1).2
  exact le_trans le_sup_left this

theorem least_le {S T : Set ℝ} (h : StrongSetLE S T) {s t : ℝ} (hs : IsLeast S s)
    (ht : IsLeast T t) : s ≤ t := by
  have := hs.2 (h s hs.1 t ht.1).1
  exact le_trans this inf_le_right

/-- On a band of costs where the cutoff equilibrium is unique, the equilibrium survival
probability is a continuous function of the cost. -/
theorem band_surv (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA : G.Assumption3 ς) (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    {clo chi : ℝ} (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hdom : ∀ c ∈ Icc clo chi, (∀ x < -1, c / (1 + c) < G.condCdfTheta ς x 0) ∧
      (∀ x, 2 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)))
    (huniq : ∀ c ∈ Icc clo chi, ∃ xs : ℝ, ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
      π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff xs).1) :
    ∃ Sc : ℝ → ℝ, ContinuousOn Sc (Icc clo chi) ∧ (∀ c, 0 ≤ Sc c ∧ Sc c < 1) ∧
      ∀ c ∈ Icc clo chi, ∀ {C : Set ℝ} (d : C), (d : ℝ) = c →
        ∀ π ∈ G.nash ς (PMF.pure d), G.survivalProb ς π.1 = Sc c := by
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
  set Fp : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hFp
  have hFc : Continuous Fp := tail_cont G.p hpc hpi
  refine ⟨fun c => Fp (θh (xr c)), (hFc.comp hθhc).comp_continuousOn hxrc,
    fun c => ⟨integral_nonneg fun θ => (hppos θ).le, tail_lt_one G.p hpc hppos hpi hp1 _⟩, ?_⟩
  intro c hc C d hd π hπ
  obtain ⟨xs, hxs⟩ := huniq c hc
  have hxs' : xr c = xs := by
    have hn := root_nash G hς hA θh hθh (⟨c, rfl⟩ : ({c} : Set ℝ)) (by linarith [hc.1])
      (xr c) (by rw [hΦg]; exact hxr c hc)
    have hs := ReputationExit.nash_survives_IDSDS G ς (⟨c, rfl⟩ : ({c} : Set ℝ)) _ hn
    exact cutoff_ae_inj G hς hA (hxs _ hs)
  have hS := (ReputationExit.cutoff_survival_threshold G hς hA hvar (xr c) (θh (xr c))
    (hθh (xr c)) one_pos).1
  rw [tail_eq G.p hpi hp1] at hS
  have hu : ∀ π' : AttackProfile, G.SurvivesIDSDS ς d π' →
      π'.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xr c)).1 := by
    intro π' hπ'; rw [hxs']; rw [hd] at hπ'; exact hxs π' hπ'
  rw [(ReputationExit.nash_survival_eq_cutoff G hς hA d (xr c) hu π hπ).2, hS]

theorem main (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1)
    (hκc : ContinuousOn G.kappa (Set.Icc clo chi)) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)) ∧
        IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ))) ∧
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) := by
  obtain ⟨ς5, hς5, H5⟩ := proposition_5_v2_regular G hLip hdiff clo chi hclo hchi
  obtain ⟨ςp, hςp, HP⟩ := regime_patience_effect G hLip hdiff hvar clo chi hclo hchi hκ
  by_cases hex : ∃ ς', G.Assumption3 ς'
  swap
  · exact ⟨1, one_pos, fun ς _ hA => absurd ⟨ς, hA⟩ hex⟩
  obtain ⟨ς', hA'⟩ := hex
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ := hA'
  obtain ⟨ςb, hςb, Hdom⟩ := signal_dominance_small_noise G hqc hpc hqpos hppos hqb hpb hqi hq1
    hpi hclo hchi
  refine ⟨min ς5 (min ςp ςb), lt_min hς5 (lt_min hςp hςb), fun ς hς hA => ?_⟩
  have hς5' : ς ∈ Ioo 0 ς5 := ⟨hς.1, lt_of_lt_of_le hς.2 (min_le_left _ _)⟩
  have hςp' : ς ∈ Ioo 0 ςp :=
    ⟨hς.1, lt_of_lt_of_le hς.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hςb' : ς ∈ Ioo 0 ςb :=
    ⟨hς.1, lt_of_lt_of_le hς.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hςpos : 0 < ς := hς.1
  have hA2 := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmu, -⟩ := hA2
  obtain ⟨xstar, θstar, hP, -, -⟩ := H5 ς hς5' hA
  obtain ⟨Sc, hScc, hSc01, hScs⟩ := band_surv G hςpos hA hvar hclo hchi
    (fun c hc => Hdom ς hςb' hA c hc) (fun c hc => ⟨xstar c, (hP c hc).2⟩)
  have h0 : (0 : ℝ) ∈ ({0} ∪ Set.Icc clo chi : Set ℝ) := Or.inl rfl
  have hCsub : ({0} ∪ Set.Icc clo chi : Set ℝ) ⊆ Set.Icc 0 chi := by
    rintro x (hx | ⟨h1, h2⟩)
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, h2⟩
  let S0 : ℝ := ∫ θ in Ici 1, G.p θ
  let Sv : ℝ → ℝ := fun c => if c = 0 then S0 else Sc c
  have hS0b : 0 ≤ S0 ∧ S0 < 1 :=
    ⟨integral_nonneg fun θ => (hppos θ).le, tail_lt_one G.p hpc hppos hpi hp1 1⟩
  have hSvb : ∀ c, 0 ≤ Sv c ∧ Sv c < 1 := by
    intro c
    by_cases h : c = 0
    · simp only [Sv, h, if_true]; exact hS0b
    · simp only [Sv, h, if_false]; exact hSc01 c
  have hsurv : ∀ c : ({0} ∪ Set.Icc clo chi : Set ℝ), ∀ π ∈ G.nash ς (PMF.pure c),
      G.survivalProb ς π.1 = Sv c := by
    intro c π hπ
    rcases c.2 with hc | hc
    · have hc0 : (c : ℝ) = 0 := Set.mem_singleton_iff.1 hc
      have hceq : c = ⟨0, h0⟩ := Subtype.ext hc0
      rw [hceq] at hπ
      have := (static_zero_cost G hςpos hA h0 π hπ hvar (η := (1 - G.mu) / 2)
        (by linarith [hmu.2]) (by linarith [hmu.2])).2.2.1
      rw [this]
      exact (if_pos hc0).symm
    · have hc0 : (c : ℝ) ≠ 0 := ne_of_gt (by linarith [hc.1])
      rw [hScs c hc c rfl π hπ]
      exact (if_neg hc0).symm
  let V : ℝ → ℝ → ℝ := fun δ c => Sv c * (1 - G.kappa c) / (1 - δ * Sv c)
  have hlr : ∀ δ, ∀ c : (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).C,
      (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).lowerResp δ c = V δ c := by
    intro δ c
    have hall : ∀ π ∈ (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).resp (PMF.pure c),
        (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).repeatedValue δ π c = V δ c := by
      intro π hπ
      show G.survivalProb ς π.1 * (1 - G.kappa c) / (1 - δ * G.survivalProb ς π.1) =
        Sv c * (1 - G.kappa c) / (1 - δ * Sv c)
      rw [hsurv c π hπ]
    obtain ⟨π, hπ⟩ := regime_nash_nonempty G hςpos hA hCsub (PMF.pure c)
    have hbdd : BddBelow ((fun π => (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).repeatedValue δ π c) ''
        (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).resp (PMF.pure c)) := by
      refine ⟨V δ c, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (hall π' hπ').ge
    apply le_antisymm
    · exact (csInf_le hbdd ⟨π, hπ, rfl⟩).trans (hall π hπ).le
    · exact le_csInf ⟨_, π, hπ, rfl⟩ (by rintro _ ⟨π', hπ', rfl⟩; exact (hall π' hπ').ge)
  have hVc : ∀ δ ∈ Ioo (0 : ℝ) 1, ContinuousOn (V δ) ({0} ∪ Set.Icc clo chi) := by
    intro δ hδ
    refine ContinuousOn.union_of_isClosed (continuousOn_singleton _ _) ?_ isClosed_singleton
      isClosed_Icc
    have hW : ContinuousOn (fun c => Sc c * (1 - G.kappa c) / (1 - δ * Sc c)) (Icc clo chi) :=
      (hScc.mul (continuousOn_const.sub hκc)).div
        (continuousOn_const.sub (continuousOn_const.mul hScc))
        (fun c _ => (by nlinarith [hSc01 c, hδ.1, hδ.2] : (0 : ℝ) < 1 - δ * Sc c).ne')
    refine hW.congr (fun c hc => ?_)
    have hc0 : c ≠ 0 := ne_of_gt (by linarith [hc.1])
    simp only [V, Sv, hc0, if_false]
  have hCc : IsCompact ({0} ∪ Set.Icc clo chi : Set ℝ) := isCompact_singleton.union isCompact_Icc
  have hset : ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ cm ∈ ({0} ∪ Set.Icc clo chi : Set ℝ),
      (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).stackelbergSet δ =
        ({0} ∪ Set.Icc clo chi : Set ℝ) ∩ V δ ⁻¹' {V δ cm} := by
    intro δ hδ
    obtain ⟨cm, hcm, hmax⟩ := hCc.exists_isMaxOn ⟨0, h0⟩ (hVc δ hδ)
    refine ⟨cm, hcm, ?_⟩
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c.2, ?_⟩
      have h1 := hc ⟨cm, (hcm : cm ∈ (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).C)⟩
      rw [hlr, hlr] at h1
      have h2 : V δ c ≤ V δ cm := hmax c.2
      show V δ c = V δ cm
      exact le_antisymm h2 h1
    · rintro ⟨hx, hxv⟩
      have hxv' : V δ x = V δ cm := hxv
      refine ⟨⟨x, (hx : x ∈ (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).C)⟩, fun d => ?_, rfl⟩
      rw [hlr, hlr]
      exact (hmax d.2).trans hxv'.symm.le
  have hext : ∀ δ ∈ Ioo (0 : ℝ) 1,
      IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).stackelbergSet δ)
        (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).stackelbergSet δ)) ∧
      IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).stackelbergSet δ)
        (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).stackelbergSet δ)) := by
    intro δ hδ
    obtain ⟨cm, hcm, hm⟩ := hset δ hδ
    rw [hm]
    have hcl : IsClosed (({0} ∪ Set.Icc clo chi : Set ℝ) ∩ V δ ⁻¹' {V δ cm}) :=
      (hVc δ hδ).preimage_isClosed_of_isClosed hCc.isClosed isClosed_singleton
    have hcpt : IsCompact (({0} ∪ Set.Icc clo chi : Set ℝ) ∩ V δ ⁻¹' {V δ cm}) :=
      hCc.of_isClosed_subset hcl inter_subset_left
    have hne : (({0} ∪ Set.Icc clo chi : Set ℝ) ∩ V δ ⁻¹' {V δ cm}).Nonempty :=
      ⟨cm, hcm, rfl⟩
    exact ⟨hcpt.isGreatest_sSup hne, hcpt.isLeast_sInf hne⟩
  refine ⟨hext, fun δ₁ h₁ δ₂ h₂ hle => ?_⟩
  have hS := HP ς hςp' hA δ₁ h₁ δ₂ h₂ hle
  exact ⟨greatest_le hS (hext δ₁ h₁).1 (hext δ₂ h₂).1, least_le hS (hext δ₁ h₁).2 (hext δ₂ h₂).2⟩

end ReputationExit.RPMAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1)
    (hκc : ContinuousOn G.kappa (Set.Icc clo chi)) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)) ∧
        IsLeast ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ)
          (sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ))) ∧
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sSup ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) ∧
        sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁) ≤
          sInf ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) :=
  ReputationExit.RPMAux.main G hLip hdiff hvar clo chi hclo hchi hκ hκc
