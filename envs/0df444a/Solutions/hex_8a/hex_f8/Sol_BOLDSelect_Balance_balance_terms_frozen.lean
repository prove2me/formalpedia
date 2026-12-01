-- Prove2me | solution 1 for BOLDSelect.Balance.balance_terms_frozen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:00:01.743516+00:00
-- url     : https://prove2.me/submissions/037fabb2-6205-485b-ba6d-407258934549

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_dd.hex_3f.Thm_BOLDSelect_Balance_root_asymptotics
import Theorems.hex_91.hex_27.Thm_BOLDSelect_Balance_rateE_tendsto_zero_of_sub

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (z y : Fin M) (hμy : μ y ∈ Ioo (a y) (b y))
    (p : ℝ) (hp : p ∈ Θ z) (hne : p ≠ μ y) (K : ℕ)
    (hNz : ∀ᶠ n in atTop, N n z = K) (hθz : ∀ᶠ n in atTop, θ n z = p)
    (hθy : ∀ n, θ n y ∈ Θ y) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθyl : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    Tendsto (fun n => rateE Fam z (root Fam (N n) (θ n) z y) (θ n z) /
        rateE Fam y (root Fam (N n) (θ n) z y) (θ n y)) atTop (𝓝 ⊤) ∧
      Tendsto (fun n => rateE Fam y (root Fam (N n) (θ n) y z) (θ n y) /
        rateE Fam z (root Fam (N n) (θ n) y z) (θ n z)) atTop (𝓝 0) := by
  -- the defining equation (10) at each stage where `z` is frozen
  have hspec : ∀ n, θ n z = p → N n z = K →
      (root Fam (N n) (θ n) z y ∈ uIcc (θ n y) p ∧
        (N n y : ℝ) * rateD Fam y (root Fam (N n) (θ n) z y) (θ n y) +
          (K : ℝ) * rateD Fam z (root Fam (N n) (θ n) z y) p = 0) ∧
      (root Fam (N n) (θ n) y z ∈ uIcc (θ n y) p ∧
        (N n y : ℝ) * rateD Fam y (root Fam (N n) (θ n) y z) (θ n y) +
          (K : ℝ) * rateD Fam z (root Fam (N n) (θ n) y z) p = 0) := by
    intro n h1 h2
    have hzΘ : θ n z ∈ Θ z := h1 ▸ hp
    obtain ⟨hiz, hmz⟩ := hΘ.2.1 z _ hzΘ
    obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ (hθy n)
    have dzz : ∀ v ∈ uIcc (θ n z) (θ n y), (v, θ n z) ∈ effDom Fam z := fun v hv =>
      hΘ.2.2 z y _ hzΘ _ (hθy n) v hv
    have dzy : ∀ v ∈ uIcc (θ n z) (θ n y), (v, θ n y) ∈ effDom Fam y := fun v hv =>
      hΘ.2.2 y z _ (hθy n) _ hzΘ v (by rwa [uIcc_comm])
    have dyy : ∀ v ∈ uIcc (θ n y) (θ n z), (v, θ n y) ∈ effDom Fam y := fun v hv =>
      hΘ.2.2 y z _ (hθy n) _ hzΘ v hv
    have dyz : ∀ v ∈ uIcc (θ n y) (θ n z), (v, θ n z) ∈ effDom Fam z := fun v hv =>
      hΘ.2.2 z y _ hzΘ _ (hθy n) v (by rwa [uIcc_comm])
    obtain ⟨m1, e1⟩ := root_spec Fam (N n) (θ n) z y (hFam _ _) hiz hmz (hFam _ _) hiy hmy dzz dzy
    obtain ⟨m2, e2⟩ := root_spec Fam (N n) (θ n) y z (hFam _ _) hiy hmy (hFam _ _) hiz hmz dyy dyz
    rw [h1, h2] at e1 e2
    rw [h1, uIcc_comm] at m1
    rw [h1] at m2
    exact ⟨⟨m1, by linarith⟩, ⟨m2, by linarith⟩⟩
  have hev1 : ∀ᶠ n in atTop, root Fam (N n) (θ n) z y ∈ uIcc (θ n y) p ∧
      (N n y : ℝ) * rateD Fam y (root Fam (N n) (θ n) z y) (θ n y) +
        (K : ℝ) * rateD Fam z (root Fam (N n) (θ n) z y) p = 0 := by
    filter_upwards [hθz, hNz] with n h1 h2 using (hspec n h1 h2).1
  have hev2 : ∀ᶠ n in atTop, root Fam (N n) (θ n) y z ∈ uIcc (θ n y) p ∧
      (N n y : ℝ) * rateD Fam y (root Fam (N n) (θ n) y z) (θ n y) +
        (K : ℝ) * rateD Fam z (root Fam (N n) (θ n) y z) p = 0 := by
    filter_upwards [hθz, hNz] with n h1 h2 using (hspec n h1 h2).2
  obtain ⟨t1, c1, hc1, hl1⟩ := root_asymptotics Fam μ Θ a b hΘ hA1 hA3 z y hμy p (hFam z p) hp
    hne K (fun n => N n y) (fun n => θ n y) _ hθy hNy hθyl hev1
  obtain ⟨t2, c2, hc2, hl2⟩ := root_asymptotics Fam μ Θ a b hΘ hA1 hA3 z y hμy p (hFam z p) hp
    hne K (fun n => N n y) (fun n => θ n y) _ hθy hNy hθyl hev2
  have d1 := rateE_tendsto_zero_of_sub Fam a b hA2 y (μ y) hμy _ _ hθyl t1
  have d2 := rateE_tendsto_zero_of_sub Fam a b hA2 y (μ y) hμy _ _ hθyl t2
  -- lower bounds on the frozen rates, in `[0, ∞]`
  have lowE : ∀ (v c : ℝ), c ≤ (rateI Fam z v p).toReal → ENNReal.ofReal c ≤ rateE Fam z v p := by
    intro v c hc
    by_cases htop : rateI Fam z v p = ⊤
    · unfold rateE; rw [htop]; simp
    · unfold rateE EReal.toENNReal
      rw [if_neg htop]
      exact ENNReal.ofReal_le_ofReal hc
  refine ⟨?_, ?_⟩
  · have hinv : Tendsto (fun n => ENNReal.ofReal c1 *
        (rateE Fam y (root Fam (N n) (θ n) z y) (θ n y))⁻¹) atTop (𝓝 ⊤) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c1) (tendsto_inv_iff.2 d1)
        (Or.inl (by simp))
      rwa [ENNReal.inv_zero, ENNReal.mul_top (by simpa using hc1)] at this
    refine tendsto_nhds_top_mono hinv ?_
    filter_upwards [hl1, hθz] with n hn hz
    rw [hz, div_eq_mul_inv]
    gcongr
    exact lowE _ _ hn
  · have hlim : Tendsto (fun n => rateE Fam y (root Fam (N n) (θ n) y z) (θ n y) /
        ENNReal.ofReal c2) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.div_const d2 (b := ENNReal.ofReal c2) (Or.inr (by simpa using hc2))
      rwa [ENNReal.zero_div] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [hl2, hθz] with n hn hz
    rw [hz]
    gcongr
    exact lowE _ _ hn

