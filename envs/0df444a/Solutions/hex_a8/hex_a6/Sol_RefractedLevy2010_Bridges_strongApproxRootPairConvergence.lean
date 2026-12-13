-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strongApproxRootPairConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:23.216932+00:00
-- url     : https://prove2.me/submissions/5b606708-8a4e-4325-b96a-e3862df95114

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_5c.hex_3c.Thm_RefractedLevy2010_Bridges_levyExponentUOCPositiveTail
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_c1.hex_39.Thm_RefractedLevy2010_Bridges_scalePointwiseFromExponentLimit
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_70.hex_d8.Thm_RefractedLevy2010_Bridges_spatialMonotoneScaleLocalUniform

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ) (q : ℝ) (hq : 0 < q)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r)
    (pn rn : ℕ → ℝ) (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ-δ*θ) q (rn n)) :
    Tendsto pn atTop (𝓝 p) ∧ Tendsto rn atTop (𝓝 r) ∧ 0 < p ∧ p < r ∧
    ∃ s : ℝ, 0 ≤ s ∧ s < r ∧ q < X.ψ s ∧ (∀ᶠ n in atTop, q < (Xn n).ψ s) ∧
      Tendsto (fun n => (Xn n).ψ s) atTop (𝓝 (X.ψ s)) := by
  classical
  obtain ⟨Y,hY,hsY,hνY,hψY,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  choose Yn hYn hsYn hνYn hψYn hdYn using
    (fun n => Bridges.subtractDeterministicDrift (Xn n) δ)
  have hYub : ¬ Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hsY,hνY] using hUBV
  have hYnBV (n : ℕ) : (Yn n).BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hsYn n,hνYn n] using (hA.1 n).1
  have hDX (n : ℕ) : 0 < (Xn n).drift :=
    (hA.1 n).2.1.trans ((hA.1 n).2.2 (hA.1 n).1)
  have hDY (n : ℕ) : 0 < (Yn n).drift := by
    rw [hdYn n]
    exact sub_pos.mpr ((hA.1 n).2.2 (hA.1 n).1)
  have hXpos : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => hUBV h.1
  have hYpos : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun h => hYub h.1
  have hXnpos (n : ℕ) : ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0) :=
    fun h => (hDX n).not_ge h.2
  have hYnpos (n : ℕ) : ¬ ((Yn n).BoundedVariation ∧ (Yn n).drift ≤ 0) :=
    fun h => (hDY n).not_ge h.2
  have hYA : UniformOnCompacts P (fun n => (Yn n).X) Y.X := by
    intro T
    filter_upwards [hA.2.1 T] with ω hω
    intro ε hε
    obtain ⟨N,hN⟩ := hω ε hε
    refine ⟨N,fun n hn t ht => ?_⟩
    simpa only [hYn n t ω,hY t ω,sub_sub_sub_cancel_right] using hN n hn t ht
  obtain ⟨hRX,hLX⟩ := Bridges.levyExponentUOCPositiveTail X 𝓕n Xn hXpos hXnpos hA.2.1
  obtain ⟨hRY,hLY⟩ := Bridges.levyExponentUOCPositiveTail Y 𝓕n Yn hYpos hYnpos hYA
  have hDom := Bridges.scalePairRootDomains X δ q hδ hq.le
  have hDomn (n : ℕ) := Bridges.scalePairRootDomains (Xn n) δ q (hA.1 n).2 hq.le
  have hp' : Phi X.ψ q = p := hp.csSup_eq
  have hr' : Phi (fun θ => X.ψ θ-δ*θ) q = r := hr.csSup_eq
  have hpn' (n : ℕ) : Phi (Xn n).ψ q = pn n := (hpn n).csSup_eq
  have hrn' (n : ℕ) : Phi (fun θ => (Xn n).ψ θ-δ*θ) q = rn n := (hrn n).csSup_eq
  have hpT := hRX q hq
  have hrT := hRY q hq
  have hE : Y.ψ = fun θ => X.ψ θ-δ*θ := funext hψY
  have hEn (n : ℕ) : (Yn n).ψ = fun θ => (Xn n).ψ θ-δ*θ := funext (hψYn n)
  simp only [hE,hEn,hr',hrn'] at hrT
  have hpT : Tendsto pn atTop (𝓝 p) := by simpa only [hpn',hp'] using hpT
  have hrT : Tendsto rn atTop (𝓝 r) := hrT
  have hpr := hDom.2.2 hq
  rw [hp',hr'] at hpr
  refine ⟨hpT,hrT,hpr.1,hpr.2,?_⟩
  let s := (p+r)/2
  have hs : p < s := by dsimp [s]; linarith [hpr.2]
  have hsr : s < r := by dsimp [s]; linarith [hpr.2]
  have hs0 : 0 ≤ s := hpr.1.le.trans hs.le
  have hqS : q < X.ψ s := (hDom.1.2 s hs0).1 (hp'.symm ▸ hs)
  have hnS : ∀ᶠ n in atTop, q < (Xn n).ψ s := by
    filter_upwards [(tendsto_order.mp hpT).2 s hs] with n hn
    exact ((hDomn n).1.2 s hs0).1 ((hpn' n).symm ▸ hn)
  exact ⟨s,hs0,hsr,hqS,hnS,hLX s hs0 (hq.trans hqS)⟩
