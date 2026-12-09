-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.reflectedPrefixExitWeights
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:22:21.546695+00:00
-- url     : https://prove2.me/submissions/6884296a-8d4c-4b71-ae8f-4497f7360019

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_39.hex_bb.Thm_Renaud2019_Parisian_Bridges_occupationDiscountOrder
import Theorems.hex_ae.hex_4a.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixComparison
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let K (z y : ℝ) := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L z (barrierStrategy L z b)) T.toNNReal ω).toReal))
      else 0 ∂P
    (∀ a ≥ 0, killedUpValue L p q (b-a) b ≤ K b a ∧ K b a ≤ killedUpValue L p q b (b+a)) ∧
    ∀ x ≤ b, K x (b-x) = killedUpValue L p q x b := by
  dsimp only
  have H := Bridges.reflectedPrefixComparison L b
  have he (x a : ℝ) (hxa : x ≤ a) : firstUp L x a = firstUp L 0 (a-x) := by
    funext ω
    simp [firstUp,hxa,sub_nonneg.mpr hxa]
  constructor
  · intro a ha
    rw [killedUpValue,killedUpValue,he (b-a) b (by linarith),he b (b+a) (by linarith),
      show b-(b-a)=a by ring,show b+a-b=a by ring]
    constructor <;> apply lintegral_mono <;> intro ω
    · by_cases hf : firstUp L 0 a ω = ⊤
      · simp [hf]
      · simp only [hf,if_false,if_pos (lt_top_iff_ne_top.mpr hf)]
        let t := (firstUp L 0 a ω).toNNReal
        have hT : (t:ℝ≥0∞) = firstUp L 0 a ω := ENNReal.coe_toNNReal hf
        have h := Bridges.occupationDiscountOrder (riskProcess L b (barrierStrategy L b b))
          (fun u ξ => b-a+L.X u ξ) ω p q hp hq t t le_rfl (fun u hu => (H.1 a ha ω t hT u hu).1)
        simpa only [t,ENNReal.coe_toNNReal_eq_toReal] using h
    · by_cases hf : firstUp L 0 a ω = ⊤
      · simp [hf]
      · simp only [hf,if_false,if_pos (lt_top_iff_ne_top.mpr hf)]
        let t := (firstUp L 0 a ω).toNNReal
        have hT : (t:ℝ≥0∞) = firstUp L 0 a ω := ENNReal.coe_toNNReal hf
        have h := Bridges.occupationDiscountOrder (fun u ξ => b+L.X u ξ)
          (riskProcess L b (barrierStrategy L b b)) ω p q hp hq t t le_rfl
          (fun u hu => (H.1 a ha ω t hT u hu).2)
        simpa only [t,ENNReal.coe_toNNReal_eq_toReal] using h
  · intro x hx
    rw [killedUpValue,he x b hx]
    apply lintegral_congr
    intro ω
    by_cases hf : firstUp L 0 (b-x) ω = ⊤
    · simp [hf]
    · simp only [hf,if_false,if_pos (lt_top_iff_ne_top.mpr hf)]
      let t := (firstUp L 0 (b-x) ω).toNNReal
      have hT : (t:ℝ≥0∞) = firstUp L 0 (b-x) ω := ENNReal.coe_toNNReal hf
      have h1 := Bridges.occupationDiscountOrder (fun u ξ => x+L.X u ξ)
        (riskProcess L x (barrierStrategy L x b)) ω p q hp hq t t le_rfl
        (fun u hu => (H.2 x hx ω t hT u hu).le)
      have h2 := Bridges.occupationDiscountOrder (riskProcess L x (barrierStrategy L x b))
        (fun u ξ => x+L.X u ξ) ω p q hp hq t t le_rfl
        (fun u hu => (H.2 x hx ω t hT u hu).ge)
      simpa only [t,ENNReal.coe_toNNReal_eq_toReal] using le_antisymm h1 h2
