-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveDiagonalBarrierValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:49:48.021967+00:00
-- url     : https://prove2.me/submissions/253e8200-8231-4abf-a3cb-bf99b5e11b50

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_03.hex_d9.Thm_Renaud2019_Parisian_Bridges_expectedReflectedRecordWeight
import Theorems.hex_86.hex_74.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixExitWeights
import Theorems.hex_63.hex_af.Thm_Renaud2019_Parisian_Bridges_barrierCashInLevels
import Theorems.hex_51.hex_e6.Thm_Renaud2019_Parisian_Bridges_geometricRecordIntegralSandwich
import Theorems.hex_a4.hex_56.Thm_Renaud2019_Parisian_Bridges_barrierRatioDerivativeSqueeze
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 < b)
    (hP : IsParisianPolicy L b (barrierStrategy L b b))
    (Z : ℝ → ℝ) (hZ : ∀ x, 0 < Z x) (g : ℝ) (hg : 0 < g) (hD : HasDerivAt Z g b)
    (hE : ∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a = ENNReal.ofReal (Z x/Z a)) :
    occupationPolicyValue L p q b (barrierStrategy L b b) = ENNReal.ofReal (Z b/g) := by
  let K (z y : ℝ) : ℝ≥0∞ := ∫⁻ ω,
    let T := firstUp L 0 y ω
    if T < ⊤ then ENNReal.ofReal
      (Real.exp (-q*T.toReal-p*(negativeOccupation
        (riskProcess L z (barrierStrategy L z b)) T.toNNReal ω).toReal))
    else 0 ∂P
  obtain ⟨hAnti,hInt⟩ := Bridges.barrierCashInLevels L p q b b hp hq le_rfl hP
  change AntitoneOn (K b) (Ici 0) at hAnti
  change occupationPolicyValue L p q b (barrierStrategy L b b) = ∫⁻ y in Ioi (0 : ℝ), K b (b-b+y) at hInt
  simp only [sub_self,zero_add] at hInt
  rw [hInt]
  apply Bridges.barrierRatioDerivativeSqueeze Z b g hb hg hD
  intro s hs hL' hR'
  have H := Bridges.reflectedPrefixExitWeights L p q b hp hq
  have H0 : K b 0 = 1 := by
    have H0 := H.2 b le_rfl
    change K b (b-b) = killedUpValue L p q b b at H0
    simpa [hE b b le_rfl hb.le, (hZ b).ne'] using H0
  have H1 := H.1 s hs.1.le
  change killedUpValue L p q (b-s) b ≤ K b s ∧ K b s ≤ killedUpValue L p q b (b+s) at H1
  let α := Z (b-s) / Z b
  let β := Z b / Z (b+s)
  rw [hE (b-s) b (by linarith [hs.1]) hb.le, hE b (b+s) (by linarith [hs.1]) (by linarith [hs.1])] at H1
  have hα : 0 ≤ α := div_nonneg (hZ _).le (hZ _).le
  have hβ : 0 ≤ β := div_nonneg (hZ _).le (hZ _).le
  have hα1 : α < 1 := (div_lt_one (hZ _)).mpr hL'
  have hβ1 : β < 1 := (div_lt_one (hZ _)).mpr hR'
  have hpow (n : ℕ) : K b ((n:ℝ)*s) = (K b s)^n := by
    induction n with
    | zero => simpa using H0
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs.1.le
      have hh := Bridges.expectedReflectedRecordWeight L hL p q b b ((n:ℝ)*s) s le_rfl
        (by simpa using hn) hs.1.le
      change K b ((n:ℝ)*s+s) = K b ((n:ℝ)*s)*K b s at hh
      simpa only [Nat.cast_succ,add_mul,one_mul,pow_succ,ih] using hh
  have hLo (n : ℕ) : ENNReal.ofReal (α^(n+1)) ≤ K b ((n+1 : ℝ)*s) := by
    rw [ENNReal.ofReal_pow hα,←Nat.cast_succ,hpow]
    exact pow_le_pow_left' H1.1 _
  have hHi (n : ℕ) : K b ((n:ℝ)*s) ≤ ENNReal.ofReal (β^n) := by
    rw [hpow,ENNReal.ofReal_pow hβ]
    exact pow_le_pow_left' H1.2 _
  have H' := Bridges.geometricRecordIntegralSandwich (K b) hAnti s α β hs.1 hα hα1 hβ hβ1 hLo hHi
  have hEqL : s*α/(1-α) = s*Z (b-s)/(Z b-Z (b-s)) := by
    dsimp [α]
    field_simp [(hZ b).ne', (sub_pos.mpr hL').ne']
  have hEqR : s/(1-β) = s*Z (b+s)/(Z (b+s)-Z b) := by
    dsimp [β]
    field_simp [(hZ (b+s)).ne', (sub_pos.mpr hR').ne']
  simpa only [hEqL,hEqR] using H'
