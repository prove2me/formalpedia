-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_6_noGaussian_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:33:47.136109+00:00
-- url     : https://prove2.me/submissions/b16da658-07ea-4ddc-bd23-5926226ff1da

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Theorems.hex_44.hex_5e.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_eq_scaled_dual_creeping
import Theorems.hex_89.hex_7b.Thm_Kyprianou_Ch07_exercise7_6_SpectrallyNegativeNoDownCreeping
import Theorems.hex_dc.hex_60.Thm_Kyprianou_Ch08_StageB_source_spectrally_negative_real_levy_version
import Theorems.hex_8f.hex_aa.Thm_Kyprianou_Ch06_realLevyProcess_div_const
import Theorems.hex_ec.hex_bf.Thm_Kyprianou_Ch06_realLevyTriplet_zero_gaussian_div_pos


set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch05 Kyprianou.Ch06

theorem solution : exercise8_6_noGaussian_v3 := by
  intro Ω mΩ P hP D ψ W hψ hW x hx hgauss
  have ha : 0 < -x := neg_pos.mpr hx
  obtain ⟨X, hp, hX, hTraw⟩ := source_spectrally_negative_real_levy_version P D ψ hψ
  have hvariance : D.triplet.gaussianVariance = 0 := by
    have he := D.gaussianVarianceMatch
    rw [hgauss, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    exact_mod_cast he.symm
  rw [hvariance] at hTraw
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => X t ω / (-x)
  let nu := D.triplet.levyMeasure.map (fun z : ℝ => z / (-x))
  have hpath : ∀ᵐ ω ∂P, ∀ t, Y t ω = D.X t ω / (-x) := by
    filter_upwards [hp] with ω hω t using congrArg (fun y : ℝ => y / (-x)) (hω t)
  have hY : IsRealLevyProcess P Y := realLevyProcess_div_const P X hX (-x)
  obtain ⟨b, hT⟩ := realLevyTriplet_zero_gaussian_div_pos P X D.triplet.drift
    D.triplet.levyMeasure hTraw (-x) ha
  have hnu : nu (Ioi 0) = 0 := by
    change (D.triplet.levyMeasure.map (fun z : ℝ => z / (-x))) (Ioi 0) = 0
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    have hpre : (fun z : ℝ => z / (-x)) ⁻¹' Ioi 0 = Ioi 0 := by
      ext z
      exact div_pos_iff_of_pos_right ha
    rw [hpre]
    exact measure_mono_null (Ioi_subset_Ici_self) D.negativeJumps
  let Ψ : ℝ → ℂ := fun ξ => -
    (Complex.I * (↑(b * ξ) : ℂ) - ((((((0 : ℝ≥0) : ℝ) * ξ ^ 2) / 2 : ℝ)) : ℂ) +
      ∫ z, (Complex.exp (Complex.I * (↑(ξ * z) : ℂ)) - 1 -
        (if |z| < 1 then Complex.I * (↑(ξ * z) : ℂ) else 0)) ∂nu)
  have hΨ (t : ℝ≥0) (ξ : ℝ) :
      (∫ ω, Complex.exp (Complex.I * (↑(ξ * Y t ω) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ ξ) := by
    simpa only [Ψ, neg_mul_neg] using hT.2.2.2 t ξ
  have hmono : ¬ ∀ᵐ ω ∂P, Monotone (fun t => -Y t ω) := by
    intro h
    apply D.excludesNegativeSubordinator
    filter_upwards [h, hpath] with ω hm he
    intro s t hst
    have hlet := hm hst
    change -Y s ω ≤ -Y t ω at hlet
    rw [he, he, neg_le_neg_iff] at hlet
    exact (div_le_div_iff_of_pos_right (neg_pos.mpr hx)).mp hlet
  have hn := Kyprianou.Ch07.exercise7_6_SpectrallyNegativeNoDownCreeping
      P Y b 0 nu Ψ hY hT hΨ rfl hnu hmono
  let death : Ω → WithTop ℝ≥0 := fun _ => ⊤
  have hz : creepingProbability P (fun t ω => -Y t ω) death 1 = 0 :=
    le_antisymm (le_of_not_gt hn) ENNReal.toReal_nonneg
  rw [lower_passage_contact_eq_scaled_dual_creeping P D.X x hx]
  have hset :
      {ω | PassageFinite (fun t ω => -(D.X t ω / (-x))) death 1 ω ∧
        Kyprianou.Ch05.passageOvershoot (fun t ω => -(D.X t ω / (-x))) death 1 ω = 0}
        =ᵐ[P]
      {ω | PassageFinite (fun t ω => -Y t ω) death 1 ω ∧
        Kyprianou.Ch05.passageOvershoot (fun t ω => -Y t ω) death 1 ω = 0} := by
    filter_upwards [hpath] with ω he
    have htime : strictUpcrossing (fun t ω => -(D.X t ω / (-x))) death 1 ω =
        strictUpcrossing (fun t ω => -Y t ω) death 1 ω := by
      unfold strictUpcrossing
      apply congrArg (fun S : Set ℝ≥0 => sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S))
      ext t
      simp only [mem_ofPred_eq, he]
    apply propext
    change
      (PassageFinite (fun t ω => -(D.X t ω / (-x))) death 1 ω ∧
        Kyprianou.Ch05.passageOvershoot (fun t ω => -(D.X t ω / (-x))) death 1 ω = 0) ↔
      (PassageFinite (fun t ω => -Y t ω) death 1 ω ∧
        Kyprianou.Ch05.passageOvershoot (fun t ω => -Y t ω) death 1 ω = 0)
    simp only [PassageFinite, Kyprianou.Ch05.passageOvershoot, passageFiniteTime,
      htime, he]
  change (P {ω | PassageFinite (fun t ω => -(D.X t ω / (-x))) death 1 ω ∧
    Kyprianou.Ch05.passageOvershoot (fun t ω => -(D.X t ω / (-x))) death 1 ω = 0}).toReal = 0
  rw [measure_congr hset]
  exact hz

