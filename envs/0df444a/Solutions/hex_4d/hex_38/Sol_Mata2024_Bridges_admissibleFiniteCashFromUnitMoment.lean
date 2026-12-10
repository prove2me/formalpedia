-- Prove2me | solution 1 for Mata2024.Bridges.admissibleFiniteCashFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:40:12.502558+00:00
-- url     : https://prove2.me/submissions/7cd50ab4-0f77-4e45-9a73-84caf32b9db8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_f4.hex_b5.Thm_Noba2021_Bridges_finiteHorizonCashBounds
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x : ℝ) (hq : 0 ≤ q) (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0) :
    Integrable (π.L T) P ∧ Integrable (π.R T) P ∧ Integrable (reserve M x π T) P := by
  let c := ENNReal.ofReal (Real.exp (-q*(T:ℝ)))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hmR : Measurable (π.R T) := (hπ.1.2.1 T).mono (F.le T) le_rfl
  have hmL : Measurable (π.L T) := (hπ.1.1 T).mono (F.le T) le_rfl
  have hnonR : 0 ≤ᵐ[P] π.R T := hπ.1.2.2.mono fun ω ho => ho.2.2.2.1.trans (ho.2.1 bot_le)
  have hnonL : 0 ≤ᵐ[P] π.L T := hπ.1.2.2.mono fun ω ho => ho.2.2.1.trans (ho.1 bot_le)
  have hCash : ∀ᵐ ω ∂P, c*ENNReal.ofReal (π.R T ω) ≤
      discountedIntegral q (fun t => π.R t ω) := by
    filter_upwards [hπ.1.2.2] with ω ho
    have H := (Noba2021.Bridges.finiteHorizonCashBounds (fun t => π.R t ω)
      ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2 q hq T).1
    exact H.trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hR : Integrable (π.R T) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmR.aestronglyMeasurable hnonR).mp
    intro ht
    have hh := lintegral_mono_ae hCash
    rw [lintegral_const_mul c hmR.ennreal_ofReal,ht,ENNReal.mul_top hc] at hh
    exact hπ.2.2.ne (top_le_iff.mp hh)
  have hX := Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM T
  have hsum : Integrable (fun ω => x+M.X T ω+π.R T ω) P :=
    ((integrable_const x).add hX).add hR
  have hL : Integrable (π.L T) P := by
    apply hsum.mono' hmL.aestronglyMeasurable
    filter_upwards [hnonL,hπ.2.1] with ω ho hp
    rw [Real.norm_eq_abs,abs_of_nonneg ho]
    have hh := hp T
    unfold reserve at hh
    linarith
  exact ⟨hL,hR,(((integrable_const x).add hX).sub hL).add hR⟩
