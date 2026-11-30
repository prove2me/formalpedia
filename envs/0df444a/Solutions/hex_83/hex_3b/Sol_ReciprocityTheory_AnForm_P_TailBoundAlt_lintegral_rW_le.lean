-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailBoundAlt.lintegral_rW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:43:16.614798+00:00
-- url     : https://prove2.me/submissions/438ef50b-264f-4426-a303-ba1e79467a53

import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
import Theorems.hex_2e.hex_1b.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_bdry_rW_meas
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt
namespace ReciprocityTheory.AnForm.P.TailBoundAlt
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (L : LocPot X)
    (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ) (W : Fin n → Set X) (hΦ : ∀ i, IsPotential A (Φ i))
    (hΦp : ∀ i, IsPsh A (Φ i)) (hL : IsPotential A L) (hs : IsSection A L s)
    (hsnc : IsSNC A L s m W) (hle : ∀ y, logNormSec L s y ≤ 0) :
    ∫⁻ y in (bdry s)ᶜ, ENNReal.ofReal (rW L s y) ∂maMeasure A Φ ≤
      ENNReal.ofReal (Real.exp 1 * mInt A Φ (fun _ => 1) - 2 * mInt A Φ (logNormSec L s)) := by
  obtain ⟨-, hrm⟩ := bdry_rW_meas A L s hL hs
  have hlm : Measurable (logNormSec L s) := by
    have : logNormSec L s = fun y => (Real.exp 1 - rW L s y) / 2 := by
      funext y; simp only [rW]; ring
    rw [this]
    exact (measurable_const.sub hrm).div_const 2
  obtain ⟨hfin, hint⟩ := maMeasure_thm A Φ hΦ hΦp
  have hlI := logNormIntegrable A L s m W hL hs hsnc Φ hΦ
  have hI : Integrable (logNormSec L s) (maMeasure A Φ) := ((hint _ hlm).1).1 hlI
  have h1 := (hint (fun _ => (1 : ℝ)) measurable_const).2
    (mIntegrableCont A Φ hΦ _ continuous_const)
  have h2 := (hint _ hlm).2 hlI
  have hrI : Integrable (rW L s) (maMeasure A Φ) := (integrable_const _).sub (hI.const_mul 2)
  have hr0 : 0 ≤ᵐ[maMeasure A Φ] rW L s := Filter.Eventually.of_forall fun y =>
    le_trans (Real.exp_pos 1).le (rW_ge L s hle y)
  calc ∫⁻ y in (bdry s)ᶜ, ENNReal.ofReal (rW L s y) ∂maMeasure A Φ
      ≤ ∫⁻ y, ENNReal.ofReal (rW L s y) ∂maMeasure A Φ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, rW L s y ∂maMeasure A Φ) :=
        (ofReal_integral_eq_lintegral_ofReal hrI hr0).symm
    _ = _ := by
        congr 1
        rw [h1, h2]
        have : ∫ y, rW L s y ∂maMeasure A Φ =
            ∫ y, (Real.exp 1 - 2 * logNormSec L s y) ∂maMeasure A Φ := rfl
        rw [this, integral_sub (integrable_const _) (hI.const_mul 2), integral_const_mul,
          integral_const, integral_const, smul_eq_mul, smul_eq_mul]
        ring
end ReciprocityTheory.AnForm.P.TailBoundAlt
