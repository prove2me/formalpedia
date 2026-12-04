-- Prove2me | solution 1 for PositivityTheory.ThKF0.RealL.delta_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:55.263331+00:00
-- url     : https://prove2.me/submissions/e9a2f751-aadc-4c5d-93f8-b27b033dd1d1

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_6c.hex_01.Thm_PositivityTheory_ThKF0_RealL_ph_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9e.hex_81.Thm_GlobalTheory_CompanionTheory_DiracComb_exists_div
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
namespace PositivityTheory.ThKF0.RealL
theorem _root_.solution (n : ℕ) (T : SchwartzMap (Fin n → ℝ) ℂ →L[ℂ] ℂ)
    (hT : ∀ (i : Fin n) (c : ℝ) (f g : SchwartzMap (Fin n → ℝ) ℂ), (∀ x, g x = ec (c * x i) * f x) → T g = T f)
    (f : SchwartzMap (Fin n → ℝ) ℂ) (hf : HasCompactSupport (f : (Fin n → ℝ) → ℂ)) (h0 : f 0 = 0) : T f = 0 := by
  obtain ⟨R, hR0, hR⟩ := hf.isCompact.isBounded.subset_ball_lt 0 0
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) R hR0.ne').toContinuousLinearEquiv
  have he : ∀ x, e x = R • x := fun x => rfl
  have he' : ∀ x, e.symm x = R⁻¹ • x := fun x => by
    rw [ContinuousLinearEquiv.symm_apply_eq, he, smul_inv_smul₀ hR0.ne']
  let f₁ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hs : tsupport (f₁ : (Fin n → ℝ) → ℂ) ⊆ Metric.ball 0 1 := by
    intro x hx
    have h1 : e x ∈ tsupport (f : (Fin n → ℝ) → ℂ) :=
      tsupport_comp_subset_preimage (f : (Fin n → ℝ) → ℂ) e.continuous hx
    have h2 := mem_ball_zero_iff.1 (hR h1)
    rw [he, norm_smul, Real.norm_of_nonneg hR0.le] at h2
    exact mem_ball_zero_iff.2 (by nlinarith)
  obtain ⟨g, -, hg⟩ := GlobalTheory.CompanionTheory.DiracComb.exists_div n f₁ hs (by
    show f (e 0) = 0
    rw [map_zero, h0])
  let G := fun i => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm (g i)
  have ht : ∀ i : Fin n, (fun x : Fin n → ℝ => R⁻¹ * x i).HasTemperateGrowth := fun i =>
    (R⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasTemperateGrowth
  have e1 : f = ∑ i, (ph (fun x => R⁻¹ * x i) (G i) - G i) := by
    ext x
    have := hg (e.symm x)
    change f (e (e.symm x)) = _ at this
    rw [e.apply_symm_apply] at this
    rw [this, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_apply, ph_apply (ht i), sub_mul, one_mul, he']
    rfl
  rw [e1, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_sub, hT i R⁻¹ (G i) _ (ph_apply (ht i) _), sub_self]
end PositivityTheory.ThKF0.RealL
