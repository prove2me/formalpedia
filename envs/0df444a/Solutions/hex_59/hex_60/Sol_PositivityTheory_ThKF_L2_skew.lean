-- Prove2me | solution 1 for PositivityTheory.ThKF.L2.skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:19.065775+00:00
-- url     : https://prove2.me/submissions/804c5272-e06c-4a98-bb77-e9569852da12

import Mathlib
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Theorems.hex_dd.hex_52.Thm_PositivityTheory_ThKF_L2_integrableOn_mul
import Theorems.hex_25.hex_85.Thm_PositivityTheory_ThKF_L2_integral_deriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.L2
open MeasureTheory
open scoped ComplexConjugate Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {𝓕 : Set G}
namespace PositivityTheory.ThKF.L2
theorem _root_.solution [SFinite μ] (h : IsFundamentalDomain Γ 𝓕 μ) (γ : Multiplicative ℝ →* G) (hγ : Continuous γ)
    {f f₁ g g₁ : G → ℂ} (cf : Continuous f) (cf₁ : Continuous f₁) (cg : Continuous g) (cg₁ : Continuous g₁)
    (hf : Inv Γ f) (hf₁ : Inv Γ f₁) (hg : Inv Γ g) (hg₁ : Inv Γ g₁)
    (f2 : IntegrableOn (fun x => ‖f x‖ ^ 2) 𝓕 μ) (f₁2 : IntegrableOn (fun x => ‖f₁ x‖ ^ 2) 𝓕 μ)
    (g2 : IntegrableOn (fun x => ‖g x‖ ^ 2) 𝓕 μ) (g₁2 : IntegrableOn (fun x => ‖g₁ x‖ ^ 2) 𝓕 μ)
    (df : ∀ x, HasDerivAt (fun t : ℝ => f (x * γ (Multiplicative.ofAdd t))) (f₁ x) 0)
    (dg : ∀ x, HasDerivAt (fun t : ℝ => g (x * γ (Multiplicative.ofAdd t))) (g₁ x) 0) :
    ∫ x in 𝓕, conj (f₁ x) * g x ∂μ + ∫ x in 𝓕, conj (f x) * g₁ x ∂μ = 0 := by
  have i1 := integrableOn_mul cf₁ cg f₁2 g2
  have i2 := integrableOn_mul cf cg₁ f2 g₁2
  rw [← integral_add i1 i2]
  refine integral_deriv h γ hγ (F := fun x => conj (f x) * g x)
    (((Complex.continuous_conj.comp cf₁).mul cg).add ((Complex.continuous_conj.comp cf).mul cg₁))
    (fun a ha x => by simp only [hf a ha, hg a ha]) (fun a ha x => by simp only [hf a ha, hg a ha, hf₁ a ha, hg₁ a ha])
    (integrableOn_mul cf cg f2 g2) (i1.add i2) fun x => ?_
  have h1 : HasDerivAt (fun t : ℝ => conj (f (x * γ (Multiplicative.ofAdd t)))) (conj (f₁ x)) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (df x)
  have := h1.fun_mul (dg x)
  simp only [ofAdd_zero, map_one, mul_one] at this
  exact this
end PositivityTheory.ThKF.L2
