-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.wrap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:48:24.718247+00:00
-- url     : https://prove2.me/submissions/c7b6dbf0-1717-4415-905b-29d3fd2a513b

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
import Theorems.hex_0d.hex_5d.Thm_PositivityTheory_SiegelWeilFormula_AStep_iterDerivPow
import Theorems.hex_5a.hex_ac.Thm_PositivityTheory_SiegelWeilFormula_AStep_polyFac
import Theorems.hex_22.hex_44.Thm_PositivityTheory_SiegelWeilFormula_AStep_isExtAt_of_diff
import Theorems.hex_29.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_AStep_isExtAt_entire
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution (U : Set ℂ) (p : Polynomial ℂ) (e h : ℂ → ℂ) (t : ℝ) (s₀ c : ℂ) (hU : IsOpen U) (hR : IsRightDomain U)
    (hs : s₀ ∈ U) (hp : p ≠ 0) (he : DifferentiableOn ℂ e U) (heq : ∀ z : ℂ, t < z.re → e z = p.eval z * h z)
    (hlow : ∀ j < p.rootMultiplicity s₀, iteratedDeriv j e s₀ = 0)
    (htop : iteratedDeriv (p.rootMultiplicity s₀) e s₀ =
      iteratedDeriv (p.rootMultiplicity s₀) (fun z => p.eval z) s₀ * c) : HolValueAt h s₀ c := by
  obtain ⟨q, hq, hq0⟩ := polyFac p s₀
  have hq0 := hq0 hp
  set k := p.rootMultiplicity s₀
  have hea : AnalyticAt ℂ e s₀ := (he.analyticOnNhd hU) s₀ hs
  obtain ⟨g, hg, hge⟩ := (natCast_le_analyticOrderAt hea).1 ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hea).2 hlow)
  have hge' : e =ᶠ[𝓝 s₀] fun z => (z - s₀) ^ k * g z := hge.mono fun z hz => by rw [hz, smul_eq_mul]
  have A := (iterDerivPow k e g s₀ hg hge').2
  have B := (iterDerivPow k _ (fun z => q.eval z) s₀ (q.differentiable.analyticAt s₀) (Eventually.of_forall hq)).2
  have hgc : g s₀ = q.eval s₀ * c := by
    rw [A, B] at htop
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    apply mul_left_cancel₀ hf; rw [htop]; ring

  have hE : IsExtAt (fun z => p.eval z * h z) s₀ e := isExtAt_of_diff hU hR hs he heq
  have hD : IsExtAt (fun z => p.eval z * h z / p.eval z) s₀ (fun z => e z / p.eval z) :=
    hE.div (isExtAt_entire p.differentiable s₀)
  obtain ⟨σ, hσ⟩ := ((Polynomial.finite_setOfPred_isRoot hp).image Complex.re).bddAbove
  have hR' : EqRight (fun z => p.eval z * h z / p.eval z) h := by
    refine ⟨σ, fun z hz => ?_⟩
    have hpz : p.eval z ≠ 0 := fun h0 => by
      have := hσ ⟨z, h0, rfl⟩
      exact absurd (mem_rightOf.1 hz) (not_lt.2 this)
    exact mul_div_cancel_left₀ (h z) hpz
  refine (hD.congr hR').holValueAt_iff.2 ?_
  have hlim : Tendsto (fun z => g z / q.eval z) (𝓝[≠] s₀) (𝓝 c) := by
    have : ContinuousAt (fun z => g z / q.eval z) s₀ :=
      hg.continuousAt.div (q.differentiable.analyticAt s₀).continuousAt hq0
    have hv : g s₀ / q.eval s₀ = c := by rw [hgc]; field_simp
    rw [← hv]; exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hge', self_mem_nhdsWithin] with z hz hz'
  have hne : (z - s₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz')
  rw [hz, hq z, mul_div_mul_left _ _ hne]
end PositivityTheory.SiegelWeilFormula.AStep
