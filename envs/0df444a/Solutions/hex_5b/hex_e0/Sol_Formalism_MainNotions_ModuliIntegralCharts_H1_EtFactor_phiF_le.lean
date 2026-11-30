-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.EtFactor.phiF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:54.215893+00:00
-- url     : https://prove2.me/submissions/ea9776e5-cdd4-4348-b1a1-de64fd0bd153

import Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
import Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EtValLink
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
attribute [instance] EtFactor.cr EtFactor.dom EtFactor.dvr EtFactor.modX EtFactor.fF EtFactor.aF
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
namespace EtFactor
theorem _root_.solution {E : Type} [Field E] [NumberField E] {cj : E → E}
    (hcj : ∀ c : 𝓞 E, ∃ c' : 𝓞 E, (c' : E) = cj c) (w₀ : 𝓞 E) (hw : (w₀ : E) + cj w₀ = 1)
    (hP : ETPointStatement) (f : EtFactor E cj) : ((f.phiF : ℝ) : EReal) ≤ f.sumV := by
  have key : ∀ q : ℚ, (q : ℝ) ≤ f.phiF → ((q : ℚ) : WithTop ℚ) ≤ ∑ b, f.v (f.w b) := fun q hq =>
    hP E cj hcj w₀ hw f.V f.ϖ f.hϖ f.D f.Q f.hQ f.β f.hβQ f.hβ2 f.hβpos f.F f.v f.hv f.R' f.R₀ f.hR' f.hR₀ f.hdvd
      f.r f.y f.hgen f.s f.w f.hsupp f.hnu f.hval q hq
  unfold EtFactor.sumV
  generalize ∑ b, f.v (f.w b) = t at key
  induction t using WithTop.recTopCoe with
  | top => exact le_top
  | coe q0 =>
    show ((f.phiF : ℝ) : EReal) ≤ ((q0 : ℝ) : EReal)
    refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => ?_)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h := WithTop.coe_le_coe.1 (key q hq2.le)
    have h' : (q : ℝ) ≤ q0 := by exact_mod_cast h
    linarith
end EtFactor
end Formalism.MainNotions.ModuliIntegralCharts.H1
