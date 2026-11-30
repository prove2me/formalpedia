-- Prove2me | solution 1 for Formalism.L2.Pj.Par.F_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:21.305735+00:00
-- url     : https://prove2.me/submissions/886cb719-e237-4754-8c3e-c1c5b2a351ac

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Theorems.hex_c5.hex_53.Thm_Formalism_L2_Pj_Par_coe_mem_of_pinField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Pj.Par
namespace Formalism.L2.Pj.Par
theorem _root_.solution {Q Q' : Par D} (h : Q.PinField) (h' : Q'.PinField) : Q.c.F ≤ Q'.c.F := by
  intro x hx
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 Q.c.F) (⟨x, hx⟩ : Q.c.F)
  have hx' : x = ((algebraMap (𝓞 Q.c.F) Q.c.F a : Q.c.F) : ℂ) / ((algebraMap (𝓞 Q.c.F) Q.c.F b : Q.c.F) : ℂ) := by
    rw [← IntermediateField.coe_div, hab]
  rw [hx']
  exact div_mem (coe_mem_of_pinField h h' a) (coe_mem_of_pinField h h' b)
end Formalism.L2.Pj.Par
