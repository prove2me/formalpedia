-- Prove2me | solution 2 for Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.Pm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:42.776492+00:00
-- url     : https://prove2.me/submissions/bb6fe5cb-227f-4d31-b9d5-cdd3ca34b51b

import Definitions.hex_b6.hex_3b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinA
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
variable {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
include hcj
theorem solution (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) :
    ((Pm hcj η ζ : SymB cj Y) : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a c = Pf E η ζ a c := by 
  rfl
