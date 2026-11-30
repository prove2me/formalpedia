-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.etil_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:09.463789+00:00
-- url     : https://prove2.me/submissions/98fe5455-bc58-4ac4-87e2-349e692b9cab

import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
import Mathlib
import Definitions.hex_47.hex_b9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
import Theorems.hex_e0.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_ed_mem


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
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
theorem _root_.solution (ν : Y →ₗ[ℤ] ℤ) (a : Y) : etil ν a ∈ Dinv E := by
  show etil ν a ∈ ((Dinv E : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E)
  unfold etil
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← zsmul_eq_mul]
  exact zsmul_mem (FractionalIdeal.mem_coe.mpr (ed_mem k)) _
end Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
