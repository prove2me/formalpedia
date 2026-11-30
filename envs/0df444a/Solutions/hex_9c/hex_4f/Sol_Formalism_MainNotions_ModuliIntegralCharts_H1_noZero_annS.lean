-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.noZero_annS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:37:11.127139+00:00
-- url     : https://prove2.me/submissions/810b33e3-b2cc-41b7-9b42-d297ca76a9cc

import Mathlib
import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
import Theorems.hex_6d.hex_f3.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_mem_annS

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
open NumberField Formalism.MainNotions.ModuliIntegralCharts
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ Y)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (cj : E → E) : NoZeroSMulDivisors ℤ ((ι × ι → ℤ) ⧸ annS b cj) := by
  refine ⟨fun {k} {q} h => ?_⟩
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  by_cases hk : k = 0
  · exact Or.inl hk
  right
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_annS] at h
  rw [Submodule.Quotient.mk_eq_zero, mem_annS]
  intro β
  have h1 := h β
  rw [map_zsmul, zsmul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd (Int.cast_eq_zero.mp h1) hk
  · exact h1
end Formalism.MainNotions.ModuliIntegralCharts.H1
