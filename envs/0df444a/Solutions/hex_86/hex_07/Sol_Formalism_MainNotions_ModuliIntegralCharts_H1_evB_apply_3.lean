-- Prove2me | solution 3 for Formalism.MainNotions.ModuliIntegralCharts.H1.evB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:26.74159+00:00
-- url     : https://prove2.me/submissions/177b9058-fe40-46a2-9253-a492e57b23eb

import Mathlib
import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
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
theorem solution (B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (n : ι × ι → ℤ) :
    evB b B n = ∑ p, (n p : ℝ) * B (b p.1) (b p.2) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
