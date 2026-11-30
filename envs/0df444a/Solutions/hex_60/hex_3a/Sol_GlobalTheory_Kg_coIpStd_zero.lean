-- Prove2me | solution 1 for GlobalTheory.Kg.coIpStd_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:09:08.268771+00:00
-- url     : https://prove2.me/submissions/9ca51402-a290-4f6f-b941-1470e9a0a001

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
variable {R : Type} [Field R] [Algebra R ℂ] {P M : Type} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module ℂ M]
  [Module R M] [IsScalarTower R ℂ M]
namespace GlobalTheory.Kg
theorem _root_.solution {J : Type} [Fintype J] (e : J → P) (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (f g : P [⋀^Fin 0]→ₗ[R] M) :
    coIpStd e H f g = coIp e H f g := by
  simp [coIpStd]
end GlobalTheory.Kg
