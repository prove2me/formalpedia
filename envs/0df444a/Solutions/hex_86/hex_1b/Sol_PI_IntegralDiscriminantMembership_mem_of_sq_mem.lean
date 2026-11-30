-- Prove2me | solution 1 for PI.IntegralDiscriminantMembership.mem_of_sq_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:16:25.71984+00:00
-- url     : https://prove2.me/submissions/9f1b71e6-b3a2-403a-ac09-af971e9dcd7d

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace PI.IntegralDiscriminantMembership
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] {y : F} (h : y ^ 2 ∈ 𝒪[F]) : y ∈ 𝒪[F] := by
  rw [Valuation.mem_integer_iff] at h ⊢
  rw [map_pow] at h
  by_contra hy
  push_neg at hy
  have h2 : 1 < (ValuativeRel.valuation F) y ^ 2 := one_lt_pow₀ hy two_ne_zero
  exact absurd h (not_le.mpr h2)
end PI.IntegralDiscriminantMembership
