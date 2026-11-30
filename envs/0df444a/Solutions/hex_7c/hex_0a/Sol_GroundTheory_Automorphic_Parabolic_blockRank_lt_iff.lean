-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.blockRank_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:42.038898+00:00
-- url     : https://prove2.me/submissions/6aebfc54-d2a9-4879-a045-e483405f0d84

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Theorems.hex_97.hex_82.Thm_GroundTheory_Automorphic_Parabolic_blockRank_eq
import Theorems.hex_d5.hex_fa.Thm_GroundTheory_Automorphic_Parabolic_blockRank_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
open GroundTheory.Automorphic.Parabolic
open Function Matrix Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α α' : Type*} [LinearOrder α] [LinearOrder α'] {β : Fin n → α} {γ : Fin n → α'}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {i j : Fin n} : blockRank β i < blockRank β j ↔ β i < β j := by
  refine ⟨fun h => ?_, blockRank_lt⟩
  by_contra h'
  rcases (not_lt.1 h').lt_or_eq with h'' | h''
  · exact absurd (blockRank_lt h'') (by omega)
  · exact absurd (blockRank_eq h''.symm) (by omega)
end GroundTheory.Automorphic.Parabolic
