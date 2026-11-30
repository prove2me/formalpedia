-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.continuous_blockEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:47.854806+00:00
-- url     : https://prove2.me/submissions/aa330581-907a-4b49-b5cf-33c2a131383d

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (a : Set.range δ) : Continuous (blockEmb F δ a) := by
  have h : Continuous fun y : GL (Fin (blockSize δ a)) F =>
      (Pi.mulSingle a y : ∀ b : Set.range δ, GL (Fin (blockSize δ b)) F) :=
    continuous_mulSingle (A := fun b : Set.range δ => GL (Fin (blockSize δ b)) F) a
  exact (leviEquivPi F δ).symm.continuous.comp h
end GroundTheory.Automorphic.Parabolic
