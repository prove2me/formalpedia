-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.coe_leviAssemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:59.495899+00:00
-- url     : https://prove2.me/submissions/7fb5fa86-200c-468e-9a2c-3ebf8bd40cc5

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct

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
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (x : ∀ a : Set.range β, GL (Fiber β a) F) :
    (((leviAssemble F x : levi F n β) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      blockAssemble β F fun a => (x a : Matrix (Fiber β a) (Fiber β a) F) := rfl
end GroundTheory.Automorphic.Parabolic
