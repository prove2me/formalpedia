-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.leviEquivPi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:21.761286+00:00
-- url     : https://prove2.me/submissions/f5392557-a321-4f6e-b8e8-96b7ede99afd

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
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (m : levi F n β) (a : Set.range β) (k l : Fin (blockSize β a)) :
    ((leviEquivPi F β m a : GL (Fin (blockSize β a)) F) : Matrix _ _ F) k l =
      (m : GL (Fin n) F) (fiberFin β a k).1 (fiberFin β a l).1 := rfl
end GroundTheory.Automorphic.Parabolic
