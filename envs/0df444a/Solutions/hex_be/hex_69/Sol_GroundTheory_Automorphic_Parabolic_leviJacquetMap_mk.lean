-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.leviJacquetMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:02.675071+00:00
-- url     : https://prove2.me/submissions/d57feca8-d8a2-4ab0-8b9c-6c45b383d1da

import Mathlib
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact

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
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ}
variable {U U' U'' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup U''] [Module ℂ U''] {σ : Representation ℂ (levi F n β) U}
  {σ' : Representation ℂ (levi F n β) U'} {σ'' : Representation ℂ (levi F n β) U''}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) (f : Representation.IntertwiningMap σ σ') (v : U) :
    leviJacquetMap h f (Representation.Coinvariants.mk _ v) =
      Representation.Coinvariants.mk _ (f v) := rfl
end GroundTheory.Automorphic.Parabolic
