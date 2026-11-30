-- Prove2me | solution 1 for GlobalTheory.LocGL.levelZeroMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:04.173667+00:00
-- url     : https://prove2.me/submissions/d0011685-8f03-4fe8-b59f-87b4853ca734

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (GL n k) V} {σ : Representation ℂ (GL n k) W}
  {ρ : Representation ℂ (GL n k) X}
namespace GlobalTheory.LocGL
theorem _root_.solution (f : π.IntertwiningMap σ) (v : fixed π (KOne k n)) :
    (levelZeroMap f v : W) = f v := rfl
end GlobalTheory.LocGL
