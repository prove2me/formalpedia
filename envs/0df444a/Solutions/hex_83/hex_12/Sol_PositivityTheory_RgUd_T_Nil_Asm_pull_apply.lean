-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Asm.pull_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:29:12.944544+00:00
-- url     : https://prove2.me/submissions/2fb5b8b4-a988-4747-b465-965f30729f33

import Definitions.hex_fa.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_PiZLin
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable [CharZero k]
namespace PositivityTheory.RgUd.T.Nil.Asm
theorem _root_.solution {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (t : kˣ) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (f : Sp k n → ℂ) : pull Z t ξ f = ξ (f ∘ sig Z t) := rfl
end PositivityTheory.RgUd.T.Nil.Asm
