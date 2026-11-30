-- Prove2me | solution 1 for PositivityTheory.Groth.phiOf_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:25:02.275607+00:00
-- url     : https://prove2.me/submissions/dad20a77-0658-43c4-8146-d966b25300dd

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_7a.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_SingleEqSmulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GrothendieckRing
variable [Fact (Assoc k)] [Fact (Comm k)] [Fact (One k)]
namespace PositivityTheory.Groth
theorem _root_.solution (f : Segment k → IrrGL k) (Δ : Segment k) : phiOf f (MvPolynomial.X Δ) = toR (sg (f Δ)) :=
  MvPolynomial.eval₂Hom_X' _ _ _
end PositivityTheory.Groth
