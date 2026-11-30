-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.instance_window_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:18:03.638332+00:00
-- url     : https://prove2.me/submissions/75e55d6b-49af-4092-8d3e-f9ed6606edb6

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Cst) (X : Dat) (R : RS X.p X.n') (jj : Fin (numSeg X.TT)) (B : X.TT → ℕ) :
    (instOf K X R jj B).winA = X.WaP K := by
  unfold Inst.winA Dat.WaP
  have h : ((instOf K X R jj B).L.a : ℝ) + (instOf K X R jj B).L.a / ((instOf K X R jj B).L.k * (instOf K X R jj B).L.Y) +
      (instOf K X R jj B).xa = ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) := by
    show (X.a : ℝ) + X.a / (((X.m : ℝ) + 1) * X.Y) +
      (((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) - ((X.a : ℝ) + X.a / (((X.m : ℝ) + 1) * X.Y))) = _
    ring
  rw [h, Nat.floor_natCast]
  rfl
end Formalism.MainNotions.flipOneThree.Pf
