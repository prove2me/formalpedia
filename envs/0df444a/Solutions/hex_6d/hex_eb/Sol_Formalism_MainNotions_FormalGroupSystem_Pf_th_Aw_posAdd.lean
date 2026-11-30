-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_Aw_posAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:19.099146+00:00
-- url     : https://prove2.me/submissions/31cbcb85-0211-4e20-b267-a925a28bad74

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {w : WW p} (hper : (sigW p)^[n'] w = w) (s : Fin n') (d : ℕ) :
    Aw K' w (posAdd s d).val = Aw K' w (s.val + d) := by
  unfold Aw
  congr 1
  exact Function.IsPeriodicPt.iterate_mod_apply hper _
end Formalism.MainNotions.FormalGroupSystem.Pf
