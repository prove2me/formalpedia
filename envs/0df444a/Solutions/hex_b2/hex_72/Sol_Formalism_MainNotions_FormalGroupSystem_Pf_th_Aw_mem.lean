-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_Aw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:15:37.224284+00:00
-- url     : https://prove2.me/submissions/4b6a5543-c6fe-4aa5-b2ab-45174b1a68d0

import Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Theorems.hex_de.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_W_mem_Rp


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
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} (K' : Type) [Field K'] [Algebra (K0 p) K']
variable {K'} (vp : K')
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (w : WW p) (k : ℕ) : Aw K' w k ∈ Rp p K' vp := W_mem_Rp p K' vp _
end Formalism.MainNotions.FormalGroupSystem.Pf
