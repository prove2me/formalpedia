-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phi_eq_extendEndo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:08.750486+00:00
-- url     : https://prove2.me/submissions/0bc8218e-fd30-4172-8390-c7e24652776f

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
theorem solution : phi K p = extendEndo (phiZero K p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
