-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_nnnorm_multiset_prod__9d0606de866e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:57:06.993726+00:00
-- url     : https://prove2.me/submissions/476c9eb0-5af7-436b-b790-28706deeb16b

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly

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
open Polynomial
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (m : Multiset F) : ‖m.prod‖₊ = (m.map fun a => ‖a‖₊).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.prod_cons, nnnorm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
end GroundTheory.PAdicHodge
