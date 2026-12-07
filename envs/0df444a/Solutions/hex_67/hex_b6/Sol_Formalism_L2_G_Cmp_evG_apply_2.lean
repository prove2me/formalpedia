-- Prove2me | solution 2 for Formalism.L2.G.Cmp.evG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:29.34443+00:00
-- url     : https://prove2.me/submissions/68e5657d-9c35-4d86-be5e-2e0e458e96ec

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
theorem solution (i : G.comp) (L : G.P.Tup) (m) (F : G.Fn) : evG G (i, L, m) F = coeff m (F i L) := by 
  rfl
