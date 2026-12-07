-- Prove2me | solution 2 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.algebraMap_eq_of_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:41:32.06163+00:00
-- url     : https://prove2.me/submissions/5c1218fe-8f53-4685-9dc6-11f533562afa

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
theorem solution : algebraMap R (etaleColimit R K) = of base := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
