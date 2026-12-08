-- Prove2me | solution 2 for ZetaZeros.D.EllReg.WF.ev_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:03:14.562168+00:00
-- url     : https://prove2.me/submissions/65cdd220-802d-458e-b318-b85ef9711980

import Definitions.hex_2c.hex_a8.Def_Formalism_UnipotentAdelicQuotients_EllRegCut
import Definitions.hex_84.hex_94.Def_Formalism_UnipotentAdelicQuotients_EllipticRegularity_WeakFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros ZetaZeros.D ZetaZeros.D.EllReg
open MeasureTheory Metric Filter Topology
open scoped ContDiff FourierTransform ENNReal
noncomputable section
open ZetaZeros.D.EllReg.WF
variable {d : ℕ}
theorem solution (p : List (Fin d) × (E d → ℂ)) (L : List (List (Fin d) × (E d → ℂ))) (g : E d → ℂ) (y : E d) :
    ev (p :: L) g y = p.2 y * dw p.1 g y + ev L g y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
