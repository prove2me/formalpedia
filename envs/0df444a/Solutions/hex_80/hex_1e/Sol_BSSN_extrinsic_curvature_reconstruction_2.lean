-- Prove2me | solution 2 for BSSN.extrinsic_curvature_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:43.798165+00:00
-- url     : https://prove2.me/submissions/d48bec75-f0be-4beb-9766-de8f9c09a490

import Definitions.hex_42.hex_5d.Def_BSSN
import Mathlib
import Mathlib.Tactic

/-!
The BSSN formalism, step 3: the auxiliary variable plus the pure-trace part
reconstructs the extrinsic curvature.
-/

namespace BSSN

theorem _root_.solution (D : BSSN.BSSNData) :
    BSSN.Aij D + (1/3 : ℝ) • (BSSN.traceK D) • D.gamma = D.K  := by
  intros
  simp [traceK, Aij]
  done


end BSSN
