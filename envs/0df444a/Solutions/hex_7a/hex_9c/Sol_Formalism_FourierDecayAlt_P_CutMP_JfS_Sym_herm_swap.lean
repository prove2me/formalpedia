-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_swap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:01.506483+00:00
-- url     : https://prove2.me/submissions/a2ebb9ea-95a3-476e-98cd-d1f49eadc738

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_6e.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_conjT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}
theorem solution (x y : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) x y = star (herm (Hpk k r) y x) := by
  simp only [herm]
  rw [star_dotProduct, star_mulVec, hpk_conjT, dotProduct_mulVec]
