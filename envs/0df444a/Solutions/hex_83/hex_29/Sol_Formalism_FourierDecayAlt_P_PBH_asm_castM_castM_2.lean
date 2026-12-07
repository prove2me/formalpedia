-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBH.asm_castM_castM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:36:21.343401+00:00
-- url     : https://prove2.me/submissions/383dd3b0-7f52-44d5-b8ce-d8a875d5e14a

import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_95.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableSliceAppendSingle
import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
theorem solution {a b d : ℕ} (h1 : a = b) (h2 : b = d) (g : B.Mat k a) :
    D.castM h2 (D.castM h1 g) = D.castM (h1.trans h2) g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
