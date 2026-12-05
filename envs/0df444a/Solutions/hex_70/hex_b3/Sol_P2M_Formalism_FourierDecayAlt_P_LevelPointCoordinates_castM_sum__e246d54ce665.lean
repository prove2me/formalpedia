-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:33.527658+00:00
-- url     : https://prove2.me/submissions/e448f2b5-eb94-46a2-a03a-991ba22bb785

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_19.hex_ec.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_castM_apply__457cae5f5b54
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k j ρ : ℕ}
theorem solution {a b : ℕ} (h : a = b) {ι : Type*} (s : Finset ι) (M : ι → B.Mat k a) :
    D.castM h (∑ i ∈ s, M i) = ∑ i ∈ s, D.castM h (M i) := by
  ext p q
  simp only [LeftFubiniLemmas.castM_apply', Matrix.sum_apply]
