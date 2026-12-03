-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.fix_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:27:51.95131+00:00
-- url     : https://prove2.me/submissions/cf2adb16-ad5d-4c06-b981-16d563fa86f6

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_a3.hex_69.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_xiV_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
theorem _root_.solution {h : B.Mat k r} (hme : ∀ a : Fin r, h *ᵥ ee k r a = ee k r a) (ξ : Fin r → ℂ) :
    h *ᵥ C2.xiV k r ξ = C2.xiV k r ξ := by
  rw [xiV_eq_sum, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hme]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
