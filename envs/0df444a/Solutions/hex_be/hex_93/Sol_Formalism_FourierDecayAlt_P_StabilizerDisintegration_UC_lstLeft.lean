-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.lstLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:16:35.463289+00:00
-- url     : https://prove2.me/submissions/4147ec9c-fed2-404d-af40-d3489d69321d

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_27.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_Tr_mp
import Theorems.hex_80.hex_94.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_eq_low
import Theorems.hex_ab.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_mem
import Theorems.hex_13.hex_4b.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_lstg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution : LstLeft := by
  intro m w d hd x0
  have hL : lowS w x0 ∈ C2.LTset m := (Dx2.Rad.low_mem w d hd x0).1
  refine ⟨Dx2.Rad.Tr_mp w (lowS w x0) hL, fun x => ?_⟩
  have hmem := Dx2.Rad.lstg_mul w d hd (Dx2.Rad.low_mem w d hd x0) (Dx2.Rad.low_mem w d hd x)
  exact Dx2.Rad.eq_low w d hd hmem
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
