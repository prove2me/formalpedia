-- Prove2me | solution 1 for GlobalTheory.HeightParts.StepFromSlope.log_two_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:35.805483+00:00
-- url     : https://prove2.me/submissions/839ac2a8-28d1-46a7-875d-6a54696d2471

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bf.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSlopePointIntegrality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightParts GlobalTheory.HeightParts.StepFromSlope
namespace GlobalTheory.HeightParts.StepFromSlope
theorem _root_.solution {x a c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ c) (h : x ≤ a + c) :
    Real.log (2 + x) ≤ Real.log (2 + a) + Real.log (1 + c) := by
  rw [← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log (by linarith) (by nlinarith)
end GlobalTheory.HeightParts.StepFromSlope
