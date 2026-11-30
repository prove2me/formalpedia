-- Prove2me | solution 1 for GlobalTheory.EisM.div_le_half_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:23:07.766324+00:00
-- url     : https://prove2.me/submissions/9029121a-e8d0-4dcc-9b2c-1bf993316530

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGamma1OfIsCuspFormCoeffSeqStatement
import Definitions.hex_ae.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspFormStatement
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefQExpansionFunctionUpperHalfPlaneStatement
import Definitions.hex_17.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormLseriesExtendsEntire
import Theorems.hex_7a.hex_ee.Thm_GlobalTheory_MeanSquareEstimates_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    t / x ≤ (t ^ 2 / y + y * x⁻¹ * x⁻¹) / 2 := by
  have key : (t ^ 2 / y + y * x⁻¹ * x⁻¹) / 2 - t / x = (t * x - y) ^ 2 / (2 * x ^ 2 * y) := by
    field_simp
    ring
  have : 0 ≤ (t * x - y) ^ 2 / (2 * x ^ 2 * y) := by positivity
  linarith
end GlobalTheory.EisM
