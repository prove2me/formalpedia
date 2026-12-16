-- Prove2me | solution 1 for GlobalTheory.FourierDecay.pairL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:22.980773+00:00
-- url     : https://prove2.me/submissions/02f603ae-f8fd-4d5c-99d4-f476c7e5f540

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamily
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
noncomputable section
open Real Complex
open scoped FourierTransform
open GlobalTheory GlobalTheory.FourierDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
namespace GlobalTheory.FourierDecay
theorem _root_.solution (u x : Fin n → Cinf E) : pairL u x = ∑ i, ∑ w, 2 * (x i w * u i w).re := rfl
end GlobalTheory.FourierDecay
