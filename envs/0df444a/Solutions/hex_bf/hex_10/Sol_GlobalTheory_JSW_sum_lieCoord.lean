-- Prove2me | solution 1 for GlobalTheory.JSW.sum_lieCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:51.92743+00:00
-- url     : https://prove2.me/submissions/eb2a0ee6-da5c-48f5-8c09-c8087855ca29

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW
theorem _root_.solution (X : Lie E a) : ∑ i, ((lieBasis E a).coord i X) • lieBasis E a i = X :=
  (lieBasis E a).sum_repr X
end GlobalTheory.JSW
