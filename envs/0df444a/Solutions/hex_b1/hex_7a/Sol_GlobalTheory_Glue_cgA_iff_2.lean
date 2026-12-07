-- Prove2me | solution 2 for GlobalTheory.Glue.cgA_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:11.618883+00:00
-- url     : https://prove2.me/submissions/d6618b2b-448e-434c-9b65-68ce993c7cec

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_9d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGaussStatement
import Definitions.hex_7f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaDerivationHahnSeriesLeibnizAddConstStatement
import Definitions.hex_29.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue
variable {Ω : Type} [Field Ω]
theorem solution (A : ValuationSubring Ω) (l n : ℕ) (P Q : HahnSeries ℚ Ω) :
    (∀ r, CgA A l n (P.coeff r) (Q.coeff r)) ↔ DvA A l n (P - Q) := by 
  first | exact Iff.rfl | rfl | simp
