-- Prove2me | solution 1 for GlobalTheory.QuasiPeriodicExp.continuous_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:21.393609+00:00
-- url     : https://prove2.me/submissions/b7ac38bd-5e4d-4f0b-8c5c-10e7c41e4272

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.QuasiPeriodicExp
namespace GlobalTheory.QuasiPeriodicExp
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) : Continuous (per A) := by
  unfold per vecMul dotProduct
  fun_prop
end GlobalTheory.QuasiPeriodicExp
