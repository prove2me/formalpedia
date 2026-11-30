-- Prove2me | solution 1 for GlobalTheory.DimPartsTest.dimParts_of_anyMatching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:39.640976+00:00
-- url     : https://prove2.me/submissions/89e06ff0-2c6f-41d6-a926-acefda4888e4

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_ca.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_DimPartsOfGoodIdempotentZero
import Theorems.hex_14.hex_aa.Thm_GlobalTheory_DimPartsTest_dimPartsAt_iff
import Theorems.hex_07.hex_0c.Thm_GlobalTheory_DimPartsTest_recMatching_eCoef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.LinearCoefficientData
open scoped TensorProduct
open GlobalTheory GlobalTheory.DimPartsTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DimPartsTest
theorem _root_.solution (H : DimPartsAnyMatching) : DimParts := fun D h1 h2 Pg h ψ hψ =>
  (dimPartsAt_iff h _).2 (recMatching_eCoef h ▸ H D h1 h2 Pg (recMatching h) ψ hψ)
end GlobalTheory.DimPartsTest
