-- Prove2me | solution 1 for GlobalTheory.SourceUnip.iso_mulC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:07:52.634573+00:00
-- url     : https://prove2.me/submissions/896dfc4e-f729-40af-ad5d-92e750bbbb2e

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_0d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicMeanChangesByScalarOfTrivialActionStatement
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Definitions.hex_7f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalStabiliserScalesRestriction
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.rat_zero



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SourceUnip
open GlobalTheory.MixModel GlobalTheory.UnipMean
variable {D : D7} {V V' W : HSp D} {r : ℕ}
namespace GlobalTheory.SourceUnip
theorem _root_.solution {C : Matrix (Fin V.rank) (Fin r) D.host.E} (hC : IsIsoFrame V C) (y : Mx D W.rank r) :
    y ⬝ rat (Cᴴ * V.gram) ⬝ rat C = 0 := by
  have h : Cᴴ * V.gram * C = 0 := hC.2.2
  rw [Matrix.mul_assoc, ← rat_mul, h, rat_zero, Matrix.mul_zero]
end GlobalTheory.SourceUnip
