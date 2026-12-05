-- Prove2me | solution 1 for GlobalTheory.IsoCompl.hO_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:31.930616+00:00
-- url     : https://prove2.me/submissions/1c323737-e579-48dd-968a-2a396f828a78

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_51.hex_b1.Thm_GlobalTheory_MixModel_hO_eq_trace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_add



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D)
namespace GlobalTheory.IsoCompl
theorem _root_.solution (x y y' : WO V W) : hO V W x (y + y') = hO V W x y + hO V W x y' := by
  rw [hO_eq_trace, hO_eq_trace, hO_eq_trace, adj_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
end GlobalTheory.IsoCompl
