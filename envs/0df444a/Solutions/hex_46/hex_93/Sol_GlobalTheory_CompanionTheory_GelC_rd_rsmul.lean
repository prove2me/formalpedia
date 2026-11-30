-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.rd_rsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:44:55.03757+00:00
-- url     : https://prove2.me/submissions/de39bffb-c360-4495-9031-d62797557cda

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_CompanionTheory_GelC_rd_val
import Theorems.hex_94.hex_6d.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_smul_left
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution (r : ℝ) (X : Mat n) : (rd (r • X) : Module.End ℂ (Sm n V)) = (r : ℂ) • rd X := by
  refine LinearMap.ext fun x => Sm.ext' fun g hg => ?_
  show (rd (r • X) x).1 g = (r : ℂ) • (rd X x).1 g
  rw [rd_val _ _ hg, rd_val _ _ hg, Rd_smul_left, Pi.smul_apply, Complex.coe_smul]
end GlobalTheory.CompanionTheory.GelC
