-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.FMem.contDiff_lm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:27:51.685574+00:00
-- url     : https://prove2.me/submissions/97af55fb-fef7-4665-b466-99bffc5e75ee

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionSmooth
import Theorems.hex_c2.hex_24.Thm_GlobalTheory_CompanionTheory_ModelS_FMem_contDiff_entry
import Theorems.hex_7d.hex_fd.Thm_GlobalTheory_CompanionTheory_ModelS_FMem_contDiff_det_of_entries
import Theorems.hex_ca.hex_d6.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_entry
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_e4.hex_cb.Thm_GlobalTheory_Orb_contDiff_det_of_entries
import Theorems.hex_d2.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_contDiff_entry
import Theorems.hex_46.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_contDiff_entry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FMem
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS.FMem
theorem _root_.solution (j : Fin n) : ContDiff ℝ ∞ (lm j) :=
  contDiff_det_of_entries fun _ _ => contDiff_entry _ _
end GlobalTheory.CompanionTheory.ModelS.FMem
