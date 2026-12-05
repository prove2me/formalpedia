-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff___966dfe52906f
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:44:51.734954+00:00
-- url     : https://prove2.me/submissions/6a66bf9d-14a9-4ecf-9e9a-246a6339eca3

import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Theorems.hex_bc.hex_58.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_contDiff_Ain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']
theorem solution (h : SchwartzMap (κ' ⊕ κ'' → W) ℂ) :
    ContDiff ℝ ∞ (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) := by
  exact (h.smooth ⊤).comp contDiff_Ain
