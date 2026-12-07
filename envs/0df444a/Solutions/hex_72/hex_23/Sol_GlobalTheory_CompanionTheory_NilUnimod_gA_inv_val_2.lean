-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NilUnimod.gA_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:08.795295+00:00
-- url     : https://prove2.me/submissions/5f5b0573-a67e-4a86-9778-3cf4ecf3cacb

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}
theorem solution {P Q R : Mat n} (h : Tri P Q R) (t : ℂˣ) :
    ((gA h t)⁻¹).val = aM P Q R (t⁻¹ : ℂˣ) t := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
