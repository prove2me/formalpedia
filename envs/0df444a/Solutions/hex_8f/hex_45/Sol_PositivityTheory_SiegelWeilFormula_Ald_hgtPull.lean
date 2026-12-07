-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.hgtPull
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:06:06.6873+00:00
-- url     : https://prove2.me/submissions/a71f46ba-0943-49d3-874e-4b3893bd7899

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_a2.hex_36.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_EpsNegUnit
import Definitions.hex_e2.hex_96.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_HgtPull
import Theorems.hex_2c.hex_36.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_hgtPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
theorem solution : HgtPull := by
  first
    | exact PositivityTheory.SiegelWeilFormula.Ldexb.hgtPull
    | (apply PositivityTheory.SiegelWeilFormula.Ldexb.hgtPull <;> assumption)
    | (refine PositivityTheory.SiegelWeilFormula.Ldexb.hgtPull ?_ <;> assumption)
    | simpa using PositivityTheory.SiegelWeilFormula.Ldexb.hgtPull
