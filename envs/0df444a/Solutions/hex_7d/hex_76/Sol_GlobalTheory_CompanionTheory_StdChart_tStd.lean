-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdChart.tStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:18:17.655528+00:00
-- url     : https://prove2.me/submissions/f1576764-e66c-4511-8654-f82905e59886

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Definitions.hex_5a.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionExists
import Theorems.hex_9f.hex_22.Thm_GlobalTheory_CompanionTheory_StdChart_bdet_Psi
import Theorems.hex_f1.hex_7d.Thm_Formalism_L2_Host_Frame_mem_K
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_CompanionTheory_StdChart_mem_GF
import Theorems.hex_2f.hex_66.Thm_GlobalTheory_CompanionTheory_StdChart_mem_K
import Theorems.hex_9c.hex_f5.Thm_GlobalTheory_CompanionTheory_StdChart_mem_P


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
namespace GlobalTheory.CompanionTheory.StdChart
theorem _root_.solution : TStd := by
  intro hD hI D χ n
  refine ⟨Psi D χ n, ?_, ?_, ?_, ?_⟩
  · exact mem_GF D χ
  · exact mem_P D χ
  · exact mem_K D χ hD hI
  · exact bdet_Psi D χ
end GlobalTheory.CompanionTheory.StdChart
