-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.sliceFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:28:15.67051+00:00
-- url     : https://prove2.me/submissions/a5496198-ee3d-4db7-8c54-1b9f85651597

import Definitions.hex_ba.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SliceFacts
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_de.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ExistsSchwartzOneCpt
import Theorems.hex_c6.hex_d0.Thm_PositivityTheory_SiegelWeilFormula_Ald_SliceP_slice_mem
import Theorems.hex_ff.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_Ald_SliceP_slice_adm
import Theorems.hex_a0.hex_ca.Thm_PositivityTheory_SiegelWeilFormula_Ald_SliceP_exists_one
import Theorems.hex_87.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Ald_SliceP_box_norm
import Theorems.hex_0a.hex_cb.Thm_PositivityTheory_RL_SeminormBoundRestriction_slice_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution : SliceFacts := fun F _ _ κ' κ'' _ _ =>
  ⟨SliceP.slice_mem, SliceP.slice_adm, SliceP.exists_one κ'', fun μ' μ'' h' h'' => SliceP.box_norm μ' μ'' h' h''⟩
end PositivityTheory.SiegelWeilFormula.Ald
