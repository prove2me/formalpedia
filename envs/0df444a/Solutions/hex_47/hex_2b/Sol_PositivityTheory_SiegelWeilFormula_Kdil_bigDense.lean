-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.bigDense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:27.859812+00:00
-- url     : https://prove2.me/submissions/69d87629-9468-421e-bc6c-9d7a39ec3b8d

import Definitions.hex_d1.hex_29.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_FirstCountableGR
import Definitions.hex_ff.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnIteratedDerivFamily
import Definitions.hex_22.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripOpenRealDiscs
import Definitions.hex_b9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableOfNumberField
import Definitions.hex_d8.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AesmIteratedDerivReal
import Definitions.hex_e3.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerMulJG
import Definitions.hex_14.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Bridge
import Theorems.hex_26.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_BigCell_dense_bigCell___7c41b9209275


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
namespace PositivityTheory.SiegelWeilFormula.Kdil
theorem _root_.solution : BigDense := GlobalTheory.CompanionTheory.BigCell.dense_bigCell₂₂
end PositivityTheory.SiegelWeilFormula.Kdil
