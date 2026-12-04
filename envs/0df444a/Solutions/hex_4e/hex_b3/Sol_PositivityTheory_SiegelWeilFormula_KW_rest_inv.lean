-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KW.rest_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:59:34.977363+00:00
-- url     : https://prove2.me/submissions/ca634f59-f3d5-4086-8a7b-f0ac0d7a2eee

import Definitions.hex_c9.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_IsLocOpOfOk
import Definitions.hex_5e.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ContinuousLoc
import Definitions.hex_07.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrixStatement
import Definitions.hex_f7.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_PsiZeroGram
import Theorems.hex_5d.hex_cf.Thm_PositivityTheory_SiegelWeilFormula_KW_insL_add
import Theorems.hex_6a.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_KW_insL_loc
import Theorems.hex_ff.hex_fd.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFock_loc_add__e70dd8f92efc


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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (R : RD d) (w : InfinitePlace F)
namespace PositivityTheory.SiegelWeilFormula.KW
theorem _root_.solution (X Z : Mx F E d.m d.n) (hZ : Supp w Z) :
    (X + Z) - insL R w (R.loc w (X + Z)) = X - insL R w (R.loc w X) := by
  rw [KFock.loc_add' d R w X Z, insL_add, insL_loc R w hZ]
  abel
end PositivityTheory.SiegelWeilFormula.KW
