-- Prove2me | solution 2 for GlobalTheory.DensityProductClosed.eulerProductOfDensities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:52.883014+00:00
-- url     : https://prove2.me/submissions/1f5f2de3-9c16-423c-9e9e-8820d9d66d32

import Mathlib
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
import Definitions.hex_6f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmLocalDensitiesProductFormulaStatement
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EulerProductOfDensities
import Theorems.hex_0c.hex_1f.Thm_GlobalTheory_DensityProductCompare_densityProduct_iff
import Theorems.hex_05.hex_04.Thm_GlobalTheory_T_cm_localDensities_productFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DensityProductClosed
namespace GlobalTheory.DensityProductClosed
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.EulerProductOfDensities :=
  GlobalTheory.DensityProductCompare.densityProduct_iff.1 GlobalTheory.T.cm_localDensities_productFormula
end GlobalTheory.DensityProductClosed
