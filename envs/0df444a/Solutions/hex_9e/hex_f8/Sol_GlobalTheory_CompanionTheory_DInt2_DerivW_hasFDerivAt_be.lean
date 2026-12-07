-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.DerivW.hasFDerivAt_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:37.4661+00:00
-- url     : https://prove2.me/submissions/39960e66-2efd-44dc-8e71-da91edb4454f

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
import Theorems.hex_a3.hex_39.Thm_GlobalTheory_CompanionTheory_DInt2_DerivW_colL_one
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.DerivW
namespace GlobalTheory.CompanionTheory.DInt2.DerivW
theorem _root_.solution (h : M22) : HasFDerivAt be (colL 1) h := by
  have : be = colL 1 := funext fun X => (colL_one X).symm
  rw [this]
  exact (colL 1).hasFDerivAt
end GlobalTheory.CompanionTheory.DInt2.DerivW
