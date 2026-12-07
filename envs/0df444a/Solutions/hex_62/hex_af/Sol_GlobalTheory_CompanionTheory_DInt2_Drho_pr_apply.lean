-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.Drho.pr_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:15.760229+00:00
-- url     : https://prove2.me/submissions/c3ee4872-ac5d-4b02-b96d-bbd808911d6c

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.Drho
namespace GlobalTheory.CompanionTheory.DInt2.Drho
theorem _root_.solution (i j : Fin 2) (h : M22) : pr i j h = (h i j : ℂ) := rfl
end GlobalTheory.CompanionTheory.DInt2.Drho
