-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic.tr_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:43.026038+00:00
-- url     : https://prove2.me/submissions/f14a961d-cc7a-491f-8936-a71cb13a5d4d

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_75.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInverseLocal
import Definitions.hex_8f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTransformProperties
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_CompanionTheory_TransposeInverse_ti_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic
theorem _root_.solution (W : G3 → ℂ) (g : G3) : tr W g = W (w3 * ti (dia dl3) * ti g) := by
  change W (w3 * ti (dia dl3 * g)) = _
  rw [GlobalTheory.CompanionTheory.TransposeInverse.ti_mul, mul_assoc]
end GlobalTheory.CompanionTheory.UnfoldingAlt.TrBasic
