-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.DegFrob.det_frobVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:52.504229+00:00
-- url     : https://prove2.me/submissions/facaa34c-66da-4c2a-a885-06801246442e

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegFrob
variable {K : Type} [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p]
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegFrob
theorem _root_.solution {d : ℕ} (b : Fin d → Fin d → K) :
    (Pi.basisFun K (Fin d)).det (fun q => frobVec p (b q)) =
      ((Pi.basisFun K (Fin d)).det b) ^ p := by
  haveI : ExpChar K p := ExpChar.prime Fact.out
  rw [Module.Basis.det_apply, Module.Basis.det_apply, ← frobenius_def, RingHom.map_det]
  congr 1
end GlobalTheory.CompanionTheory.Ar.Crv.DegFrob
