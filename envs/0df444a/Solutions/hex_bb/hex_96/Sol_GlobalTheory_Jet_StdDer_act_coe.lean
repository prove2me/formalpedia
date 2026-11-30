-- Prove2me | solution 1 for GlobalTheory.Jet.StdDer.act_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:53:49.181507+00:00
-- url     : https://prove2.me/submissions/3bcfcdf9-cc23-403b-8566-b5d9f9ee94cf

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Jet
open GlobalTheory.Jet.StdDer
namespace GlobalTheory.Jet.StdDer
theorem _root_.solution {n : ℕ} (y : Matrix (Fin n) (Fin n) ℂ) (v : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n)))) :
    (act y v : EuclideanSpace ℂ (Fin n)) = stdRep y v := rfl
end GlobalTheory.Jet.StdDer
