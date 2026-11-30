-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.partialCoeff_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:38:38.89867+00:00
-- url     : https://prove2.me/submissions/607266fb-2192-4306-acf9-68f60d55d7ae

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (ϕ : AdelicGLn.AdelicGL K n → ℂ) {k : ℕ} (hk : k < n) :
    partialCoeff ϕ k = stepCoeff k (partialCoeff ϕ (k + 1)) := by
  rw [partialCoeff, partialCoeff, show n - k = (n - (k + 1)) + 1 by omega, partialWhittakerCoeff,
    show n - 1 - (n - (k + 1)) = k by omega]
end GroundTheory.Automorphic.FourierWhittaker
