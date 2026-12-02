-- Prove2me | solution 1 for HansenPedersen.Internal.isSelfAdjoint_diagMapCLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:05.003798+00:00
-- url     : https://prove2.me/submissions/b1f4a19b-a924-48f3-90b2-df532d7db3db

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open HansenPedersen.Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
namespace HansenPedersen.Internal
theorem _root_.solution
    {a : K →L[ℂ] K} {b : L' →L[ℂ] L'}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (diagMapCLM a b) := by
  change star (diagMapCLM a b) = diagMapCLM a b
  calc
    star (diagMapCLM a b) = diagMapCLM (star a) (star b) := diagMapCLM_star (a := a) (b := b)
    _ = diagMapCLM a b := by
      ext x
      apply WithLp.ofLp_injective
      ext
      · simpa using congrArg (fun T : K →L[ℂ] K => T x.fst) ha
      · simpa using congrArg (fun T : L' →L[ℂ] L' => T x.snd) hb
end HansenPedersen.Internal
