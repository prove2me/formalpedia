-- Prove2me | solution 2 for PositivityTheory.RgBcC.Bridge.along_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:38:23.526047+00:00
-- url     : https://prove2.me/submissions/ef73be69-8803-4457-ae47-a67ee2ac9bc2

import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
import Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
import Mathlib
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField GlobalTheory.CuspRep Polynomial Finset
open scoped ContDiff
namespace PositivityTheory.RgBcC.Bridge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem chart_add' (φ ψ : GA E a → ℂ) (g : GA E a) (x : Lie E a) : chart (φ + ψ) g x = chart φ g x + chart ψ g x := by
  unfold chart; split_ifs <;> simp
end PositivityTheory.RgBcC.Bridge
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Polynomial Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (w : InfinitePlace E) (g : GA E a) (φ ψ : GA E a → ℂ) :
    along w g (φ + ψ) = along w g φ + along w g ψ := by
  exact funext fun x => chart_add' φ ψ g _
