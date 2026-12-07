-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Slots.ev_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:41:47.209048+00:00
-- url     : https://prove2.me/submissions/298825b4-20be-48c5-917a-31c72dbdcd08

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKGLIffVal
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_TopoThetaRCont
import Definitions.hex_f7.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PPositions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Slots
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Slots
theorem _root_.solution {α β : Type} {P : α ⊕ β → Prop} (h1 : ∀ᶠ a in cofinite, P (Sum.inl a))
    (h2 : ∀ᶠ b in cofinite, P (Sum.inr b)) : ∀ᶠ i in cofinite, P i := by
  rw [eventually_cofinite] at h1 h2 ⊢
  refine ((h1.image Sum.inl).union (h2.image Sum.inr)).subset ?_
  rintro (a | b) h
  · exact Or.inl ⟨a, h, rfl⟩
  · exact Or.inr ⟨b, h, rfl⟩
end PositivityTheory.Rg.BcB.F.Slots
