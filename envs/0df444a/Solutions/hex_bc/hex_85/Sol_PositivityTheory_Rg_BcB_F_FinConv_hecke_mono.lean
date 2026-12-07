-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.hecke_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:38:39.074275+00:00
-- url     : https://prove2.me/submissions/7dd4ba3c-4e06-422d-85b2-10b0eb5f2928

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv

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
open PositivityTheory.Rg.BcB.F.FinConv
namespace PositivityTheory.Rg.BcB.F.FinConv
theorem _root_.solution {H : Type} [Group H] [TopologicalSpace H] {L L' : Subgroup H} {f : H → ℂ} (h : IsHecke L f) (hl : L' ≤ L) : IsHecke L' f :=
  ⟨h.1, fun k hk => h.2 k (hl hk)⟩
end PositivityTheory.Rg.BcB.F.FinConv
