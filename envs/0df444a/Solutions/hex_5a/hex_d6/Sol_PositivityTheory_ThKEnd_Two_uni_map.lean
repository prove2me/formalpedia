-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.uni_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:42:09.91114+00:00
-- url     : https://prove2.me/submissions/34f56895-a992-4177-9f3e-5417e3dd9ed2

import Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Definitions.hex_8b.hex_13.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SpanPairIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Eis.Conv (halfE)
theorem solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ξ : R) :
    uni (.ofAdd (f ξ)) = Matrix.SpecialLinearGroup.map f (uni (.ofAdd ξ)) := by
  exact Subtype.ext (Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j
    exacts [(map_one f).symm, rfl, (map_zero f).symm, (map_one f).symm])
