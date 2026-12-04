-- Prove2me | solution 1 for GlobalTheory.StdFrame.exists_reframe_vStd_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:08.731677+00:00
-- url     : https://prove2.me/submissions/b7c13ce6-9af0-47d3-a60b-712b780a6ba0

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Theorems.hex_d4.hex_35.Thm_GlobalTheory_StdFrame_exists_reframe_vStd
import Theorems.hex_1b.hex_78.Thm_GlobalTheory_StdFrame_neg_eq_false_of_posDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdFrame
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StdFrame
theorem _root_.solution (D : D7) (hpos : ∀ i : Fin D.R.m, (Vc D i).IsPosDef) :
    ∃ b, ∀ i : Fin D.R.m, VStd (reframeV D b) i :=
  exists_reframe_vStd D fun i => neg_eq_false_of_posDef D i (hpos i)
end GlobalTheory.StdFrame
