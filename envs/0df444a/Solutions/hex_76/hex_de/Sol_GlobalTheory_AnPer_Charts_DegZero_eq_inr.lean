-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.DegZero.eq_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:23.147449+00:00
-- url     : https://prove2.me/submissions/51e21f03-a192-4fda-b8be-753d3ecda03c

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormDegZeroCocycleClosedStatement
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetMorphismExtendingTranslationStatement
import Definitions.hex_a0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphismStatement
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveCechPoincareRichChartsStatement
import Definitions.hex_83.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegZeroCocycleExistsCoboundaryOfRichBased

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts GlobalTheory.AnPer.Charts.DegZero
namespace GlobalTheory.AnPer.Charts.DegZero
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] [Module Oᵐᵒᵖ M]
    (x : TrivSqZeroExt O M) (hx : x.fst = 0) : x = TrivSqZeroExt.inr x.snd :=
  TrivSqZeroExt.ext hx rfl
end GlobalTheory.AnPer.Charts.DegZero
