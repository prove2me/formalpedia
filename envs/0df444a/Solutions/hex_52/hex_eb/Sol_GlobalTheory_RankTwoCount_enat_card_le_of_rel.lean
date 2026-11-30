-- Prove2me | solution 1 for GlobalTheory.RankTwoCount.enat_card_le_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:55.410762+00:00
-- url     : https://prove2.me/submissions/2afc9263-f180-4df3-86ec-6e3f4f28c7c0

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberLeMinkowskiCount
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVectorStatement
import Definitions.hex_25.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLeStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLeStatement
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankTStatement
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRankOneHermitianLatticeClassesLeStatement
import Definitions.hex_00.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RankTwoCount
namespace GlobalTheory.RankTwoCount
theorem _root_.solution {α β : Type*} (P : α → β → Prop) (h : ∀ a, ∃ b, P a b)
    (hu : ∀ a a' b, P a b → P a' b → a = a') : ENat.card α ≤ ENat.card β := by
  choose f hf using h
  exact ENat.card_le_card_of_injective (f := f) fun a a' e => hu a a' (f a) (hf a) (e ▸ hf a')
end GlobalTheory.RankTwoCount
