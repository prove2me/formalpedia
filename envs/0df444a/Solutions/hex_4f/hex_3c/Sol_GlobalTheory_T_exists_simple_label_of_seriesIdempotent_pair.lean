-- Prove2me | solution 1 for GlobalTheory.T.exists_simple_label_of_seriesIdempotent_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:50:07.622609+00:00
-- url     : https://prove2.me/submissions/2aefc58b-60d1-402c-bde4-05303ef5726e

import Mathlib
import Definitions.hex_07.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimpleLabelOfSeriesIdempotentPair
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_23.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimpleLabelOfSeriesIdempotentPairStatement
import Theorems.hex_16.hex_e2.Thm_GlobalTheory_SeriesIdem_exists_simple_of_eSerO_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.BasicNotions Formalism.L2.DIV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (C : LabelConv (ZMod g)) (O : LabelMap (ZMod g) C) (r : ℕ) (f : (ZMod g)[X]) (ψ : GL (Fin r) (ZMod g) → ℂ), Formalism.L2.NT.IsIrrChar ψ → ∑ x, (Formalism.L2.NT.eSerO O r f).coeff x * ψ x = ψ 1 → ∃ τ : FDRep ℂ (GL (Fin r) (ZMod g)), Simple τ ∧ HasLabelO O τ f ∧ ∀ x, τ.character x = ψ x := by
  first | exact @GlobalTheory.SeriesIdem.exists_simple_of_eSerO_pair | exact GlobalTheory.SeriesIdem.exists_simple_of_eSerO_pair | (intros; apply GlobalTheory.SeriesIdem.exists_simple_of_eSerO_pair <;> assumption)
end _root_.GlobalTheory.T
