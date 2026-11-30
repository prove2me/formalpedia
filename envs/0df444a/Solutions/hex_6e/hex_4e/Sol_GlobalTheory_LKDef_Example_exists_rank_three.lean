-- Prove2me | solution 1 for GlobalTheory.LKDef.Example.exists_rank_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:31.57812+00:00
-- url     : https://prove2.me/submissions/55547a2a-5d3a-4e1f-a5df-45d6f67f1682

import Mathlib
import Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Theorems.hex_51.hex_f8.Thm_GlobalTheory_LKDef_Example_unitaryOneTwo_numSignaturePlaces
import Theorems.hex_5c.hex_ec.Thm_GlobalTheory_LKDef_Example_definitePair_minpoly_irreducible
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e8.hex_01.Thm_GlobalTheory_LKMid_exists_isSel
import Theorems.hex_f2.hex_8d.Thm_GlobalTheory_LKTrip_LevelExists_level_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.Example
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example
namespace GlobalTheory.LKDef.Example
theorem _root_.solution : ∃ G : HTGroup 5, G.n = 3 ∧ G.a = 1 ∧ Odd G.n ∧ (∃ sel, IsSel G sel) ∧
    Nonempty G.Level ∧ ∃ q : DCls G, Irreducible (Quot.out q).pol :=
  ⟨unitaryOneTwoGaussian, rfl, unitaryOneTwo_numSignaturePlaces, ⟨1, rfl⟩, exists_isSel _ unitaryOneTwo_numSignaturePlaces.le, GlobalTheory.LKTrip.LevelExists.level_exists 5 unitaryOneTwoGaussian,
    Quot.mk _ definitePairUnitaryOneTwo, by rw [DPair.pol_eq_of_rel definitePairUnitaryOneTwo.rel_out]; exact definitePair_minpoly_irreducible⟩
end GlobalTheory.LKDef.Example
