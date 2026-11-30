-- Prove2me | solution 1 for GlobalTheory.Proof.FractionFieldEmbeddingCompat.embCompat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:32:48.009045+00:00
-- url     : https://prove2.me/submissions/1f67e14f-271f-429e-a0fe-d73546b33ea9

import Mathlib
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Theorems.hex_a4.hex_74.Thm_GlobalTheory_Proof_FractionFieldEmbeddingCompat_embW_eq_of_tie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.FractionFieldEmbeddingCompat
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.FractionalBaseInclusion
namespace GlobalTheory.Proof.FractionFieldEmbeddingCompat
theorem _root_.solution : EmbCompat := by
  intro D c h K _ _ _ κ hκ w ιK hι
  subst hι
  ext x
  have e := embW_eq_of_tie h w (κ x)
  rw [hκ x] at e
  exact e
end GlobalTheory.Proof.FractionFieldEmbeddingCompat
