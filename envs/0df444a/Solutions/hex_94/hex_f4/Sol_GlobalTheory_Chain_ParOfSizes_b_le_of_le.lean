-- Prove2me | solution 1 for GlobalTheory.Chain.ParOfSizes.b_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:47.922279+00:00
-- url     : https://prove2.me/submissions/ee162f9a-9332-4b55-bdc9-b44f16c73eaf

import Mathlib
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SignatureAndNodeGaps
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
import Theorems.hex_db.hex_06.Thm_GlobalTheory_Chain_ItPairCompare_gap_of_le
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_Chain_ItPairCompare_gap_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig lamS lamT StepGap)
open GlobalTheory.IndefiniteRowSideFullHecke.SignatureAndNodeGaps GlobalTheory.Chain.ItPairCompare
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ParOfSizes
variable {R : Ranks} (P : HCParam R) {h₀ : ℝ}
namespace GlobalTheory.Chain.ParOfSizes
theorem _root_.solution {i j : Fin R.m} (h : i.1 ≤ j.1) : P.b i ≤ P.b j := by
  rcases h.lt_or_eq with hlt | heq
  ·
    have h1 := gap_of_lt P hlt
    have h2 := gap_of_le P (le_refl i.1)
    have ht : (0 : ℚ) ≤ R.t := Nat.cast_nonneg _
    linarith
  · exact le_of_eq (congrArg P.b (Fin.ext heq))
end GlobalTheory.Chain.ParOfSizes
