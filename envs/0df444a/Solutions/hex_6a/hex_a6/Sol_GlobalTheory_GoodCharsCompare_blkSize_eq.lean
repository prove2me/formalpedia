-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.blkSize_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:24:32.910473+00:00
-- url     : https://prove2.me/submissions/c746b0a6-72d2-4add-90ab-cb93002d99f2

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {r : ℕ} (b : Fin r → ℕ) (c : ℕ) : blkSize b c = Fintype.card {a : Fin r // b a = c} :=
  (Fintype.card_subtype _).symm
end GlobalTheory.GoodCharsCompare
