-- Prove2me | solution 1 for GlobalTheory.SqTop.OneSqProof.wt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:05:25.711817+00:00
-- url     : https://prove2.me/submissions/2f341468-7568-4db4-b1e6-40a59c8c2d75

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompLeSumOfInjOn
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRatios
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StepRatioAbsVwProd
import Definitions.hex_67.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LocalArcIntegralityOfCmNormalisedTrivialisation
import Definitions.hex_14.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSqStOfClaims
import Theorems.hex_65.hex_fd.Thm_Formalism_PairingDivisionLocalBalance_vw_natCast_nonneg
import Theorems.hex_7a.hex_ca.Thm_GlobalTheory_Square_TwoStep_vw_natCast_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw)
noncomputable section
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.OneSqProof
namespace GlobalTheory.SqTop.OneSqProof
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (w : Formalism.PairingDivisionLocalBalance.Pl K) {S : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ l ∈ S, 0 ≤ c l) : 0 ≤ Formalism.PairingDivisionLocalBalance.wt S c w :=
  sum_nonneg fun l hl => mul_nonneg (hc l hl) (GlobalTheory.Square.TwoStep.vw_natCast_nonneg w l)
end GlobalTheory.SqTop.OneSqProof
