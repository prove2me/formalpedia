-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.Pol_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:22:58.936136+00:00
-- url     : https://prove2.me/submissions/9b21ab08-183a-4da0-ae29-77298722552a

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_3d.hex_4c.Thm_GlobalTheory_KZ_StabHecke_Pol_zero
import Theorems.hex_ad.hex_dd.Thm_GlobalTheory_KZ_StabHecke_Pol_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution (X : Tower Ω ε) (l w : ℕ) [Fact l.Prime] {ι : Type} (s : Finset ι) (f : ι → X.Fn l)
    (h : ∀ i ∈ s, f i ∈ X.Pol l w) : ∑ i ∈ s, f i ∈ X.Pol l w :=
  Finset.sum_induction f (· ∈ X.Pol l w) (fun _ _ => Pol_add X l w) (Pol_zero X l w) h
end GlobalTheory.KZ.StabHecke
