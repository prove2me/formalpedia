-- Prove2me | solution 1 for QEC.Coding.ExpanderCodes.PK20.twiceBalanced_boundedLocality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T11:28:24.337753+00:00
-- url     : https://prove2.me/submissions/08cac4b5-1504-42ca-be0d-65da2db85a89

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_57.hex_6a.Def_QEC_Coding_CodeReduction_DistanceBalancing_Dimension
import Definitions.hex_d6.hex_ca.Def_QEC_Coding_CodeReduction_DistanceBalancing_Locality
import Definitions.hex_97.hex_f2.Def_QEC_Coding_ExpanderCodes_TwoStepBalancing
import Theorems.hex_49.hex_60.Thm_QEC_Coding_DistanceBalancing_boundedLocality_add_ofComplexes_of_source_bounded
import Theorems.hex_50.hex_59.Thm_QEC_Coding_DistanceBalancing_boundedLocality_dual


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ExpanderCodes QEC.Coding.ExpanderCodes.PK20
open QEC.Coding
open QEC.Coding.DistanceBalancing
universe u
variable {xZero xOne xTwo bitOne checkOne bitTwo checkTwo : Type u}
variable [Fintype xZero] [DecidableEq xZero]
variable [Fintype xOne] [DecidableEq xOne]
variable [Fintype xTwo] [DecidableEq xTwo]
variable [Fintype bitOne] [DecidableEq bitOne]
variable [Fintype checkOne] [DecidableEq checkOne]
variable [Fintype bitTwo] [DecidableEq bitTwo]
variable [Fintype checkTwo] [DecidableEq checkTwo]
namespace QEC.Coding.ExpanderCodes.PK20
theorem _root_.solution
    (X : ChainComplexData (ZMod 2)
      (Word (ZMod 2) xZero) (Word (ZMod 2) xOne) (Word (ZMod 2) xTwo))
    (Y₁ : Word (ZMod 2) bitOne →ₗ[ZMod 2] Word (ZMod 2) checkOne)
    (Y₂ : Word (ZMod 2) bitTwo →ₗ[ZMod 2] Word (ZMod 2) checkTwo)
    {sourceBound classicalBoundOne classicalBoundTwo : Nat}
    (hSource : BoundedLocality
      (QEC.QLDPC.chainComplexBoundaryIncidence X).localityProfile sourceBound)
    (hRowOne : ∀ b, HammingWeight
      (wordLinearMapTranspose Y₁ (Pi.single b 1)) ≤ classicalBoundOne)
    (hColumnOne : ∀ a, HammingWeight
      (Y₁ (Pi.single a 1)) ≤ classicalBoundOne)
    (hRowTwo : ∀ b, HammingWeight
      (wordLinearMapTranspose Y₂ (Pi.single b 1)) ≤ classicalBoundTwo)
    (hColumnTwo : ∀ a, HammingWeight
      (Y₂ (Pi.single a 1)) ≤ classicalBoundTwo) :
    BoundedLocality
      (QEC.QLDPC.chainComplexBoundaryIncidence
        (twiceBalancedComplex X Y₁ Y₂)).localityProfile
      (sourceBound + classicalBoundOne + classicalBoundTwo) := by
  have hFirst := boundedLocality_add_ofComplexes_of_source_bounded
    X Y₁ hSource hRowOne hColumnOne
  have hFirstDual := boundedLocality_dual (firstBalancedComplex X Y₁) hFirst
  have hSecond := boundedLocality_add_ofComplexes_of_source_bounded
    (dualChainComplex (firstBalancedComplex X Y₁)) Y₂
    hFirstDual hRowTwo hColumnTwo
  exact boundedLocality_dual
    (chainComplex (secondBalancingData X Y₁ Y₂)) hSecond
end QEC.Coding.ExpanderCodes.PK20
